module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1435787 : Nat.Prime 1435787 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (17, 1), (349, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p349 .nil)))) (by decide +kernel)
private theorem p10486988249 : Nat.Prime 10486988249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (83, 1), (1435787, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p1435787 .nil)))) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p7457 : Nat.Prime 7457 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p6890269 : Nat.Prime 6890269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (7457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p7457 .nil))))) (by decide +kernel)
private theorem p10486989419 : Nat.Prime 10486989419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (761, 1), (6890269, 1)]) (.cons p2 (.cons p761 (.cons p6890269 .nil))) (by decide +kernel)
private theorem row25600 : Covered 25600 25601 :=
  one (certified_pair (j:=25600) (d:=585) p10486988249 p10486989419 (by decide +kernel))
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p32503 : Nat.Prime 32503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5417, 1)]) (.cons p2 (.cons p3 (.cons p5417 .nil))) (by decide +kernel)
private theorem p10487808017 : Nat.Prime 10487808017 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (7, 1), (43, 1), (67, 1), (32503, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p67 (.cons p32503 .nil))))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p32999 : Nat.Prime 32999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2357, 1)]) (.cons p2 (.cons p7 (.cons p2357 .nil))) (by decide +kernel)
private theorem p10487808179 : Nat.Prime 10487808179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (367, 1), (433, 1), (32999, 1)]) (.cons p2 (.cons p367 (.cons p433 (.cons p32999 .nil)))) (by decide +kernel)
private theorem row25601 : Covered 25601 25602 :=
  one (certified_pair (j:=25601) (d:=81) p10487808017 p10487808179 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1748104493 : Nat.Prime 1748104493 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (3923, 1), (6553, 1)]) (.cons p2 (.cons p17 (.cons p3923 (.cons p6553 .nil)))) (by decide +kernel)
private theorem p10488626959 : Nat.Prime 10488626959 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (1748104493, 1)]) (.cons p2 (.cons p3 (.cons p1748104493 .nil))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p621217 : Nat.Prime 621217 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p10488627829 : Nat.Prime 10488627829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (67, 1), (621217, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p621217 .nil))))) (by decide +kernel)
private theorem row25602 : Covered 25602 25603 :=
  one (certified_pair (j:=25602) (d:=435) p10488626959 p10488627829 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p30089 : Nat.Prime 30089 :=
  certified_prime (a:=3) (f:=[(2, 3), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p10489446647 : Nat.Prime 10489446647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (673, 1), (30089, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p673 (.cons p30089 .nil))))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p1995709 : Nat.Prime 1995709 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p1163 .nil))))) (by decide +kernel)
private theorem p35922763 : Nat.Prime 35922763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1995709, 1)]) (.cons p2 (.cons p3 (.cons p1995709 .nil))) (by decide +kernel)
private theorem p10489446797 : Nat.Prime 10489446797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (73, 1), (35922763, 1)]) (.cons p2 (.cons p73 (.cons p35922763 .nil))) (by decide +kernel)
private theorem row25603 : Covered 25603 25604 :=
  one (certified_pair (j:=25603) (d:=75) p10489446647 p10489446797 (by decide +kernel))
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p155209 : Nat.Prime 155209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (29, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p223 .nil)))) (by decide +kernel)
private theorem p10490265893 : Nat.Prime 10490265893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (277, 1), (155209, 1)]) (.cons p2 (.cons p61 (.cons p277 (.cons p155209 .nil)))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p10490266271 : Nat.Prime 10490266271 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (37, 1), (641, 1), (4021, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p641 (.cons p4021 .nil)))))) (by decide +kernel)
private theorem row25604 : Covered 25604 25605 :=
  one (certified_pair (j:=25604) (d:=189) p10490265893 p10490266271 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p37049 : Nat.Prime 37049 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (421, 1)]) (.cons p2 (.cons p11 (.cons p421 .nil))) (by decide +kernel)
private theorem p74099 : Nat.Prime 74099 :=
  certified_prime (a:=2) (f:=[(2, 1), (37049, 1)]) (.cons p2 (.cons p37049 .nil)) (by decide +kernel)
private theorem p10491084619 : Nat.Prime 10491084619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (3371, 1), (74099, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3371 (.cons p74099 .nil))))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p8539 : Nat.Prime 8539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p4047487 : Nat.Prime 4047487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (8539, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p8539 .nil)))) (by decide +kernel)
private theorem p437128597 : Nat.Prime 437128597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (4047487, 1)]) (.cons p2 (.cons p3 (.cons p4047487 .nil))) (by decide +kernel)
private theorem p10491086329 : Nat.Prime 10491086329 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (437128597, 1)]) (.cons p2 (.cons p3 (.cons p437128597 .nil))) (by decide +kernel)
private theorem row25605 : Covered 25605 25606 :=
  one (certified_pair (j:=25605) (d:=855) p10491084619 p10491086329 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p407801 : Nat.Prime 407801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (2039, 1)]) (.cons p2 (.cons p5 (.cons p2039 .nil))) (by decide +kernel)
private theorem p2622976033 : Nat.Prime 2622976033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (67, 1), (407801, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p407801 .nil)))) (by decide +kernel)
private theorem p10491904133 : Nat.Prime 10491904133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2622976033, 1)]) (.cons p2 (.cons p2622976033 .nil)) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8293 : Nat.Prime 8293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p93677729 : Nat.Prime 93677729 :=
  certified_prime (a:=3) (f:=[(2, 5), (353, 1), (8293, 1)]) (.cons p2 (.cons p353 (.cons p8293 .nil))) (by decide +kernel)
private theorem p749421833 : Nat.Prime 749421833 :=
  certified_prime (a:=3) (f:=[(2, 3), (93677729, 1)]) (.cons p2 (.cons p93677729 .nil)) (by decide +kernel)
private theorem p10491905663 : Nat.Prime 10491905663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (749421833, 1)]) (.cons p2 (.cons p7 (.cons p749421833 .nil))) (by decide +kernel)
private theorem row25606 : Covered 25606 25607 :=
  one (certified_pair (j:=25606) (d:=765) p10491904133 p10491905663 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p9419 : Nat.Prime 9419 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (277, 1)]) (.cons p2 (.cons p17 (.cons p277 .nil))) (by decide +kernel)
private theorem p18839 : Nat.Prime 18839 :=
  certified_prime (a:=7) (f:=[(2, 1), (9419, 1)]) (.cons p2 (.cons p9419 .nil)) (by decide +kernel)
private theorem p2599783 : Nat.Prime 2599783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (18839, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p18839 .nil)))) (by decide +kernel)
private theorem p10492724189 : Nat.Prime 10492724189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1009, 1), (2599783, 1)]) (.cons p2 (.cons p1009 (.cons p2599783 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p10884569 : Nat.Prime 10884569 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (101, 1), (709, 1)]) (.cons p2 (.cons p19 (.cons p101 (.cons p709 .nil)))) (by decide +kernel)
private theorem p5246362259 : Nat.Prime 5246362259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (241, 1), (10884569, 1)]) (.cons p2 (.cons p241 (.cons p10884569 .nil))) (by decide +kernel)
private theorem p10492724519 : Nat.Prime 10492724519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5246362259, 1)]) (.cons p2 (.cons p5246362259 .nil)) (by decide +kernel)
private theorem row25607 : Covered 25607 25608 :=
  one (certified_pair (j:=25607) (d:=165) p10492724189 p10492724519 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p13093 : Nat.Prime 13093 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p10493541967 : Nat.Prime 10493541967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (223, 1), (599, 1), (13093, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p599 (.cons p13093 .nil))))) (by decide +kernel)
private theorem p10051289 : Nat.Prime 10051289 :=
  certified_prime (a:=6) (f:=[(2, 3), (13, 1), (127, 1), (761, 1)]) (.cons p2 (.cons p13 (.cons p127 (.cons p761 .nil)))) (by decide +kernel)
private theorem p10493545717 : Nat.Prime 10493545717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (10051289, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p10051289 .nil)))) (by decide +kernel)
private theorem row25608 : Covered 25608 25609 :=
  one (certified_pair (j:=25608) (d:=1875) p10493541967 p10493545717 (by decide +kernel))
private theorem p24419 : Nat.Prime 24419 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (421, 1)]) (.cons p2 (.cons p29 (.cons p421 .nil))) (by decide +kernel)
private theorem p195353 : Nat.Prime 195353 :=
  certified_prime (a:=3) (f:=[(2, 3), (24419, 1)]) (.cons p2 (.cons p24419 .nil)) (by decide +kernel)
private theorem p10494363161 : Nat.Prime 10494363161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (79, 1), (195353, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p79 (.cons p195353 .nil))))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p175891 : Nat.Prime 175891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p3869603 : Nat.Prime 3869603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (175891, 1)]) (.cons p2 (.cons p11 (.cons p175891 .nil))) (by decide +kernel)
private theorem p46435237 : Nat.Prime 46435237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3869603, 1)]) (.cons p2 (.cons p3 (.cons p3869603 .nil))) (by decide +kernel)
private theorem p10494363563 : Nat.Prime 10494363563 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (113, 1), (46435237, 1)]) (.cons p2 (.cons p113 (.cons p46435237 .nil))) (by decide +kernel)
private theorem row25609 : Covered 25609 25610 :=
  one (certified_pair (j:=25609) (d:=201) p10494363161 p10494363563 (by decide +kernel))
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p10313 : Nat.Prime 10313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p20627 : Nat.Prime 20627 :=
  certified_prime (a:=2) (f:=[(2, 1), (10313, 1)]) (.cons p2 (.cons p10313 .nil)) (by decide +kernel)
private theorem p63601 : Nat.Prime 63601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p10495182617 : Nat.Prime 10495182617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (20627, 1), (63601, 1)]) (.cons p2 (.cons p20627 (.cons p63601 .nil))) (by decide +kernel)
private theorem p118189 : Nat.Prime 118189 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (7, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1049518321 : Nat.Prime 1049518321 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (37, 1), (118189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p118189 .nil))))) (by decide +kernel)
private theorem p10495183211 : Nat.Prime 10495183211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1049518321, 1)]) (.cons p2 (.cons p5 (.cons p1049518321 .nil))) (by decide +kernel)
private theorem row25610 : Covered 25610 25611 :=
  one (certified_pair (j:=25610) (d:=297) p10495182617 p10495183211 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11142253 : Nat.Prime 11142253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (83, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p113 .nil))))) (by decide +kernel)
private theorem p10496002327 : Nat.Prime 10496002327 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (157, 1), (11142253, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p11142253 .nil)))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p11299 : Nat.Prime 11299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p10496002669 : Nat.Prime 10496002669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (199, 1), (389, 1), (11299, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p389 (.cons p11299 .nil))))) (by decide +kernel)
private theorem row25611 : Covered 25611 25612 :=
  one (certified_pair (j:=25611) (d:=171) p10496002327 p10496002669 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p674083 : Nat.Prime 674083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p5248410239 : Nat.Prime 5248410239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (229, 1), (674083, 1)]) (.cons p2 (.cons p17 (.cons p229 (.cons p674083 .nil)))) (by decide +kernel)
private theorem p10496820479 : Nat.Prime 10496820479 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5248410239, 1)]) (.cons p2 (.cons p5248410239 .nil)) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p10496823749 : Nat.Prime 10496823749 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (71, 1), (83, 1), (101, 1), (4409, 1)]) (.cons p2 (.cons p71 (.cons p83 (.cons p101 (.cons p4409 .nil))))) (by decide +kernel)
private theorem row25612 : Covered 25612 25613 :=
  one (certified_pair (j:=25612) (d:=1635) p10496820479 p10496823749 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p16150217 : Nat.Prime 16150217 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (67, 1), (1039, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p10497641051 : Nat.Prime 10497641051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (16150217, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p16150217 .nil)))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p380129 : Nat.Prime 380129 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (1697, 1)]) (.cons p2 (.cons p7 (.cons p1697 .nil))) (by decide +kernel)
private theorem p1312205309 : Nat.Prime 1312205309 :=
  certified_prime (a:=2) (f:=[(2, 2), (863, 1), (380129, 1)]) (.cons p2 (.cons p863 (.cons p380129 .nil))) (by decide +kernel)
private theorem p10497642473 : Nat.Prime 10497642473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1312205309, 1)]) (.cons p2 (.cons p1312205309 .nil)) (by decide +kernel)
private theorem row25613 : Covered 25613 25614 :=
  one (certified_pair (j:=25613) (d:=711) p10497641051 p10497642473 (by decide +kernel))
private theorem p10837 : Nat.Prime 10837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1170397 : Nat.Prime 1170397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (10837, 1)]) (.cons p2 (.cons p3 (.cons p10837 .nil))) (by decide +kernel)
private theorem p10498461091 : Nat.Prime 10498461091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23, 1), (1170397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 (.cons p1170397 .nil)))))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p10498461793 : Nat.Prime 10498461793 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1), (17, 1), (223, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p223 (.cons p317 .nil))))))) (by decide +kernel)
private theorem row25614 : Covered 25614 25615 :=
  one (certified_pair (j:=25614) (d:=351) p10498461091 p10498461793 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p10499280401 : Nat.Prime 10499280401 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (7, 1), (751, 1), (4993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p751 (.cons p4993 .nil))))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8831 : Nat.Prime 8831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p883 .nil))) (by decide +kernel)
private theorem p308802409 : Nat.Prime 308802409 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (31, 1), (47, 1), (8831, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 (.cons p8831 .nil))))) (by decide +kernel)
private theorem p10499281907 : Nat.Prime 10499281907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (308802409, 1)]) (.cons p2 (.cons p17 (.cons p308802409 .nil))) (by decide +kernel)
private theorem row25615 : Covered 25615 25616 :=
  one (certified_pair (j:=25615) (d:=753) p10499280401 p10499281907 (by decide +kernel))
private theorem p25240627 : Nat.Prime 25240627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (73, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p337 .nil))))) (by decide +kernel)
private theorem p403850033 : Nat.Prime 403850033 :=
  certified_prime (a:=3) (f:=[(2, 4), (25240627, 1)]) (.cons p2 (.cons p25240627 .nil)) (by decide +kernel)
private theorem p10500100859 : Nat.Prime 10500100859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (403850033, 1)]) (.cons p2 (.cons p13 (.cons p403850033 .nil))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p10500100937 : Nat.Prime 10500100937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (53, 1), (1181, 1), (1613, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p1181 (.cons p1613 .nil))))) (by decide +kernel)
private theorem row25616 : Covered 25616 25617 :=
  one (certified_pair (j:=25616) (d:=39) p10500100859 p10500100937 (by decide +kernel))
private theorem p14345519 : Nat.Prime 14345519 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 3), (17, 1), (317, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p317 .nil)))) (by decide +kernel)
private theorem p10500919909 : Nat.Prime 10500919909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (14345519, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p14345519 .nil)))) (by decide +kernel)
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p31151 : Nat.Prime 31151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p62303 : Nat.Prime 62303 :=
  certified_prime (a:=5) (f:=[(2, 1), (31151, 1)]) (.cons p2 (.cons p31151 .nil)) (by decide +kernel)
private theorem p10500921439 : Nat.Prime 10500921439 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (4013, 1), (62303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4013 (.cons p62303 .nil))))) (by decide +kernel)
private theorem row25617 : Covered 25617 25618 :=
  one (certified_pair (j:=25617) (d:=765) p10500919909 p10500921439 (by decide +kernel))
private theorem p11777 : Nat.Prime 11777 :=
  certified_prime (a:=3) (f:=[(2, 9), (23, 1)]) (.cons p2 (.cons p23 .nil)) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p15923 : Nat.Prime 15923 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (419, 1)]) (.cons p2 (.cons p19 (.cons p419 .nil))) (by decide +kernel)
private theorem p31847 : Nat.Prime 31847 :=
  certified_prime (a:=5) (f:=[(2, 1), (15923, 1)]) (.cons p2 (.cons p15923 .nil)) (by decide +kernel)
private theorem p10501739333 : Nat.Prime 10501739333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11777, 1), (31847, 1)]) (.cons p2 (.cons p7 (.cons p11777 (.cons p31847 .nil)))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p15451 : Nat.Prime 15451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1823219 : Nat.Prime 1823219 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (15451, 1)]) (.cons p2 (.cons p59 (.cons p15451 .nil))) (by decide +kernel)
private theorem p58343009 : Nat.Prime 58343009 :=
  certified_prime (a:=3) (f:=[(2, 5), (1823219, 1)]) (.cons p2 (.cons p1823219 .nil)) (by decide +kernel)
private theorem p1050174163 : Nat.Prime 1050174163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (58343009, 1)]) (.cons p2 (.cons p3 (.cons p58343009 .nil))) (by decide +kernel)
private theorem p10501741631 : Nat.Prime 10501741631 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (1050174163, 1)]) (.cons p2 (.cons p5 (.cons p1050174163 .nil))) (by decide +kernel)
private theorem row25618 : Covered 25618 25619 :=
  one (certified_pair (j:=25618) (d:=1149) p10501739333 p10501741631 (by decide +kernel))
private theorem p137353 : Nat.Prime 137353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (59, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p97 .nil)))) (by decide +kernel)
private theorem p2625639949 : Nat.Prime 2625639949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (59, 1), (137353, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p137353 .nil)))) (by decide +kernel)
private theorem p10502559797 : Nat.Prime 10502559797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2625639949, 1)]) (.cons p2 (.cons p2625639949 .nil)) (by decide +kernel)
private theorem p45569 : Nat.Prime 45569 :=
  certified_prime (a:=3) (f:=[(2, 9), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p5251280423 : Nat.Prime 5251280423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (157, 1), (367, 1), (45569, 1)]) (.cons p2 (.cons p157 (.cons p367 (.cons p45569 .nil)))) (by decide +kernel)
private theorem p10502560847 : Nat.Prime 10502560847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5251280423, 1)]) (.cons p2 (.cons p5251280423 .nil)) (by decide +kernel)
private theorem row25619 : Covered 25619 25620 :=
  one (certified_pair (j:=25619) (d:=525) p10502559797 p10502560847 (by decide +kernel))
private theorem p329053 : Nat.Prime 329053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p1316213 : Nat.Prime 1316213 :=
  certified_prime (a:=2) (f:=[(2, 2), (329053, 1)]) (.cons p2 (.cons p329053 .nil)) (by decide +kernel)
private theorem p10503379741 : Nat.Prime 10503379741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (1316213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p1316213 .nil)))))) (by decide +kernel)
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p5894153 : Nat.Prime 5894153 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (6089, 1)]) (.cons p2 (.cons p11 (.cons p6089 .nil))) (by decide +kernel)
private theorem p10503380647 : Nat.Prime 10503380647 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (5894153, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5894153 .nil)))) (by decide +kernel)
private theorem row25620 : Covered 25620 25621 :=
  one (certified_pair (j:=25620) (d:=453) p10503379741 p10503380647 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p12809 : Nat.Prime 12809 :=
  certified_prime (a:=3) (f:=[(2, 3), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p10504199777 : Nat.Prime 10504199777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 2), (523, 1), (12809, 1)]) (.cons p2 (.cons p7 (.cons p523 (.cons p12809 .nil)))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p38058697 : Nat.Prime 38058697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (73, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 (.cons p557 .nil))))) (by decide +kernel)
private theorem p228352183 : Nat.Prime 228352183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (38058697, 1)]) (.cons p2 (.cons p3 (.cons p38058697 .nil))) (by decide +kernel)
private theorem p10504200419 : Nat.Prime 10504200419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (228352183, 1)]) (.cons p2 (.cons p23 (.cons p228352183 .nil))) (by decide +kernel)
private theorem row25621 : Covered 25621 25622 :=
  one (certified_pair (j:=25621) (d:=321) p10504199777 p10504200419 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2484631 : Nat.Prime 2484631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1453 .nil))))) (by decide +kernel)
private theorem p10505019869 : Nat.Prime 10505019869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (151, 1), (2484631, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p2484631 .nil)))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p59011 : Nat.Prime 59011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p281 .nil))))) (by decide +kernel)
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p89009 : Nat.Prime 89009 :=
  certified_prime (a:=3) (f:=[(2, 4), (5563, 1)]) (.cons p2 (.cons p5563 .nil)) (by decide +kernel)
private theorem p10505020199 : Nat.Prime 10505020199 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (59011, 1), (89009, 1)]) (.cons p2 (.cons p59011 (.cons p89009 .nil))) (by decide +kernel)
private theorem row25622 : Covered 25622 25623 :=
  one (certified_pair (j:=25622) (d:=165) p10505019869 p10505020199 (by decide +kernel))
private theorem p1015057 : Nat.Prime 1015057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p53 .nil))))) (by decide +kernel)
private theorem p10505839951 : Nat.Prime 10505839951 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (23, 1), (1015057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1015057 .nil))))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p1234819 : Nat.Prime 1234819 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (13, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1759 .nil)))) (by decide +kernel)
private theorem p10505840053 : Nat.Prime 10505840053 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 1), (709, 1), (1234819, 1)]) (.cons p2 (.cons p3 (.cons p709 (.cons p1234819 .nil)))) (by decide +kernel)
private theorem row25623 : Covered 25623 25624 :=
  one (certified_pair (j:=25623) (d:=51) p10505839951 p10505840053 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8543 : Nat.Prime 8543 :=
  certified_prime (a:=5) (f:=[(2, 1), (4271, 1)]) (.cons p2 (.cons p4271 .nil)) (by decide +kernel)
private theorem p57101413 : Nat.Prime 57101413 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (557, 1), (8543, 1)]) (.cons p2 (.cons p3 (.cons p557 (.cons p8543 .nil)))) (by decide +kernel)
private theorem p10506659993 : Nat.Prime 10506659993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (57101413, 1)]) (.cons p2 (.cons p23 (.cons p57101413 .nil))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p13645013 : Nat.Prime 13645013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1), (3121, 1)]) (.cons p2 (.cons p1093 (.cons p3121 .nil))) (by decide +kernel)
private theorem p10506660011 : Nat.Prime 10506660011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (13645013, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13645013 .nil))))) (by decide +kernel)
private theorem row25624 : Covered 25624 25625 :=
  one (certified_pair (j:=25624) (d:=9) p10506659993 p10506660011 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p42073 : Nat.Prime 42073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p1753 .nil))) (by decide +kernel)
private theorem p21709669 : Nat.Prime 21709669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (42073, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p42073 .nil)))) (by decide +kernel)
private theorem p10507479797 : Nat.Prime 10507479797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (21709669, 1)]) (.cons p2 (.cons p11 (.cons p21709669 .nil))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3193763 : Nat.Prime 3193763 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 2), (859, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p859 .nil)))) (by decide +kernel)
private theorem p10507480271 : Nat.Prime 10507480271 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (47, 1), (3193763, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p3193763 .nil))))) (by decide +kernel)
private theorem row25625 : Covered 25625 25626 :=
  one (certified_pair (j:=25625) (d:=237) p10507479797 p10507480271 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p809701 : Nat.Prime 809701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (2699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2699 .nil)))) (by decide +kernel)
private theorem p10508299579 : Nat.Prime 10508299579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (103, 1), (809701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p809701 .nil))))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p72109 : Nat.Prime 72109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2003, 1)]) (.cons p2 (.cons p3 (.cons p2003 .nil))) (by decide +kernel)
private theorem p39804169 : Nat.Prime 39804169 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (23, 1), (72109, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p72109 .nil)))) (by decide +kernel)
private theorem p10508300617 : Nat.Prime 10508300617 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (39804169, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p39804169 .nil)))) (by decide +kernel)
private theorem row25626 : Covered 25626 25627 :=
  one (certified_pair (j:=25626) (d:=519) p10508299579 p10508300617 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p525455993 : Nat.Prime 525455993 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (53, 1), (269, 1), (271, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p269 (.cons p271 .nil))))) (by decide +kernel)
private theorem p10509119861 : Nat.Prime 10509119861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (525455993, 1)]) (.cons p2 (.cons p5 (.cons p525455993 .nil))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p750437 : Nat.Prime 750437 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (4363, 1)]) (.cons p2 (.cons p43 (.cons p4363 .nil))) (by decide +kernel)
private theorem p13507867 : Nat.Prime 13507867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (750437, 1)]) (.cons p2 (.cons p3 (.cons p750437 .nil))) (by decide +kernel)
private theorem p10509120527 : Nat.Prime 10509120527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (389, 1), (13507867, 1)]) (.cons p2 (.cons p389 (.cons p13507867 .nil))) (by decide +kernel)
private theorem row25627 : Covered 25627 25628 :=
  one (certified_pair (j:=25627) (d:=333) p10509119861 p10509120527 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p10509940211 : Nat.Prime 10509940211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 2), (443, 1), (2801, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p443 (.cons p2801 .nil)))))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1761049 : Nat.Prime 1761049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (31, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p263 .nil)))) (by decide +kernel)
private theorem p10509940433 : Nat.Prime 10509940433 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (373, 1), (1761049, 1)]) (.cons p2 (.cons p373 (.cons p1761049 .nil))) (by decide +kernel)
private theorem row25628 : Covered 25628 25629 :=
  one (certified_pair (j:=25628) (d:=111) p10509940211 p10509940433 (by decide +kernel))
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p722389 : Nat.Prime 722389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1627 .nil)))) (by decide +kernel)
private theorem p10510759951 : Nat.Prime 10510759951 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (97, 1), (722389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p722389 .nil))))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p10510761013 : Nat.Prime 10510761013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (173, 1), (439, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p173 (.cons p439 (.cons p607 .nil)))))) (by decide +kernel)
private theorem row25629 : Covered 25629 25630 :=
  one (certified_pair (j:=25629) (d:=531) p10510759951 p10510761013 (by decide +kernel))
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p229681 : Nat.Prime 229681 :=
  certified_prime (a:=34) (f:=[(2, 4), (3, 2), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p10511580647 : Nat.Prime 10511580647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (467, 1), (229681, 1)]) (.cons p2 (.cons p7 (.cons p467 (.cons p229681 .nil)))) (by decide +kernel)
private theorem p90617 : Nat.Prime 90617 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (241, 1)]) (.cons p2 (.cons p47 (.cons p241 .nil))) (by decide +kernel)
private theorem p1812341 : Nat.Prime 1812341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (90617, 1)]) (.cons p2 (.cons p5 (.cons p90617 .nil))) (by decide +kernel)
private theorem p3624683 : Nat.Prime 3624683 :=
  certified_prime (a:=2) (f:=[(2, 1), (1812341, 1)]) (.cons p2 (.cons p1812341 .nil)) (by decide +kernel)
private theorem p10511580701 : Nat.Prime 10511580701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (3624683, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p3624683 .nil)))) (by decide +kernel)
private theorem row25630 : Covered 25630 25631 :=
  one (certified_pair (j:=25630) (d:=27) p10511580647 p10511580701 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2494637 : Nat.Prime 2494637 :=
  certified_prime (a:=2) (f:=[(2, 2), (769, 1), (811, 1)]) (.cons p2 (.cons p769 (.cons p811 .nil))) (by decide +kernel)
private theorem p10512400319 : Nat.Prime 10512400319 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (43, 1), (2494637, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p2494637 .nil)))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p39157 : Nat.Prime 39157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p251 .nil)))) (by decide +kernel)
private theorem p10512401477 : Nat.Prime 10512401477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (1637, 1), (39157, 1)]) (.cons p2 (.cons p41 (.cons p1637 (.cons p39157 .nil)))) (by decide +kernel)
private theorem row25631 : Covered 25631 25632 :=
  one (certified_pair (j:=25631) (d:=579) p10512400319 p10512401477 (by decide +kernel))
private theorem p8447 : Nat.Prime 8447 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p41 (.cons p103 .nil))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p13829 : Nat.Prime 13829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3457, 1)]) (.cons p2 (.cons p3457 .nil)) (by decide +kernel)
private theorem p10513220671 : Nat.Prime 10513220671 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (8447, 1), (13829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8447 (.cons p13829 .nil))))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p30210407 : Nat.Prime 30210407 :=
  certified_prime (a:=5) (f:=[(2, 1), (2579, 1), (5857, 1)]) (.cons p2 (.cons p2579 (.cons p5857 .nil))) (by decide +kernel)
private theorem p10513221637 : Nat.Prime 10513221637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (30210407, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p30210407 .nil)))) (by decide +kernel)
private theorem row25632 : Covered 25632 25633 :=
  one (certified_pair (j:=25632) (d:=483) p10513220671 p10513221637 (by decide +kernel))
private theorem p2380897 : Nat.Prime 2380897 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (7, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p57141529 : Nat.Prime 57141529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (2380897, 1)]) (.cons p2 (.cons p3 (.cons p2380897 .nil))) (by decide +kernel)
private theorem p10514041337 : Nat.Prime 10514041337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (57141529, 1)]) (.cons p2 (.cons p23 (.cons p57141529 .nil))) (by decide +kernel)
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p15307 : Nat.Prime 15307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p2551 .nil))) (by decide +kernel)
private theorem p10514041547 : Nat.Prime 10514041547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (59, 1), (5821, 1), (15307, 1)]) (.cons p2 (.cons p59 (.cons p5821 (.cons p15307 .nil)))) (by decide +kernel)
private theorem row25633 : Covered 25633 25634 :=
  one (certified_pair (j:=25633) (d:=105) p10514041337 p10514041547 (by decide +kernel))
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p10514860493 : Nat.Prime 10514860493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (47, 1), (563, 1), (2423, 1)]) (.cons p2 (.cons p41 (.cons p47 (.cons p563 (.cons p2423 .nil))))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p10514863031 : Nat.Prime 10514863031 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (47, 1), (131, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p47 (.cons p131 (.cons p787 .nil))))))) (by decide +kernel)
private theorem row25634 : Covered 25634 25635 :=
  one (certified_pair (j:=25634) (d:=1269) p10514860493 p10514863031 (by decide +kernel))
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p5641 : Nat.Prime 5641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p51547459 : Nat.Prime 51547459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1523, 1), (5641, 1)]) (.cons p2 (.cons p3 (.cons p1523 (.cons p5641 .nil)))) (by decide +kernel)
private theorem p10515681637 : Nat.Prime 10515681637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (51547459, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p51547459 .nil)))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p10515682591 : Nat.Prime 10515682591 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (157, 1), (313, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p157 (.cons p313 (.cons p1019 .nil))))))) (by decide +kernel)
private theorem row25635 : Covered 25635 25636 :=
  one (certified_pair (j:=25635) (d:=477) p10515681637 p10515682591 (by decide +kernel))
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p118801 : Nat.Prime 118801 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 3), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10516502123 : Nat.Prime 10516502123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (6323, 1), (118801, 1)]) (.cons p2 (.cons p7 (.cons p6323 (.cons p118801 .nil)))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p233617 : Nat.Prime 233617 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (31, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p157 .nil)))) (by decide +kernel)
private theorem p10516502873 : Nat.Prime 10516502873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (331, 1), (233617, 1)]) (.cons p2 (.cons p17 (.cons p331 (.cons p233617 .nil)))) (by decide +kernel)
private theorem row25636 : Covered 25636 25637 :=
  one (certified_pair (j:=25636) (d:=375) p10516502123 p10516502873 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p470153 : Nat.Prime 470153 :=
  certified_prime (a:=5) (f:=[(2, 3), (17, 1), (3457, 1)]) (.cons p2 (.cons p17 (.cons p3457 .nil))) (by decide +kernel)
private theorem p10517322611 : Nat.Prime 10517322611 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 1), (2237, 1), (470153, 1)]) (.cons p2 (.cons p5 (.cons p2237 (.cons p470153 .nil)))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p14713 : Nat.Prime 14713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p613 .nil))) (by decide +kernel)
private theorem p10517323217 : Nat.Prime 10517323217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (43, 1), (1039, 1), (14713, 1)]) (.cons p2 (.cons p43 (.cons p1039 (.cons p14713 .nil)))) (by decide +kernel)
private theorem row25637 : Covered 25637 25638 :=
  one (certified_pair (j:=25637) (d:=303) p10517322611 p10517323217 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p46771 : Nat.Prime 46771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p10518143107 : Nat.Prime 10518143107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (1013, 1), (46771, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1013 (.cons p46771 .nil))))) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p396971 : Nat.Prime 396971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (53, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p107 .nil))))) (by decide +kernel)
private theorem p10518143617 : Nat.Prime 10518143617 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 7), (3, 2), (23, 1), (396971, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p396971 .nil)))) (by decide +kernel)
private theorem row25638 : Covered 25638 25639 :=
  one (certified_pair (j:=25638) (d:=255) p10518143107 p10518143617 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p179327 : Nat.Prime 179327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (12809, 1)]) (.cons p2 (.cons p7 (.cons p12809 .nil))) (by decide +kernel)
private theorem p10518963167 : Nat.Prime 10518963167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (139, 1), (211, 1), (179327, 1)]) (.cons p2 (.cons p139 (.cons p211 (.cons p179327 .nil)))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p12433 : Nat.Prime 12433 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p10518964517 : Nat.Prime 10518964517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (6823, 1), (12433, 1)]) (.cons p2 (.cons p31 (.cons p6823 (.cons p12433 .nil)))) (by decide +kernel)
private theorem row25639 : Covered 25639 25640 :=
  one (certified_pair (j:=25639) (d:=675) p10518963167 p10518964517 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p21617 : Nat.Prime 21617 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p193 .nil))) (by decide +kernel)
private theorem p121661 : Nat.Prime 121661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p79 .nil))))) (by decide +kernel)
private theorem p10519783349 : Nat.Prime 10519783349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (21617, 1), (121661, 1)]) (.cons p2 (.cons p21617 (.cons p121661 .nil))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1900937 : Nat.Prime 1900937 :=
  certified_prime (a:=3) (f:=[(2, 3), (127, 1), (1871, 1)]) (.cons p2 (.cons p127 (.cons p1871 .nil))) (by decide +kernel)
private theorem p10519785359 : Nat.Prime 10519785359 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (2767, 1), (1900937, 1)]) (.cons p2 (.cons p2767 (.cons p1900937 .nil))) (by decide +kernel)
private theorem row25640 : Covered 25640 25641 :=
  one (certified_pair (j:=25640) (d:=1005) p10519783349 p10519785359 (by decide +kernel))
private theorem p13537 : Nat.Prime 13537 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p129529 : Nat.Prime 129529 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 2), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p10520604439 : Nat.Prime 10520604439 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13537, 1), (129529, 1)]) (.cons p2 (.cons p3 (.cons p13537 (.cons p129529 .nil)))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p63397 : Nat.Prime 63397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (587, 1)]) (.cons p2 (.cons p3 (.cons p587 .nil))) (by decide +kernel)
private theorem p10520605357 : Nat.Prime 10520605357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13829, 1), (63397, 1)]) (.cons p2 (.cons p3 (.cons p13829 (.cons p63397 .nil)))) (by decide +kernel)
private theorem row25641 : Covered 25641 25642 :=
  one (certified_pair (j:=25641) (d:=459) p10520604439 p10520605357 (by decide +kernel))
private theorem p12821 : Nat.Prime 12821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p641 .nil))) (by decide +kernel)
private theorem p10521425441 : Nat.Prime 10521425441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (23, 1), (223, 1), (12821, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p223 (.cons p12821 .nil))))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p124759 : Nat.Prime 124759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (29, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p239 .nil)))) (by decide +kernel)
private theorem p10521425507 : Nat.Prime 10521425507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (149, 1), (283, 1), (124759, 1)]) (.cons p2 (.cons p149 (.cons p283 (.cons p124759 .nil)))) (by decide +kernel)
private theorem row25642 : Covered 25642 25643 :=
  one (certified_pair (j:=25642) (d:=33) p10521425441 p10521425507 (by decide +kernel))
private theorem p119570977 : Nat.Prime 119570977 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 2), (37, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p229 .nil))))) (by decide +kernel)
private theorem p10522245977 : Nat.Prime 10522245977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (119570977, 1)]) (.cons p2 (.cons p11 (.cons p119570977 .nil))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p481303 : Nat.Prime 481303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p10522246187 : Nat.Prime 10522246187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (643, 1), (481303, 1)]) (.cons p2 (.cons p17 (.cons p643 (.cons p481303 .nil)))) (by decide +kernel)
private theorem row25643 : Covered 25643 25644 :=
  one (certified_pair (j:=25643) (d:=105) p10522245977 p10522246187 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p10523066677 : Nat.Prime 10523066677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (599, 1), (911, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p911 (.cons p1607 .nil))))) (by decide +kernel)
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p10523066767 : Nat.Prime 10523066767 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (67, 1), (193, 1), (5897, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 (.cons p193 (.cons p5897 .nil)))))) (by decide +kernel)
private theorem row25644 : Covered 25644 25645 :=
  one (certified_pair (j:=25644) (d:=45) p10523066677 p10523066767 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p8784547 : Nat.Prime 8784547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (71, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 (.cons p1213 .nil))))) (by decide +kernel)
private theorem p10523887307 : Nat.Prime 10523887307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (599, 1), (8784547, 1)]) (.cons p2 (.cons p599 (.cons p8784547 .nil))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p128591 : Nat.Prime 128591 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p167 .nil))))) (by decide +kernel)
private theorem p263097187 : Nat.Prime 263097187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (128591, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p128591 .nil))))) (by decide +kernel)
private theorem p10523887481 : Nat.Prime 10523887481 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (263097187, 1)]) (.cons p2 (.cons p5 (.cons p263097187 .nil))) (by decide +kernel)
private theorem row25645 : Covered 25645 25646 :=
  one (certified_pair (j:=25645) (d:=87) p10523887307 p10523887481 (by decide +kernel))
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p23117 : Nat.Prime 23117 :=
  certified_prime (a:=2) (f:=[(2, 2), (5779, 1)]) (.cons p2 (.cons p5779 .nil)) (by decide +kernel)
private theorem p375882421 : Nat.Prime 375882421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (271, 1), (23117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 (.cons p23117 .nil))))) (by decide +kernel)
private theorem p10524707789 : Nat.Prime 10524707789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (375882421, 1)]) (.cons p2 (.cons p7 (.cons p375882421 .nil))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p121921 : Nat.Prime 121921 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p5262354203 : Nat.Prime 5262354203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (3083, 1), (121921, 1)]) (.cons p2 (.cons p7 (.cons p3083 (.cons p121921 .nil)))) (by decide +kernel)
private theorem p10524708407 : Nat.Prime 10524708407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5262354203, 1)]) (.cons p2 (.cons p5262354203 .nil)) (by decide +kernel)
private theorem row25646 : Covered 25646 25647 :=
  one (certified_pair (j:=25646) (d:=309) p10524707789 p10524708407 (by decide +kernel))
private theorem p14759 : Nat.Prime 14759 :=
  certified_prime (a:=17) (f:=[(2, 1), (47, 1), (157, 1)]) (.cons p2 (.cons p47 (.cons p157 .nil))) (by decide +kernel)
private theorem p10525528441 : Nat.Prime 10525528441 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (283, 1), (14759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p283 (.cons p14759 .nil)))))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p103191463 : Nat.Prime 103191463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (11, 2), (17, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p929 .nil))))) (by decide +kernel)
private theorem p10525529227 : Nat.Prime 10525529227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (103191463, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103191463 .nil)))) (by decide +kernel)
private theorem row25647 : Covered 25647 25648 :=
  one (certified_pair (j:=25647) (d:=393) p10525528441 p10525529227 (by decide +kernel))
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p1040153 : Nat.Prime 1040153 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (5653, 1)]) (.cons p2 (.cons p23 (.cons p5653 .nil))) (by decide +kernel)
private theorem p20803061 : Nat.Prime 20803061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1040153, 1)]) (.cons p2 (.cons p5 (.cons p1040153 .nil))) (by decide +kernel)
private theorem p10526348867 : Nat.Prime 10526348867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (20803061, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p20803061 .nil)))) (by decide +kernel)
private theorem p7229 : Nat.Prime 7229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (139, 1)]) (.cons p2 (.cons p13 (.cons p139 .nil))) (by decide +kernel)
private theorem p10279639 : Nat.Prime 10279639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1), (7229, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p7229 .nil)))) (by decide +kernel)
private theorem p10526350337 : Nat.Prime 10526350337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 10), (10279639, 1)]) (.cons p2 (.cons p10279639 .nil)) (by decide +kernel)
private theorem row25648 : Covered 25648 25649 :=
  one (certified_pair (j:=25648) (d:=735) p10526348867 p10526350337 (by decide +kernel))
private theorem p70001 : Nat.Prime 70001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 4), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p75193 : Nat.Prime 75193 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p241 .nil)))) (by decide +kernel)
private theorem p10527170387 : Nat.Prime 10527170387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (70001, 1), (75193, 1)]) (.cons p2 (.cons p70001 (.cons p75193 .nil))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p93992593 : Nat.Prime 93992593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (229, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p229 (.cons p503 .nil))))) (by decide +kernel)
private theorem p10527170417 : Nat.Prime 10527170417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (93992593, 1)]) (.cons p2 (.cons p7 (.cons p93992593 .nil))) (by decide +kernel)
private theorem row25649 : Covered 25649 25650 :=
  one (certified_pair (j:=25649) (d:=15) p10527170387 p10527170417 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p536923 : Nat.Prime 536923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (61, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p163 .nil)))) (by decide +kernel)
private theorem p2147693 : Nat.Prime 2147693 :=
  certified_prime (a:=2) (f:=[(2, 2), (536923, 1)]) (.cons p2 (.cons p536923 .nil)) (by decide +kernel)
private theorem p10527991087 : Nat.Prime 10527991087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (43, 1), (2147693, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p2147693 .nil))))) (by decide +kernel)
private theorem p801217 : Nat.Prime 801217 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 .nil)))) (by decide +kernel)
private theorem p10527991381 : Nat.Prime 10527991381 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (73, 1), (801217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p801217 .nil))))) (by decide +kernel)
private theorem row25650 : Covered 25650 25651 :=
  one (certified_pair (j:=25650) (d:=147) p10527991087 p10527991381 (by decide +kernel))
private theorem p14767 : Nat.Prime 14767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p178249 : Nat.Prime 178249 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p10528811933 : Nat.Prime 10528811933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (14767, 1), (178249, 1)]) (.cons p2 (.cons p14767 (.cons p178249 .nil))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2809181 : Nat.Prime 2809181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (113, 2)]) (.cons p2 (.cons p5 (.cons p11 (.cons p113 .nil)))) (by decide +kernel)
private theorem p5618363 : Nat.Prime 5618363 :=
  certified_prime (a:=2) (f:=[(2, 1), (2809181, 1)]) (.cons p2 (.cons p2809181 .nil)) (by decide +kernel)
private theorem p10528812263 : Nat.Prime 10528812263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (937, 1), (5618363, 1)]) (.cons p2 (.cons p937 (.cons p5618363 .nil))) (by decide +kernel)
private theorem row25651 : Covered 25651 25652 :=
  one (certified_pair (j:=25651) (d:=165) p10528811933 p10528812263 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p526429 : Nat.Prime 526429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (2089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2089 .nil)))) (by decide +kernel)
private theorem p10529632859 : Nat.Prime 10529632859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 1), (137, 1), (526429, 1)]) (.cons p2 (.cons p73 (.cons p137 (.cons p526429 .nil)))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p68699 : Nat.Prime 68699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (701, 1)]) (.cons p2 (.cons p7 (.cons p701 .nil))) (by decide +kernel)
private theorem p10529633129 : Nat.Prime 10529633129 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (17, 1), (23, 1), (68699, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p68699 .nil))))) (by decide +kernel)
private theorem row25652 : Covered 25652 25653 :=
  one (certified_pair (j:=25652) (d:=135) p10529632859 p10529633129 (by decide +kernel))
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p35401 : Nat.Prime 35401 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10530452263 : Nat.Prime 10530452263 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (4507, 1), (35401, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4507 (.cons p35401 .nil))))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p47563 : Nat.Prime 47563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7927, 1)]) (.cons p2 (.cons p3 (.cons p7927 .nil))) (by decide +kernel)
private theorem p1426891 : Nat.Prime 1426891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (47563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47563 .nil)))) (by decide +kernel)
private theorem p10530455581 : Nat.Prime 10530455581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (41, 1), (1426891, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p1426891 .nil))))) (by decide +kernel)
private theorem row25653 : Covered 25653 25654 :=
  one (certified_pair (j:=25653) (d:=1659) p10530452263 p10530455581 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p28219 : Nat.Prime 28219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4703, 1)]) (.cons p2 (.cons p3 (.cons p4703 .nil))) (by decide +kernel)
private theorem p10531274363 : Nat.Prime 10531274363 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (23, 1), (61, 1), (28219, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 (.cons p61 (.cons p28219 .nil)))))) (by decide +kernel)
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p6582047 : Nat.Prime 6582047 :=
  certified_prime (a:=5) (f:=[(2, 1), (1093, 1), (3011, 1)]) (.cons p2 (.cons p1093 (.cons p3011 .nil))) (by decide +kernel)
private theorem p52656377 : Nat.Prime 52656377 :=
  certified_prime (a:=3) (f:=[(2, 3), (6582047, 1)]) (.cons p2 (.cons p6582047 .nil)) (by decide +kernel)
private theorem p10531275401 : Nat.Prime 10531275401 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (52656377, 1)]) (.cons p2 (.cons p5 (.cons p52656377 .nil))) (by decide +kernel)
private theorem row25654 : Covered 25654 25655 :=
  one (certified_pair (j:=25654) (d:=519) p10531274363 p10531275401 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7027 : Nat.Prime 7027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p374701 : Nat.Prime 374701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (1249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p10532095709 : Nat.Prime 10532095709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7027, 1), (374701, 1)]) (.cons p2 (.cons p7027 (.cons p374701 .nil))) (by decide +kernel)
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p44843 : Nat.Prime 44843 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3203, 1)]) (.cons p2 (.cons p7 (.cons p3203 .nil))) (by decide +kernel)
private theorem p10532096039 : Nat.Prime 10532096039 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (43, 1), (2731, 1), (44843, 1)]) (.cons p2 (.cons p43 (.cons p2731 (.cons p44843 .nil)))) (by decide +kernel)
private theorem row25655 : Covered 25655 25656 :=
  one (certified_pair (j:=25655) (d:=165) p10532095709 p10532096039 (by decide +kernel))
private theorem p15133501 : Nat.Prime 15133501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p59 .nil))))) (by decide +kernel)
private theorem p10532916697 : Nat.Prime 10532916697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (15133501, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p15133501 .nil)))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p382709 : Nat.Prime 382709 :=
  certified_prime (a:=2) (f:=[(2, 2), (241, 1), (397, 1)]) (.cons p2 (.cons p241 (.cons p397 .nil))) (by decide +kernel)
private theorem p10532917099 : Nat.Prime 10532917099 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (3, 2), (11, 1), (139, 1), (382709, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p382709 .nil))))) (by decide +kernel)
private theorem row25656 : Covered 25656 25657 :=
  one (certified_pair (j:=25656) (d:=201) p10532916697 p10532917099 (by decide +kernel))
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p10243 : Nat.Prime 10243 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p752409809 : Nat.Prime 752409809 :=
  certified_prime (a:=3) (f:=[(2, 4), (4591, 1), (10243, 1)]) (.cons p2 (.cons p4591 (.cons p10243 .nil))) (by decide +kernel)
private theorem p10533737327 : Nat.Prime 10533737327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (752409809, 1)]) (.cons p2 (.cons p7 (.cons p752409809 .nil))) (by decide +kernel)
private theorem p2203711 : Nat.Prime 2203711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (29, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p10533738581 : Nat.Prime 10533738581 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (239, 1), (2203711, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p2203711 .nil)))) (by decide +kernel)
private theorem row25657 : Covered 25657 25658 :=
  one (certified_pair (j:=25657) (d:=627) p10533737327 p10533738581 (by decide +kernel))
private theorem p11251 : Nat.Prime 11251 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 4)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p12653 : Nat.Prime 12653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3163, 1)]) (.cons p2 (.cons p3163 .nil)) (by decide +kernel)
private theorem p10534558823 : Nat.Prime 10534558823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (11251, 1), (12653, 1)]) (.cons p2 (.cons p37 (.cons p11251 (.cons p12653 .nil)))) (by decide +kernel)
private theorem p589181 : Nat.Prime 589181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (89, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p331 .nil)))) (by decide +kernel)
private theorem p3535087 : Nat.Prime 3535087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (589181, 1)]) (.cons p2 (.cons p3 (.cons p589181 .nil))) (by decide +kernel)
private theorem p10534559261 : Nat.Prime 10534559261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (149, 1), (3535087, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p3535087 .nil)))) (by decide +kernel)
private theorem row25658 : Covered 25658 25659 :=
  one (certified_pair (j:=25658) (d:=219) p10534558823 p10534559261 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p10535379571 : Nat.Prime 10535379571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (1097, 1), (6277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1097 (.cons p6277 .nil)))))) (by decide +kernel)
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p10535380753 : Nat.Prime 10535380753 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (31, 1), (157, 1), (3469, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p157 (.cons p3469 .nil)))))) (by decide +kernel)
private theorem row25659 : Covered 25659 25660 :=
  one (certified_pair (j:=25659) (d:=591) p10535379571 p10535380753 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p12203 : Nat.Prime 12203 :=
  certified_prime (a:=2) (f:=[(2, 1), (6101, 1)]) (.cons p2 (.cons p6101 .nil)) (by decide +kernel)
private theorem p317279 : Nat.Prime 317279 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (12203, 1)]) (.cons p2 (.cons p13 (.cons p12203 .nil))) (by decide +kernel)
private theorem p752585789 : Nat.Prime 752585789 :=
  certified_prime (a:=2) (f:=[(2, 2), (593, 1), (317279, 1)]) (.cons p2 (.cons p593 (.cons p317279 .nil))) (by decide +kernel)
private theorem p10536201047 : Nat.Prime 10536201047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (752585789, 1)]) (.cons p2 (.cons p7 (.cons p752585789 .nil))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p10536201581 : Nat.Prime 10536201581 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (5, 1), (67, 1), (1091, 1), (7207, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1091 (.cons p7207 .nil))))) (by decide +kernel)
private theorem row25660 : Covered 25660 25661 :=
  one (certified_pair (j:=25660) (d:=267) p10536201047 p10536201581 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p370813 : Nat.Prime 370813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p82320487 : Nat.Prime 82320487 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (37, 1), (370813, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p370813 .nil)))) (by decide +kernel)
private theorem p329281949 : Nat.Prime 329281949 :=
  certified_prime (a:=2) (f:=[(2, 2), (82320487, 1)]) (.cons p2 (.cons p82320487 .nil)) (by decide +kernel)
private theorem p10537022369 : Nat.Prime 10537022369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (329281949, 1)]) (.cons p2 (.cons p329281949 .nil)) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p149491 : Nat.Prime 149491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p151 .nil))))) (by decide +kernel)
private theorem p10537022627 : Nat.Prime 10537022627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (2711, 1), (149491, 1)]) (.cons p2 (.cons p13 (.cons p2711 (.cons p149491 .nil)))) (by decide +kernel)
private theorem row25661 : Covered 25661 25662 :=
  one (certified_pair (j:=25661) (d:=129) p10537022369 p10537022627 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p1318549 : Nat.Prime 1318549 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1427 .nil))))) (by decide +kernel)
private theorem p585435757 : Nat.Prime 585435757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (1318549, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1318549 .nil)))) (by decide +kernel)
private theorem p10537843627 : Nat.Prime 10537843627 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (585435757, 1)]) (.cons p2 (.cons p3 (.cons p585435757 .nil))) (by decide +kernel)
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p10537843801 : Nat.Prime 10537843801 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (5, 2), (11, 1), (439, 1), (3637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p439 (.cons p3637 .nil)))))) (by decide +kernel)
private theorem row25662 : Covered 25662 25663 :=
  one (certified_pair (j:=25662) (d:=87) p10537843627 p10537843801 (by decide +kernel))
private theorem p12141319 : Nat.Prime 12141319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (61, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p677 .nil))))) (by decide +kernel)
private theorem p10538664893 : Nat.Prime 10538664893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (12141319, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p12141319 .nil)))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1053866503 : Nat.Prime 1053866503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1), (293, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p293 (.cons p809 .nil)))))) (by decide +kernel)
private theorem p10538665031 : Nat.Prime 10538665031 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1053866503, 1)]) (.cons p2 (.cons p5 (.cons p1053866503 .nil))) (by decide +kernel)
private theorem row25663 : Covered 25663 25664 :=
  one (certified_pair (j:=25663) (d:=69) p10538664893 p10538665031 (by decide +kernel))
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p622901 : Nat.Prime 622901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (6229, 1)]) (.cons p2 (.cons p5 (.cons p6229 .nil))) (by decide +kernel)
private theorem p11212219 : Nat.Prime 11212219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (622901, 1)]) (.cons p2 (.cons p3 (.cons p622901 .nil))) (by decide +kernel)
private theorem p10539485861 : Nat.Prime 10539485861 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (47, 1), (11212219, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p11212219 .nil)))) (by decide +kernel)
private theorem p8458657 : Nat.Prime 8458657 :=
  certified_prime (a:=37) (f:=[(2, 5), (3, 1), (17, 1), (71, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 (.cons p73 .nil))))) (by decide +kernel)
private theorem p10539486623 : Nat.Prime 10539486623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (89, 1), (8458657, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p8458657 .nil)))) (by decide +kernel)
private theorem row25664 : Covered 25664 25665 :=
  one (certified_pair (j:=25664) (d:=381) p10539485861 p10539486623 (by decide +kernel))
private theorem p10540307191 : Nat.Prime 10540307191 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (17, 1), (19, 1), (79, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p19 (.cons p79 (.cons p281 .nil)))))))) (by decide +kernel)
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p715859 : Nat.Prime 715859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (2503, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p2503 .nil)))) (by decide +kernel)
private theorem p10540307917 : Nat.Prime 10540307917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (409, 1), (715859, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p715859 .nil)))) (by decide +kernel)
private theorem row25665 : Covered 25665 25666 :=
  one (certified_pair (j:=25665) (d:=363) p10540307191 p10540307917 (by decide +kernel))
private theorem p16273 : Nat.Prime 16273 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p239571107 : Nat.Prime 239571107 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (433, 1), (16273, 1)]) (.cons p2 (.cons p17 (.cons p433 (.cons p16273 .nil)))) (by decide +kernel)
private theorem p10541128709 : Nat.Prime 10541128709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (239571107, 1)]) (.cons p2 (.cons p11 (.cons p239571107 .nil))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17509 : Nat.Prime 17509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p1459 .nil))) (by decide +kernel)
private theorem p1015523 : Nat.Prime 1015523 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (17509, 1)]) (.cons p2 (.cons p29 (.cons p17509 .nil))) (by decide +kernel)
private theorem p30465691 : Nat.Prime 30465691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1015523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1015523 .nil)))) (by decide +kernel)
private theorem p10541129087 : Nat.Prime 10541129087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (173, 1), (30465691, 1)]) (.cons p2 (.cons p173 (.cons p30465691 .nil))) (by decide +kernel)
private theorem row25666 : Covered 25666 25667 :=
  one (certified_pair (j:=25666) (d:=189) p10541128709 p10541129087 (by decide +kernel))
private theorem p50741 : Nat.Prime 50741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1317743771 : Nat.Prime 1317743771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (53, 1), (50741, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p50741 .nil))))) (by decide +kernel)
private theorem p10541950169 : Nat.Prime 10541950169 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1317743771, 1)]) (.cons p2 (.cons p1317743771 .nil)) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p387031 : Nat.Prime 387031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p10541950379 : Nat.Prime 10541950379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13619, 1), (387031, 1)]) (.cons p2 (.cons p13619 (.cons p387031 .nil))) (by decide +kernel)
private theorem row25667 : Covered 25667 25668 :=
  one (certified_pair (j:=25667) (d:=105) p10541950169 p10541950379 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p12073 : Nat.Prime 12073 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p1757128567 : Nat.Prime 1757128567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (127, 1), (191, 1), (12073, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p191 (.cons p12073 .nil))))) (by decide +kernel)
private theorem p10542771403 : Nat.Prime 10542771403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1757128567, 1)]) (.cons p2 (.cons p3 (.cons p1757128567 .nil))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11483 : Nat.Prime 11483 :=
  certified_prime (a:=2) (f:=[(2, 1), (5741, 1)]) (.cons p2 (.cons p5741 .nil)) (by decide +kernel)
private theorem p10542771961 : Nat.Prime 10542771961 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (1093, 1), (11483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1093 (.cons p11483 .nil)))))) (by decide +kernel)
private theorem row25668 : Covered 25668 25669 :=
  one (certified_pair (j:=25668) (d:=279) p10542771403 p10542771961 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p127733 : Nat.Prime 127733 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2903, 1)]) (.cons p2 (.cons p11 (.cons p2903 .nil))) (by decide +kernel)
private theorem p10543592753 : Nat.Prime 10543592753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (67, 1), (127733, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p67 (.cons p127733 .nil))))) (by decide +kernel)
private theorem p2655817 : Nat.Prime 2655817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (41, 1), (2699, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2699 .nil)))) (by decide +kernel)
private theorem p10543593491 : Nat.Prime 10543593491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (397, 1), (2655817, 1)]) (.cons p2 (.cons p5 (.cons p397 (.cons p2655817 .nil)))) (by decide +kernel)
private theorem row25669 : Covered 25669 25670 :=
  one (certified_pair (j:=25669) (d:=369) p10543592753 p10543593491 (by decide +kernel))
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p14207 : Nat.Prime 14207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7103, 1)]) (.cons p2 (.cons p7103 .nil)) (by decide +kernel)
private theorem p113657 : Nat.Prime 113657 :=
  certified_prime (a:=3) (f:=[(2, 3), (14207, 1)]) (.cons p2 (.cons p14207 .nil)) (by decide +kernel)
private theorem p10544414519 : Nat.Prime 10544414519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (4217, 1), (113657, 1)]) (.cons p2 (.cons p11 (.cons p4217 (.cons p113657 .nil)))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p12923 : Nat.Prime 12923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p25847 : Nat.Prime 25847 :=
  certified_prime (a:=5) (f:=[(2, 1), (12923, 1)]) (.cons p2 (.cons p12923 .nil)) (by decide +kernel)
private theorem p155083 : Nat.Prime 155083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (25847, 1)]) (.cons p2 (.cons p3 (.cons p25847 .nil))) (by decide +kernel)
private theorem p930499 : Nat.Prime 930499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (155083, 1)]) (.cons p2 (.cons p3 (.cons p155083 .nil))) (by decide +kernel)
private theorem p10544414669 : Nat.Prime 10544414669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2833, 1), (930499, 1)]) (.cons p2 (.cons p2833 (.cons p930499 .nil))) (by decide +kernel)
private theorem row25670 : Covered 25670 25671 :=
  one (certified_pair (j:=25670) (d:=75) p10544414519 p10544414669 (by decide +kernel))
private theorem p10545235843 : Nat.Prime 10545235843 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (53, 1), (79, 1), (107, 1), (3923, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p79 (.cons p107 (.cons p3923 .nil)))))) (by decide +kernel)
private theorem p326923 : Nat.Prime 326923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1307693 : Nat.Prime 1307693 :=
  certified_prime (a:=2) (f:=[(2, 2), (326923, 1)]) (.cons p2 (.cons p326923 .nil)) (by decide +kernel)
private theorem p10545236353 : Nat.Prime 10545236353 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 7), (3, 2), (7, 1), (1307693, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1307693 .nil)))) (by decide +kernel)
private theorem row25671 : Covered 25671 25672 :=
  one (certified_pair (j:=25671) (d:=255) p10545235843 p10545236353 (by decide +kernel))
private theorem p51349 : Nat.Prime 51349 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (11, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p389 .nil)))) (by decide +kernel)
private theorem p1054605763 : Nat.Prime 1054605763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (163, 1), (51349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 (.cons p51349 .nil))))) (by decide +kernel)
private theorem p10546057631 : Nat.Prime 10546057631 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1054605763, 1)]) (.cons p2 (.cons p5 (.cons p1054605763 .nil))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p25673 : Nat.Prime 25673 :=
  certified_prime (a:=3) (f:=[(2, 3), (3209, 1)]) (.cons p2 (.cons p3209 .nil)) (by decide +kernel)
private theorem p51347 : Nat.Prime 51347 :=
  certified_prime (a:=2) (f:=[(2, 1), (25673, 1)]) (.cons p2 (.cons p25673 .nil)) (by decide +kernel)
private theorem p10546057637 : Nat.Prime 10546057637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (51347, 2)]) (.cons p2 (.cons p51347 .nil)) (by decide +kernel)
private theorem row25672 : Covered 25672 25673 :=
  one (certified_pair (j:=25672) (d:=3) p10546057631 p10546057637 (by decide +kernel))
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p376674247 : Nat.Prime 376674247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (211, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 (.cons p2543 .nil))))) (by decide +kernel)
private theorem p10546878917 : Nat.Prime 10546878917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (376674247, 1)]) (.cons p2 (.cons p7 (.cons p376674247 .nil))) (by decide +kernel)
private theorem p36877201 : Nat.Prime 36877201 :=
  certified_prime (a:=41) (f:=[(2, 4), (3, 1), (5, 2), (79, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p389 .nil))))) (by decide +kernel)
private theorem p10546879487 : Nat.Prime 10546879487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (36877201, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p36877201 .nil)))) (by decide +kernel)
private theorem row25673 : Covered 25673 25674 :=
  one (certified_pair (j:=25673) (d:=285) p10546878917 p10546879487 (by decide +kernel))
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p92523689 : Nat.Prime 92523689 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (89, 1), (4481, 1)]) (.cons p2 (.cons p29 (.cons p89 (.cons p4481 .nil)))) (by decide +kernel)
private theorem p10547700547 : Nat.Prime 10547700547 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (92523689, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p92523689 .nil)))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p10547701057 : Nat.Prime 10547701057 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 6), (3, 2), (3529, 1), (5189, 1)]) (.cons p2 (.cons p3 (.cons p3529 (.cons p5189 .nil)))) (by decide +kernel)
private theorem row25674 : Covered 25674 25675 :=
  one (certified_pair (j:=25674) (d:=255) p10547700547 p10547701057 (by decide +kernel))
private theorem p8059 : Nat.Prime 8059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p39360157 : Nat.Prime 39360157 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (11, 1), (37, 1), (8059, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p8059 .nil))))) (by decide +kernel)
private theorem p10548522077 : Nat.Prime 10548522077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 1), (39360157, 1)]) (.cons p2 (.cons p67 (.cons p39360157 .nil))) (by decide +kernel)
private theorem p18329 : Nat.Prime 18329 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p10548522791 : Nat.Prime 10548522791 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (233, 1), (18329, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p233 (.cons p18329 .nil)))))) (by decide +kernel)
private theorem row25675 : Covered 25675 25676 :=
  one (certified_pair (j:=25675) (d:=357) p10548522077 p10548522791 (by decide +kernel))
private theorem p40927 : Nat.Prime 40927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p359 .nil)))) (by decide +kernel)
private theorem p29467441 : Nat.Prime 29467441 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (40927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p40927 .nil)))) (by decide +kernel)
private theorem p10549343879 : Nat.Prime 10549343879 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (179, 1), (29467441, 1)]) (.cons p2 (.cons p179 (.cons p29467441 .nil))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10549344317 : Nat.Prime 10549344317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (2003, 1), (2381, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p2003 (.cons p2381 .nil))))) (by decide +kernel)
private theorem row25676 : Covered 25676 25677 :=
  one (certified_pair (j:=25676) (d:=219) p10549343879 p10549344317 (by decide +kernel))
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p37369 : Nat.Prime 37369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p10550165557 : Nat.Prime 10550165557 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (3361, 1), (37369, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3361 (.cons p37369 .nil))))) (by decide +kernel)
private theorem p39074689 : Nat.Prime 39074689 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (107, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p317 .nil)))) (by decide +kernel)
private theorem p10550166031 : Nat.Prime 10550166031 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (39074689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p39074689 .nil)))) (by decide +kernel)
private theorem row25677 : Covered 25677 25678 :=
  one (certified_pair (j:=25677) (d:=237) p10550165557 p10550166031 (by decide +kernel))
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p10550986727 : Nat.Prime 10550986727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (79, 1), (83, 1), (6761, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p79 (.cons p83 (.cons p6761 .nil)))))) (by decide +kernel)
private theorem p10169 : Nat.Prime 10169 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p23581 : Nat.Prime 23581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p10550988317 : Nat.Prime 10550988317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (10169, 1), (23581, 1)]) (.cons p2 (.cons p11 (.cons p10169 (.cons p23581 .nil)))) (by decide +kernel)
private theorem row25678 : Covered 25678 25679 :=
  one (certified_pair (j:=25678) (d:=795) p10550986727 p10550988317 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p10551809141 : Nat.Prime 10551809141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (1657, 1), (10271, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1657 (.cons p10271 .nil))))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p10551809423 : Nat.Prime 10551809423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (83, 1), (139, 1), (5939, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p83 (.cons p139 (.cons p5939 .nil)))))) (by decide +kernel)
private theorem row25679 : Covered 25679 25680 :=
  one (certified_pair (j:=25679) (d:=141) p10551809141 p10551809423 (by decide +kernel))
private theorem p749051 : Nat.Prime 749051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (71, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p211 .nil)))) (by decide +kernel)
private theorem p10552630489 : Nat.Prime 10552630489 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (587, 1), (749051, 1)]) (.cons p2 (.cons p3 (.cons p587 (.cons p749051 .nil)))) (by decide +kernel)
private theorem p321413 : Nat.Prime 321413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (883, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p883 .nil)))) (by decide +kernel)
private theorem p293128657 : Nat.Prime 293128657 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (321413, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p321413 .nil)))) (by decide +kernel)
private theorem p1758771943 : Nat.Prime 1758771943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (293128657, 1)]) (.cons p2 (.cons p3 (.cons p293128657 .nil))) (by decide +kernel)
private theorem p10552631659 : Nat.Prime 10552631659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1758771943, 1)]) (.cons p2 (.cons p3 (.cons p1758771943 .nil))) (by decide +kernel)
private theorem row25680 : Covered 25680 25681 :=
  one (certified_pair (j:=25680) (d:=585) p10552630489 p10552631659 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p27253 : Nat.Prime 27253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p11446261 : Nat.Prime 11446261 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (27253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p27253 .nil))))) (by decide +kernel)
private theorem p10553452643 : Nat.Prime 10553452643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (461, 1), (11446261, 1)]) (.cons p2 (.cons p461 (.cons p11446261 .nil))) (by decide +kernel)
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p10553453153 : Nat.Prime 10553453153 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (11, 1), (4649, 1), (6449, 1)]) (.cons p2 (.cons p11 (.cons p4649 (.cons p6449 .nil)))) (by decide +kernel)
private theorem row25681 : Covered 25681 25682 :=
  one (certified_pair (j:=25681) (d:=255) p10553452643 p10553453153 (by decide +kernel))
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p112921 : Nat.Prime 112921 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p941 .nil)))) (by decide +kernel)
private theorem p10554274187 : Nat.Prime 10554274187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (2749, 1), (112921, 1)]) (.cons p2 (.cons p17 (.cons p2749 (.cons p112921 .nil)))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p48131 : Nat.Prime 48131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (4813, 1)]) (.cons p2 (.cons p5 (.cons p4813 .nil))) (by decide +kernel)
private theorem p96263 : Nat.Prime 96263 :=
  certified_prime (a:=5) (f:=[(2, 1), (48131, 1)]) (.cons p2 (.cons p48131 .nil)) (by decide +kernel)
private theorem p10554275321 : Nat.Prime 10554275321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (2741, 1), (96263, 1)]) (.cons p2 (.cons p5 (.cons p2741 (.cons p96263 .nil)))) (by decide +kernel)
private theorem row25682 : Covered 25682 25683 :=
  one (certified_pair (j:=25682) (d:=567) p10554274187 p10554275321 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p43951 : Nat.Prime 43951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p83770607 : Nat.Prime 83770607 :=
  certified_prime (a:=5) (f:=[(2, 1), (953, 1), (43951, 1)]) (.cons p2 (.cons p953 (.cons p43951 .nil))) (by decide +kernel)
private theorem p10555096483 : Nat.Prime 10555096483 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (83770607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83770607 .nil)))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p1099489 : Nat.Prime 1099489 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p881 .nil)))) (by decide +kernel)
private theorem p4397957 : Nat.Prime 4397957 :=
  certified_prime (a:=2) (f:=[(2, 2), (1099489, 1)]) (.cons p2 (.cons p1099489 .nil)) (by decide +kernel)
private theorem p10555096801 : Nat.Prime 10555096801 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (3, 1), (5, 2), (4397957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4397957 .nil)))) (by decide +kernel)
private theorem row25683 : Covered 25683 25684 :=
  one (certified_pair (j:=25683) (d:=159) p10555096483 p10555096801 (by decide +kernel))
private theorem p4789 : Nat.Prime 4789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p105359 : Nat.Prime 105359 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (4789, 1)]) (.cons p2 (.cons p11 (.cons p4789 .nil))) (by decide +kernel)
private theorem p10555918211 : Nat.Prime 10555918211 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (43, 1), (233, 1), (105359, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p233 (.cons p105359 .nil))))) (by decide +kernel)
private theorem p2142029 : Nat.Prime 2142029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (113, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p677 .nil)))) (by decide +kernel)
private theorem p10555918913 : Nat.Prime 10555918913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (7, 1), (11, 1), (2142029, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2142029 .nil)))) (by decide +kernel)
private theorem row25684 : Covered 25684 25685 :=
  one (certified_pair (j:=25684) (d:=351) p10555918211 p10555918913 (by decide +kernel))
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3730297 : Nat.Prime 3730297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (3307, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p3307 .nil)))) (by decide +kernel)
private theorem p10556740511 : Nat.Prime 10556740511 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (283, 1), (3730297, 1)]) (.cons p2 (.cons p5 (.cons p283 (.cons p3730297 .nil)))) (by decide +kernel)
private theorem p10556740517 : Nat.Prime 10556740517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (41, 2), (179, 2)]) (.cons p2 (.cons p7 (.cons p41 (.cons p179 .nil)))) (by decide +kernel)
private theorem row25685 : Covered 25685 25686 :=
  one (certified_pair (j:=25685) (d:=3) p10556740511 p10556740517 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p10557562153 : Nat.Prime 10557562153 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (83, 1), (1663, 1), (3187, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1663 (.cons p3187 .nil))))) (by decide +kernel)
private theorem p364079 : Nat.Prime 364079 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p67 .nil))))) (by decide +kernel)
private theorem p10557562843 : Nat.Prime 10557562843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (179, 1), (364079, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p364079 .nil)))) (by decide +kernel)
private theorem row25686 : Covered 25686 25687 :=
  one (certified_pair (j:=25686) (d:=345) p10557562153 p10557562843 (by decide +kernel))
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p8693 : Nat.Prime 8693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1)]) (.cons p2 (.cons p41 (.cons p53 .nil))) (by decide +kernel)
private theorem p260791 : Nat.Prime 260791 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (8693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8693 .nil)))) (by decide +kernel)
private theorem p10558384427 : Nat.Prime 10558384427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (653, 1), (260791, 1)]) (.cons p2 (.cons p31 (.cons p653 (.cons p260791 .nil)))) (by decide +kernel)
private theorem p2295301 : Nat.Prime 2295301 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p10558384601 : Nat.Prime 10558384601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (23, 1), (2295301, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p2295301 .nil)))) (by decide +kernel)
private theorem row25687 : Covered 25687 25688 :=
  one (certified_pair (j:=25687) (d:=87) p10558384427 p10558384601 (by decide +kernel))
private theorem p10559206421 : Nat.Prime 10559206421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1), (43, 1), (179, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p43 (.cons p179 (.cons p239 .nil))))))) (by decide +kernel)
private theorem p5303 : Nat.Prime 5303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p241 .nil))) (by decide +kernel)
private theorem p28233173 : Nat.Prime 28233173 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 3), (5303, 1)]) (.cons p2 (.cons p11 (.cons p5303 .nil))) (by decide +kernel)
private theorem p10559206703 : Nat.Prime 10559206703 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (28233173, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p28233173 .nil)))) (by decide +kernel)
private theorem row25688 : Covered 25688 25689 :=
  one (certified_pair (j:=25688) (d:=141) p10559206421 p10559206703 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10560027253 : Nat.Prime 10560027253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (83, 1), (181, 1), (3083, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 (.cons p181 (.cons p3083 .nil)))))) (by decide +kernel)
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p10560030031 : Nat.Prime 10560030031 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (31, 1), (47, 1), (7321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p47 (.cons p7321 .nil))))))) (by decide +kernel)
private theorem row25689 : Covered 25689 25690 :=
  one (certified_pair (j:=25689) (d:=1389) p10560027253 p10560030031 (by decide +kernel))
private theorem p39791 : Nat.Prime 39791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p173 .nil)))) (by decide +kernel)
private theorem p16553057 : Nat.Prime 16553057 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (39791, 1)]) (.cons p2 (.cons p13 (.cons p39791 .nil))) (by decide +kernel)
private theorem p10560850367 : Nat.Prime 10560850367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (16553057, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p16553057 .nil)))) (by decide +kernel)
private theorem p954869 : Nat.Prime 954869 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (97, 1), (107, 1)]) (.cons p2 (.cons p23 (.cons p97 (.cons p107 .nil)))) (by decide +kernel)
private theorem p10560851141 : Nat.Prime 10560851141 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (79, 1), (954869, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p954869 .nil))))) (by decide +kernel)
private theorem row25690 : Covered 25690 25691 :=
  one (certified_pair (j:=25690) (d:=387) p10560850367 p10560851141 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p49279 : Nat.Prime 49279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p191 .nil)))) (by decide +kernel)
private theorem p10561672397 : Nat.Prime 10561672397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (4871, 1), (49279, 1)]) (.cons p2 (.cons p11 (.cons p4871 (.cons p49279 .nil)))) (by decide +kernel)
private theorem p245849 : Nat.Prime 245849 :=
  certified_prime (a:=3) (f:=[(2, 3), (79, 1), (389, 1)]) (.cons p2 (.cons p79 (.cons p389 .nil))) (by decide +kernel)
private theorem p29501881 : Nat.Prime 29501881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (245849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p245849 .nil)))) (by decide +kernel)
private theorem p10561673399 : Nat.Prime 10561673399 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (179, 1), (29501881, 1)]) (.cons p2 (.cons p179 (.cons p29501881 .nil))) (by decide +kernel)
private theorem row25691 : Covered 25691 25692 :=
  one (certified_pair (j:=25691) (d:=501) p10561672397 p10561673399 (by decide +kernel))
private theorem p73369 : Nat.Prime 73369 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (1019, 1)]) (.cons p2 (.cons p3 (.cons p1019 .nil))) (by decide +kernel)
private theorem p10562494717 : Nat.Prime 10562494717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (31, 1), (43, 1), (73369, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p43 (.cons p73369 .nil))))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p473867 : Nat.Prime 473867 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (7643, 1)]) (.cons p2 (.cons p31 (.cons p7643 .nil))) (by decide +kernel)
private theorem p10562495431 : Nat.Prime 10562495431 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (743, 1), (473867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p743 (.cons p473867 .nil))))) (by decide +kernel)
private theorem row25692 : Covered 25692 25693 :=
  one (certified_pair (j:=25692) (d:=357) p10562494717 p10562495431 (by decide +kernel))
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p1828829 : Nat.Prime 1828829 :=
  certified_prime (a:=2) (f:=[(2, 2), (239, 1), (1913, 1)]) (.cons p2 (.cons p239 (.cons p1913 .nil))) (by decide +kernel)
private theorem p14630633 : Nat.Prime 14630633 :=
  certified_prime (a:=3) (f:=[(2, 3), (1828829, 1)]) (.cons p2 (.cons p1828829 .nil)) (by decide +kernel)
private theorem p10563317027 : Nat.Prime 10563317027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 2), (14630633, 1)]) (.cons p2 (.cons p19 (.cons p14630633 .nil))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p34939 : Nat.Prime 34939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p330103673 : Nat.Prime 330103673 :=
  certified_prime (a:=3) (f:=[(2, 3), (1181, 1), (34939, 1)]) (.cons p2 (.cons p1181 (.cons p34939 .nil))) (by decide +kernel)
private theorem p10563317537 : Nat.Prime 10563317537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (330103673, 1)]) (.cons p2 (.cons p330103673 .nil)) (by decide +kernel)
private theorem row25693 : Covered 25693 25694 :=
  one (certified_pair (j:=25693) (d:=255) p10563317027 p10563317537 (by decide +kernel))
private theorem p76001 : Nat.Prime 76001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p528206951 : Nat.Prime 528206951 :=
  certified_prime (a:=31) (f:=[(2, 1), (5, 2), (139, 1), (76001, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p76001 .nil)))) (by decide +kernel)
private theorem p10564139021 : Nat.Prime 10564139021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (528206951, 1)]) (.cons p2 (.cons p5 (.cons p528206951 .nil))) (by decide +kernel)
private theorem p5798101 : Nat.Prime 5798101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p251 .nil)))))) (by decide +kernel)
private theorem p10564140023 : Nat.Prime 10564140023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (911, 1), (5798101, 1)]) (.cons p2 (.cons p911 (.cons p5798101 .nil))) (by decide +kernel)
private theorem row25694 : Covered 25694 25695 :=
  one (certified_pair (j:=25694) (d:=501) p10564139021 p10564140023 (by decide +kernel))
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3668389 : Nat.Prime 3668389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (107, 1), (2857, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p2857 .nil)))) (by decide +kernel)
private theorem p14673557 : Nat.Prime 14673557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3668389, 1)]) (.cons p2 (.cons p3668389 .nil)) (by decide +kernel)
private theorem p10564961041 : Nat.Prime 10564961041 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (14673557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14673557 .nil)))) (by decide +kernel)
private theorem p1760827091 : Nat.Prime 1760827091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (19, 1), (191, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p191 (.cons p401 .nil)))))) (by decide +kernel)
private theorem p10564962547 : Nat.Prime 10564962547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1760827091, 1)]) (.cons p2 (.cons p3 (.cons p1760827091 .nil))) (by decide +kernel)
private theorem row25695 : Covered 25695 25696 :=
  one (certified_pair (j:=25695) (d:=753) p10564961041 p10564962547 (by decide +kernel))
private theorem p6678751 : Nat.Prime 6678751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 4), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p137 .nil))))) (by decide +kernel)
private theorem p10565784083 : Nat.Prime 10565784083 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (113, 1), (6678751, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p6678751 .nil)))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p50797039 : Nat.Prime 50797039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (443, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p443 (.cons p659 .nil))))) (by decide +kernel)
private theorem p10565784113 : Nat.Prime 10565784113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (50797039, 1)]) (.cons p2 (.cons p13 (.cons p50797039 .nil))) (by decide +kernel)
private theorem row25696 : Covered 25696 25697 :=
  one (certified_pair (j:=25696) (d:=15) p10565784083 p10565784113 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p253153 : Nat.Prime 253153 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p10566606221 : Nat.Prime 10566606221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (2087, 1), (253153, 1)]) (.cons p2 (.cons p5 (.cons p2087 (.cons p253153 .nil)))) (by decide +kernel)
private theorem p4683779 : Nat.Prime 4683779 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (211, 1), (1009, 1)]) (.cons p2 (.cons p11 (.cons p211 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p9367559 : Nat.Prime 9367559 :=
  certified_prime (a:=11) (f:=[(2, 1), (4683779, 1)]) (.cons p2 (.cons p4683779 .nil)) (by decide +kernel)
private theorem p112410709 : Nat.Prime 112410709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (9367559, 1)]) (.cons p2 (.cons p3 (.cons p9367559 .nil))) (by decide +kernel)
private theorem p10566606647 : Nat.Prime 10566606647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (47, 1), (112410709, 1)]) (.cons p2 (.cons p47 (.cons p112410709 .nil))) (by decide +kernel)
private theorem row25697 : Covered 25697 25698 :=
  one (certified_pair (j:=25697) (d:=213) p10566606221 p10566606647 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p277273 : Nat.Prime 277273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (3851, 1)]) (.cons p2 (.cons p3 (.cons p3851 .nil))) (by decide +kernel)
private theorem p10567428577 : Nat.Prime 10567428577 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 1), (397, 1), (277273, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p277273 .nil)))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p275581 : Nat.Prime 275581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1531 .nil)))) (by decide +kernel)
private theorem p10567429027 : Nat.Prime 10567429027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (83, 1), (275581, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p83 (.cons p275581 .nil)))))) (by decide +kernel)
private theorem row25698 : Covered 25698 25699 :=
  one (certified_pair (j:=25698) (d:=225) p10567428577 p10567429027 (by decide +kernel))
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p7946053 : Nat.Prime 7946053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (409, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p1619 .nil)))) (by decide +kernel)
private theorem p10568250491 : Nat.Prime 10568250491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (7946053, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p7946053 .nil))))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p46219 : Nat.Prime 46219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7703, 1)]) (.cons p2 (.cons p3 (.cons p7703 .nil))) (by decide +kernel)
private theorem p42613919 : Nat.Prime 42613919 :=
  certified_prime (a:=19) (f:=[(2, 1), (461, 1), (46219, 1)]) (.cons p2 (.cons p461 (.cons p46219 .nil))) (by decide +kernel)
private theorem p10568251913 : Nat.Prime 10568251913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (31, 1), (42613919, 1)]) (.cons p2 (.cons p31 (.cons p42613919 .nil))) (by decide +kernel)
private theorem row25699 : Covered 25699 25700 :=
  one (certified_pair (j:=25699) (d:=711) p10568250491 p10568251913 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p1056907333 : Nat.Prime 1056907333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (13, 1), (631, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p631 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p10569073331 : Nat.Prime 10569073331 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (1056907333, 1)]) (.cons p2 (.cons p5 (.cons p1056907333 .nil))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p6703 : Nat.Prime 6703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p26813 : Nat.Prime 26813 :=
  certified_prime (a:=2) (f:=[(2, 2), (6703, 1)]) (.cons p2 (.cons p6703 .nil)) (by decide +kernel)
private theorem p321757 : Nat.Prime 321757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (26813, 1)]) (.cons p2 (.cons p3 (.cons p26813 .nil))) (by decide +kernel)
private theorem p10569073937 : Nat.Prime 10569073937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (2053, 1), (321757, 1)]) (.cons p2 (.cons p2053 (.cons p321757 .nil))) (by decide +kernel)
private theorem row25700 : Covered 25700 25701 :=
  one (certified_pair (j:=25700) (d:=303) p10569073331 p10569073937 (by decide +kernel))
private theorem p440412337 : Nat.Prime 440412337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (7, 1), (13, 1), (17, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p659 .nil)))))) (by decide +kernel)
private theorem p10569896089 : Nat.Prime 10569896089 :=
  certified_prime_with_fuel (fuel:=34) (a:=58) (f:=[(2, 3), (3, 1), (440412337, 1)]) (.cons p2 (.cons p3 (.cons p440412337 .nil))) (by decide +kernel)
private theorem p14389 : Nat.Prime 14389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p431671 : Nat.Prime 431671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (14389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14389 .nil)))) (by decide +kernel)
private theorem p10569896107 : Nat.Prime 10569896107 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (53, 1), (431671, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p53 (.cons p431671 .nil)))))) (by decide +kernel)
private theorem row25701 : Covered 25701 25702 :=
  one (certified_pair (j:=25701) (d:=9) p10569896089 p10569896107 (by decide +kernel))
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p10570718321 : Nat.Prime 10570718321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (17, 2), (107, 1), (4273, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p107 (.cons p4273 .nil))))) (by decide +kernel)
private theorem p5285359433 : Nat.Prime 5285359433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (47, 2), (73, 1), (241, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p73 (.cons p241 .nil))))) (by decide +kernel)
private theorem p10570718867 : Nat.Prime 10570718867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5285359433, 1)]) (.cons p2 (.cons p5285359433 .nil)) (by decide +kernel)
private theorem row25702 : Covered 25702 25703 :=
  one (certified_pair (j:=25702) (d:=273) p10570718321 p10570718867 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p155463839 : Nat.Prime 155463839 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (1259, 1), (2129, 1)]) (.cons p2 (.cons p29 (.cons p1259 (.cons p2129 .nil)))) (by decide +kernel)
private theorem p10571541053 : Nat.Prime 10571541053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (155463839, 1)]) (.cons p2 (.cons p17 (.cons p155463839 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p109357 : Nat.Prime 109357 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (13, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p701 .nil)))) (by decide +kernel)
private theorem p10571541191 : Nat.Prime 10571541191 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1381, 1), (109357, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1381 (.cons p109357 .nil))))) (by decide +kernel)
private theorem row25703 : Covered 25703 25704 :=
  one (certified_pair (j:=25703) (d:=69) p10571541053 p10571541191 (by decide +kernel))
private theorem p12763 : Nat.Prime 12763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p2297341 : Nat.Prime 2297341 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (12763, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12763 .nil)))) (by decide +kernel)
private theorem p10572363283 : Nat.Prime 10572363283 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (2297341, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p2297341 .nil))))) (by decide +kernel)
private theorem p12329 : Nat.Prime 12329 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p10572364081 : Nat.Prime 10572364081 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 3), (5, 1), (397, 1), (12329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p397 (.cons p12329 .nil))))) (by decide +kernel)
private theorem row25704 : Covered 25704 25705 :=
  one (certified_pair (j:=25704) (d:=399) p10572363283 p10572364081 (by decide +kernel))
private theorem p25537 : Nat.Prime 25537 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p207017 : Nat.Prime 207017 :=
  certified_prime (a:=3) (f:=[(2, 3), (113, 1), (229, 1)]) (.cons p2 (.cons p113 (.cons p229 .nil))) (by decide +kernel)
private theorem p10573186259 : Nat.Prime 10573186259 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (25537, 1), (207017, 1)]) (.cons p2 (.cons p25537 (.cons p207017 .nil))) (by decide +kernel)
private theorem p1926601 : Nat.Prime 1926601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (13, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p10573186289 : Nat.Prime 10573186289 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 3), (1926601, 1)]) (.cons p2 (.cons p7 (.cons p1926601 .nil))) (by decide +kernel)
private theorem row25705 : Covered 25705 25706 :=
  one (certified_pair (j:=25705) (d:=15) p10573186259 p10573186289 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11941 : Nat.Prime 11941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p71647 : Nat.Prime 71647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11941, 1)]) (.cons p2 (.cons p3 (.cons p11941 .nil))) (by decide +kernel)
private theorem p286589 : Nat.Prime 286589 :=
  certified_prime (a:=2) (f:=[(2, 2), (71647, 1)]) (.cons p2 (.cons p71647 .nil)) (by decide +kernel)
private theorem p573179 : Nat.Prime 573179 :=
  certified_prime (a:=2) (f:=[(2, 1), (286589, 1)]) (.cons p2 (.cons p286589 .nil)) (by decide +kernel)
private theorem p4585433 : Nat.Prime 4585433 :=
  certified_prime (a:=3) (f:=[(2, 3), (573179, 1)]) (.cons p2 (.cons p573179 .nil)) (by decide +kernel)
private theorem p10574008499 : Nat.Prime 10574008499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1153, 1), (4585433, 1)]) (.cons p2 (.cons p1153 (.cons p4585433 .nil))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p967607 : Nat.Prime 967607 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (149, 1), (191, 1)]) (.cons p2 (.cons p17 (.cons p149 (.cons p191 .nil)))) (by decide +kernel)
private theorem p10574009297 : Nat.Prime 10574009297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (683, 1), (967607, 1)]) (.cons p2 (.cons p683 (.cons p967607 .nil))) (by decide +kernel)
private theorem row25706 : Covered 25706 25707 :=
  one (certified_pair (j:=25706) (d:=399) p10574008499 p10574009297 (by decide +kernel))
private theorem p76629211 : Nat.Prime 76629211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (31, 1), (79, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p79 (.cons p149 .nil))))))) (by decide +kernel)
private theorem p10574831119 : Nat.Prime 10574831119 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (76629211, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p76629211 .nil)))) (by decide +kernel)
private theorem p37501 : Nat.Prime 37501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 5)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10574831989 : Nat.Prime 10574831989 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (373, 1), (37501, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 (.cons p37501 .nil))))) (by decide +kernel)
private theorem row25707 : Covered 25707 25708 :=
  one (certified_pair (j:=25707) (d:=435) p10574831119 p10574831989 (by decide +kernel))
private theorem p9244453 : Nat.Prime 9244453 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (167, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167 (.cons p659 .nil))))) (by decide +kernel)
private theorem p10575654233 : Nat.Prime 10575654233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (9244453, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p9244453 .nil)))) (by decide +kernel)
private theorem p6043231 : Nat.Prime 6043231 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (83, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p809 .nil))))) (by decide +kernel)
private theorem p10575654251 : Nat.Prime 10575654251 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 3), (7, 1), (6043231, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6043231 .nil)))) (by decide +kernel)
private theorem row25708 : Covered 25708 25709 :=
  one (certified_pair (j:=25708) (d:=9) p10575654233 p10575654251 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p684473 : Nat.Prime 684473 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (1277, 1)]) (.cons p2 (.cons p67 (.cons p1277 .nil))) (by decide +kernel)
private theorem p10576476797 : Nat.Prime 10576476797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3863, 1), (684473, 1)]) (.cons p2 (.cons p3863 (.cons p684473 .nil))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p9127 : Nat.Prime 9127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5288238563 : Nat.Prime 5288238563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (211, 1), (1373, 1), (9127, 1)]) (.cons p2 (.cons p211 (.cons p1373 (.cons p9127 .nil)))) (by decide +kernel)
private theorem p10576477127 : Nat.Prime 10576477127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5288238563, 1)]) (.cons p2 (.cons p5288238563 .nil)) (by decide +kernel)
private theorem row25709 : Covered 25709 25710 :=
  one (certified_pair (j:=25709) (d:=165) p10576476797 p10576477127 (by decide +kernel))
private theorem p10289 : Nat.Prime 10289 :=
  certified_prime (a:=3) (f:=[(2, 4), (643, 1)]) (.cons p2 (.cons p643 .nil)) (by decide +kernel)
private theorem p246937 : Nat.Prime 246937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (10289, 1)]) (.cons p2 (.cons p3 (.cons p10289 .nil))) (by decide +kernel)
private theorem p10577299459 : Nat.Prime 10577299459 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (59, 1), (246937, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p246937 .nil))))) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p10577299969 : Nat.Prime 10577299969 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 9), (3, 2), (641, 1), (3581, 1)]) (.cons p2 (.cons p3 (.cons p641 (.cons p3581 .nil)))) (by decide +kernel)
private theorem row25710 : Covered 25710 25711 :=
  one (certified_pair (j:=25710) (d:=255) p10577299459 p10577299969 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p10578122267 : Nat.Prime 10578122267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (827, 1), (1433, 1), (4463, 1)]) (.cons p2 (.cons p827 (.cons p1433 (.cons p4463 .nil)))) (by decide +kernel)
private theorem p9677 : Nat.Prime 9677 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p41 (.cons p59 .nil))) (by decide +kernel)
private theorem p21676481 : Nat.Prime 21676481 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (9677, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9677 .nil)))) (by decide +kernel)
private theorem p10578122729 : Nat.Prime 10578122729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (61, 1), (21676481, 1)]) (.cons p2 (.cons p61 (.cons p21676481 .nil))) (by decide +kernel)
private theorem row25711 : Covered 25711 25712 :=
  one (certified_pair (j:=25711) (d:=231) p10578122267 p10578122729 (by decide +kernel))
private theorem p120215281 : Nat.Prime 120215281 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1), (41, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41 (.cons p643 .nil)))))) (by decide +kernel)
private theorem p10578944729 : Nat.Prime 10578944729 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (11, 1), (120215281, 1)]) (.cons p2 (.cons p11 (.cons p120215281 .nil))) (by decide +kernel)
private theorem p6271 : Nat.Prime 6271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p564391 : Nat.Prime 564391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (6271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6271 .nil)))) (by decide +kernel)
private theorem p12416603 : Nat.Prime 12416603 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (564391, 1)]) (.cons p2 (.cons p11 (.cons p564391 .nil))) (by decide +kernel)
private theorem p74499619 : Nat.Prime 74499619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (12416603, 1)]) (.cons p2 (.cons p3 (.cons p12416603 .nil))) (by decide +kernel)
private theorem p10578945899 : Nat.Prime 10578945899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (71, 1), (74499619, 1)]) (.cons p2 (.cons p71 (.cons p74499619 .nil))) (by decide +kernel)
private theorem row25712 : Covered 25712 25713 :=
  one (certified_pair (j:=25712) (d:=585) p10578944729 p10578945899 (by decide +kernel))
private theorem p21863 : Nat.Prime 21863 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (643, 1)]) (.cons p2 (.cons p17 (.cons p643 .nil))) (by decide +kernel)
private theorem p10579768057 : Nat.Prime 10579768057 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (13, 1), (47, 1), (21863, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p47 (.cons p21863 .nil)))))) (by decide +kernel)
private theorem p66041 : Nat.Prime 66041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p176329471 : Nat.Prime 176329471 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (89, 1), (66041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p66041 .nil))))) (by decide +kernel)
private theorem p1763294711 : Nat.Prime 1763294711 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (176329471, 1)]) (.cons p2 (.cons p5 (.cons p176329471 .nil))) (by decide +kernel)
private theorem p10579768267 : Nat.Prime 10579768267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1763294711, 1)]) (.cons p2 (.cons p3 (.cons p1763294711 .nil))) (by decide +kernel)
private theorem row25713 : Covered 25713 25714 :=
  one (certified_pair (j:=25713) (d:=105) p10579768057 p10579768267 (by decide +kernel))
private theorem p286163 : Nat.Prime 286163 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (719, 1)]) (.cons p2 (.cons p199 (.cons p719 .nil))) (by decide +kernel)
private theorem p10580590763 : Nat.Prime 10580590763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (139, 1), (286163, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p139 (.cons p286163 .nil))))) (by decide +kernel)
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p68279 : Nat.Prime 68279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (4877, 1)]) (.cons p2 (.cons p7 (.cons p4877 .nil))) (by decide +kernel)
private theorem p136559 : Nat.Prime 136559 :=
  certified_prime (a:=11) (f:=[(2, 1), (68279, 1)]) (.cons p2 (.cons p68279 .nil)) (by decide +kernel)
private theorem p10580591321 : Nat.Prime 10580591321 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (149, 1), (136559, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p149 (.cons p136559 .nil))))) (by decide +kernel)
private theorem row25714 : Covered 25714 25715 :=
  one (certified_pair (j:=25714) (d:=279) p10580590763 p10580591321 (by decide +kernel))
private theorem p7951 : Nat.Prime 7951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p19571 : Nat.Prime 19571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p10581413429 : Nat.Prime 10581413429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (7951, 1), (19571, 1)]) (.cons p2 (.cons p17 (.cons p7951 (.cons p19571 .nil)))) (by decide +kernel)
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p5290707239 : Nat.Prime 5290707239 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (139, 1), (4217, 1), (4513, 1)]) (.cons p2 (.cons p139 (.cons p4217 (.cons p4513 .nil)))) (by decide +kernel)
private theorem p10581414479 : Nat.Prime 10581414479 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5290707239, 1)]) (.cons p2 (.cons p5290707239 .nil)) (by decide +kernel)
private theorem row25715 : Covered 25715 25716 :=
  one (certified_pair (j:=25715) (d:=525) p10581413429 p10581414479 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p10582236547 : Nat.Prime 10582236547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (283, 1), (577, 1), (1543, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 (.cons p577 (.cons p1543 .nil)))))) (by decide +kernel)
private theorem p10582237249 : Nat.Prime 10582237249 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 6), (3, 1), (11, 1), (17, 1), (47, 1), (6271, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p47 (.cons p6271 .nil)))))) (by decide +kernel)
private theorem row25716 : Covered 25716 25717 :=
  one (certified_pair (j:=25716) (d:=351) p10582236547 p10582237249 (by decide +kernel))
private theorem p162287 : Nat.Prime 162287 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (1531, 1)]) (.cons p2 (.cons p53 (.cons p1531 .nil))) (by decide +kernel)
private theorem p5291529923 : Nat.Prime 5291529923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (137, 1), (162287, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p137 (.cons p162287 .nil))))) (by decide +kernel)
private theorem p10583059847 : Nat.Prime 10583059847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5291529923, 1)]) (.cons p2 (.cons p5291529923 .nil)) (by decide +kernel)
private theorem p17977 : Nat.Prime 17977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 .nil)))) (by decide +kernel)
private theorem p10583059901 : Nat.Prime 10583059901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (29, 2), (17977, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p17977 .nil))))) (by decide +kernel)
private theorem row25717 : Covered 25717 25718 :=
  one (certified_pair (j:=25717) (d:=27) p10583059847 p10583059901 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p88867 : Nat.Prime 88867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (4937, 1)]) (.cons p2 (.cons p3 (.cons p4937 .nil))) (by decide +kernel)
private theorem p10583881967 : Nat.Prime 10583881967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (47, 1), (181, 1), (88867, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p181 (.cons p88867 .nil))))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11321 : Nat.Prime 11321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p283 .nil))) (by decide +kernel)
private theorem p22643 : Nat.Prime 22643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11321, 1)]) (.cons p2 (.cons p11321 .nil)) (by decide +kernel)
private theorem p4890889 : Nat.Prime 4890889 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (22643, 1)]) (.cons p2 (.cons p3 (.cons p22643 .nil))) (by decide +kernel)
private theorem p10583883797 : Nat.Prime 10583883797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (541, 1), (4890889, 1)]) (.cons p2 (.cons p541 (.cons p4890889 .nil))) (by decide +kernel)
private theorem row25718 : Covered 25718 25719 :=
  one (certified_pair (j:=25718) (d:=915) p10583881967 p10583883797 (by decide +kernel))
private theorem p15913 : Nat.Prime 15913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p731999 : Nat.Prime 731999 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (15913, 1)]) (.cons p2 (.cons p23 (.cons p15913 .nil))) (by decide +kernel)
private theorem p10584705541 : Nat.Prime 10584705541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (241, 1), (731999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 (.cons p731999 .nil))))) (by decide +kernel)
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p14303 : Nat.Prime 14303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7151, 1)]) (.cons p2 (.cons p7151 .nil)) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p41113 : Nat.Prime 41113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (571, 1)]) (.cons p2 (.cons p3 (.cons p571 .nil))) (by decide +kernel)
private theorem p10584706303 : Nat.Prime 10584706303 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (14303, 1), (41113, 1)]) (.cons p2 (.cons p3 (.cons p14303 (.cons p41113 .nil)))) (by decide +kernel)
private theorem row25719 : Covered 25719 25720 :=
  one (certified_pair (j:=25719) (d:=381) p10584705541 p10584706303 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p19469 : Nat.Prime 19469 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (157, 1)]) (.cons p2 (.cons p31 (.cons p157 .nil))) (by decide +kernel)
private theorem p1323191117 : Nat.Prime 1323191117 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (1307, 1), (19469, 1)]) (.cons p2 (.cons p13 (.cons p1307 (.cons p19469 .nil)))) (by decide +kernel)
private theorem p10585528937 : Nat.Prime 10585528937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1323191117, 1)]) (.cons p2 (.cons p1323191117 .nil)) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1074673 : Nat.Prime 1074673 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (17, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p439 .nil)))) (by decide +kernel)
private theorem p10585529051 : Nat.Prime 10585529051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (197, 1), (1074673, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p1074673 .nil)))) (by decide +kernel)
private theorem row25720 : Covered 25720 25721 :=
  one (certified_pair (j:=25720) (d:=57) p10585528937 p10585529051 (by decide +kernel))
private theorem p33714497 : Nat.Prime 33714497 :=
  certified_prime (a:=3) (f:=[(2, 6), (263, 1), (2003, 1)]) (.cons p2 (.cons p263 (.cons p2003 .nil))) (by decide +kernel)
private theorem p10586352059 : Nat.Prime 10586352059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (157, 1), (33714497, 1)]) (.cons p2 (.cons p157 (.cons p33714497 .nil))) (by decide +kernel)
private theorem p10501 : Nat.Prime 10501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1323294017 : Nat.Prime 1323294017 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (179, 1), (10501, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p10501 .nil)))) (by decide +kernel)
private theorem p10586352137 : Nat.Prime 10586352137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1323294017, 1)]) (.cons p2 (.cons p1323294017 .nil)) (by decide +kernel)
private theorem row25721 : Covered 25721 25722 :=
  one (certified_pair (j:=25721) (d:=39) p10586352059 p10586352137 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p409879 : Nat.Prime 409879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3253 .nil)))) (by decide +kernel)
private theorem p10587174571 : Nat.Prime 10587174571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (41, 1), (409879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p409879 .nil)))))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p10587175897 : Nat.Prime 10587175897 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (19, 1), (809, 1), (2609, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p809 (.cons p2609 .nil)))))) (by decide +kernel)
private theorem row25722 : Covered 25722 25723 :=
  one (certified_pair (j:=25722) (d:=663) p10587174571 p10587175897 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p10587998321 : Nat.Prime 10587998321 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 1), (47, 1), (1117, 1), (2521, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1117 (.cons p2521 .nil))))) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p379607 : Nat.Prime 379607 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (3217, 1)]) (.cons p2 (.cons p59 (.cons p3217 .nil))) (by decide +kernel)
private theorem p278631539 : Nat.Prime 278631539 :=
  certified_prime (a:=2) (f:=[(2, 1), (367, 1), (379607, 1)]) (.cons p2 (.cons p367 (.cons p379607 .nil))) (by decide +kernel)
private theorem p10587998483 : Nat.Prime 10587998483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (278631539, 1)]) (.cons p2 (.cons p19 (.cons p278631539 .nil))) (by decide +kernel)
private theorem row25723 : Covered 25723 25724 :=
  one (certified_pair (j:=25723) (d:=81) p10587998321 p10587998483 (by decide +kernel))
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p10009 : Nat.Prime 10009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p10588821371 : Nat.Prime 10588821371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (1579, 1), (10009, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1579 (.cons p10009 .nil))))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p595949 : Nat.Prime 595949 :=
  certified_prime (a:=2) (f:=[(2, 2), (383, 1), (389, 1)]) (.cons p2 (.cons p383 (.cons p389 .nil))) (by decide +kernel)
private theorem p10588821833 : Nat.Prime 10588821833 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (2221, 1), (595949, 1)]) (.cons p2 (.cons p2221 (.cons p595949 .nil))) (by decide +kernel)
private theorem row25724 : Covered 25724 25725 :=
  one (certified_pair (j:=25724) (d:=231) p10588821371 p10588821833 (by decide +kernel))
private theorem p7013 : Nat.Prime 7013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1753, 1)]) (.cons p2 (.cons p1753 .nil)) (by decide +kernel)
private theorem p10589644027 : Nat.Prime 10589644027 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 5), (13, 1), (239, 1), (7013, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p239 (.cons p7013 .nil))))) (by decide +kernel)
private theorem p7687 : Nat.Prime 7687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p307481 : Nat.Prime 307481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7687, 1)]) (.cons p2 (.cons p5 (.cons p7687 .nil))) (by decide +kernel)
private theorem p10589645641 : Nat.Prime 10589645641 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (41, 1), (307481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p307481 .nil)))))) (by decide +kernel)
private theorem row25725 : Covered 25725 25726 :=
  one (certified_pair (j:=25725) (d:=807) p10589644027 p10589645641 (by decide +kernel))
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p27091 : Nat.Prime 27091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p10590467903 : Nat.Prime 10590467903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (3989, 1), (27091, 1)]) (.cons p2 (.cons p7 (.cons p3989 (.cons p27091 .nil)))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p23224711 : Nat.Prime 23224711 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (97, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p97 (.cons p347 .nil)))))) (by decide +kernel)
private theorem p139348267 : Nat.Prime 139348267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (23224711, 1)]) (.cons p2 (.cons p3 (.cons p23224711 .nil))) (by decide +kernel)
private theorem p10590468293 : Nat.Prime 10590468293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (139348267, 1)]) (.cons p2 (.cons p19 (.cons p139348267 .nil))) (by decide +kernel)
private theorem row25726 : Covered 25726 25727 :=
  one (certified_pair (j:=25726) (d:=195) p10590467903 p10590468293 (by decide +kernel))
private theorem p22369 : Nat.Prime 22369 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p626333 : Nat.Prime 626333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (22369, 1)]) (.cons p2 (.cons p7 (.cons p22369 .nil))) (by decide +kernel)
private theorem p10591291031 : Nat.Prime 10591291031 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (89, 1), (626333, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p89 (.cons p626333 .nil))))) (by decide +kernel)
private theorem p2647822939 : Nat.Prime 2647822939 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (19, 1), (1193, 1), (19469, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1193 (.cons p19469 .nil))))) (by decide +kernel)
private theorem p10591291757 : Nat.Prime 10591291757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2647822939, 1)]) (.cons p2 (.cons p2647822939 .nil)) (by decide +kernel)
private theorem row25727 : Covered 25727 25728 :=
  one (certified_pair (j:=25727) (d:=363) p10591291031 p10591291757 (by decide +kernel))
private theorem p54419 : Nat.Prime 54419 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 2), (23, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p10592114161 : Nat.Prime 10592114161 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (811, 1), (54419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p811 (.cons p54419 .nil))))) (by decide +kernel)
private theorem p108191 : Nat.Prime 108191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (31, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p349 .nil)))) (by decide +kernel)
private theorem p10592115283 : Nat.Prime 10592115283 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (37, 1), (108191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p108191 .nil))))) (by decide +kernel)
private theorem row25728 : Covered 25728 25729 :=
  one (certified_pair (j:=25728) (d:=561) p10592114161 p10592115283 (by decide +kernel))
private theorem p21751 : Nat.Prime 21751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p391519 : Nat.Prime 391519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (21751, 1)]) (.cons p2 (.cons p3 (.cons p21751 .nil))) (by decide +kernel)
private theorem p1324117259 : Nat.Prime 1324117259 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (89, 1), (391519, 1)]) (.cons p2 (.cons p19 (.cons p89 (.cons p391519 .nil)))) (by decide +kernel)
private theorem p10592938073 : Nat.Prime 10592938073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1324117259, 1)]) (.cons p2 (.cons p1324117259 .nil)) (by decide +kernel)
private theorem p21618241 : Nat.Prime 21618241 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (3217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3217 .nil))))) (by decide +kernel)
private theorem p10592938091 : Nat.Prime 10592938091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (21618241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p21618241 .nil)))) (by decide +kernel)
private theorem row25729 : Covered 25729 25730 :=
  one (certified_pair (j:=25729) (d:=9) p10592938073 p10592938091 (by decide +kernel))
private theorem p28909 : Nat.Prime 28909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p18328307 : Nat.Prime 18328307 :=
  certified_prime (a:=2) (f:=[(2, 1), (317, 1), (28909, 1)]) (.cons p2 (.cons p317 (.cons p28909 .nil))) (by decide +kernel)
private theorem p10593761447 : Nat.Prime 10593761447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 2), (18328307, 1)]) (.cons p2 (.cons p17 (.cons p18328307 .nil))) (by decide +kernel)
private theorem p3026789 : Nat.Prime 3026789 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (97, 1), (269, 1)]) (.cons p2 (.cons p29 (.cons p97 (.cons p269 .nil)))) (by decide +kernel)
private theorem p10593761501 : Nat.Prime 10593761501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (3026789, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3026789 .nil)))) (by decide +kernel)
private theorem row25730 : Covered 25730 25731 :=
  one (certified_pair (j:=25730) (d:=27) p10593761447 p10593761501 (by decide +kernel))
private theorem p14557 : Nat.Prime 14557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p1213 .nil))) (by decide +kernel)
private theorem p1765764101 : Nat.Prime 1765764101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1213, 1), (14557, 1)]) (.cons p2 (.cons p5 (.cons p1213 (.cons p14557 .nil)))) (by decide +kernel)
private theorem p10594584607 : Nat.Prime 10594584607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1765764101, 1)]) (.cons p2 (.cons p3 (.cons p1765764101 .nil))) (by decide +kernel)
private theorem p990889 : Nat.Prime 990889 :=
  certified_prime (a:=34) (f:=[(2, 3), (3, 1), (19, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p53 .nil))))) (by decide +kernel)
private theorem p10594585189 : Nat.Prime 10594585189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 5), (11, 1), (990889, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p990889 .nil)))) (by decide +kernel)
private theorem row25731 : Covered 25731 25732 :=
  one (certified_pair (j:=25731) (d:=291) p10594584607 p10594585189 (by decide +kernel))
private theorem p4321129 : Nat.Prime 4321129 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (7, 1), (17, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p89 .nil))))) (by decide +kernel)
private theorem p10595408309 : Nat.Prime 10595408309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (613, 1), (4321129, 1)]) (.cons p2 (.cons p613 (.cons p4321129 .nil))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p99956683 : Nat.Prime 99956683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (43, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p43 (.cons p971 .nil)))))) (by decide +kernel)
private theorem p10595408399 : Nat.Prime 10595408399 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (53, 1), (99956683, 1)]) (.cons p2 (.cons p53 (.cons p99956683 .nil))) (by decide +kernel)
private theorem row25732 : Covered 25732 25733 :=
  one (certified_pair (j:=25732) (d:=45) p10595408309 p10595408399 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p139571 : Nat.Prime 139571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p821 .nil)))) (by decide +kernel)
private theorem p10596230321 : Nat.Prime 10596230321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (73, 1), (139571, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73 (.cons p139571 .nil))))) (by decide +kernel)
private theorem p27941 : Nat.Prime 27941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p37049767 : Nat.Prime 37049767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (27941, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p27941 .nil))))) (by decide +kernel)
private theorem p10596233363 : Nat.Prime 10596233363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (37049767, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p37049767 .nil)))) (by decide +kernel)
private theorem row25733 : Covered 25733 25734 :=
  one (certified_pair (j:=25733) (d:=1521) p10596230321 p10596233363 (by decide +kernel))
private theorem p49060441 : Nat.Prime 49060441 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (13, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p953 .nil)))))) (by decide +kernel)
private theorem p10597055257 : Nat.Prime 10597055257 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 3), (49060441, 1)]) (.cons p2 (.cons p3 (.cons p49060441 .nil))) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p76790257 : Nat.Prime 76790257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (373, 1), (4289, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p4289 .nil)))) (by decide +kernel)
private theorem p10597055467 : Nat.Prime 10597055467 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (76790257, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p76790257 .nil)))) (by decide +kernel)
private theorem row25734 : Covered 25734 25735 :=
  one (certified_pair (j:=25734) (d:=105) p10597055257 p10597055467 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p12294523 : Nat.Prime 12294523 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (797, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p797 (.cons p857 .nil)))) (by decide +kernel)
private theorem p10597878827 : Nat.Prime 10597878827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (431, 1), (12294523, 1)]) (.cons p2 (.cons p431 (.cons p12294523 .nil))) (by decide +kernel)
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p65419 : Nat.Prime 65419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10903, 1)]) (.cons p2 (.cons p3 (.cons p10903 .nil))) (by decide +kernel)
private theorem p10597879 : Nat.Prime 10597879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (65419, 1)]) (.cons p2 (.cons p3 (.cons p65419 .nil))) (by decide +kernel)
private theorem p10597879001 : Nat.Prime 10597879001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 3), (10597879, 1)]) (.cons p2 (.cons p5 (.cons p10597879 .nil))) (by decide +kernel)
private theorem row25735 : Covered 25735 25736 :=
  one (certified_pair (j:=25735) (d:=87) p10597878827 p10597879001 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10598702459 : Nat.Prime 10598702459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (107, 1), (463, 1), (2609, 1)]) (.cons p2 (.cons p41 (.cons p107 (.cons p463 (.cons p2609 .nil))))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p1324837817 : Nat.Prime 1324837817 :=
  certified_prime (a:=3) (f:=[(2, 3), (277, 1), (739, 1), (809, 1)]) (.cons p2 (.cons p277 (.cons p739 (.cons p809 .nil)))) (by decide +kernel)
private theorem p10598702537 : Nat.Prime 10598702537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1324837817, 1)]) (.cons p2 (.cons p1324837817 .nil)) (by decide +kernel)
private theorem row25736 : Covered 25736 25737 :=
  one (certified_pair (j:=25736) (d:=39) p10598702459 p10598702537 (by decide +kernel))
private theorem p329587 : Nat.Prime 329587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p337 .nil)))) (by decide +kernel)
private theorem p1318349 : Nat.Prime 1318349 :=
  certified_prime (a:=2) (f:=[(2, 2), (329587, 1)]) (.cons p2 (.cons p329587 .nil)) (by decide +kernel)
private theorem p1766587661 : Nat.Prime 1766587661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (1318349, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1318349 .nil)))) (by decide +kernel)
private theorem p10599525967 : Nat.Prime 10599525967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1766587661, 1)]) (.cons p2 (.cons p3 (.cons p1766587661 .nil))) (by decide +kernel)
private theorem p58886257 : Nat.Prime 58886257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (13, 1), (23, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p23 (.cons p373 .nil)))))) (by decide +kernel)
private theorem p10599526261 : Nat.Prime 10599526261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (58886257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p58886257 .nil)))) (by decide +kernel)
private theorem row25737 : Covered 25737 25738 :=
  one (certified_pair (j:=25737) (d:=147) p10599525967 p10599526261 (by decide +kernel))
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p3380213 : Nat.Prime 3380213 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (4519, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p4519 .nil)))) (by decide +kernel)
private theorem p6760427 : Nat.Prime 6760427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3380213, 1)]) (.cons p2 (.cons p3380213 .nil)) (by decide +kernel)
private theorem p10600349537 : Nat.Prime 10600349537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 2), (6760427, 1)]) (.cons p2 (.cons p7 (.cons p6760427 .nil))) (by decide +kernel)
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p10600349987 : Nat.Prime 10600349987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (163, 1), (257, 1), (5501, 1)]) (.cons p2 (.cons p23 (.cons p163 (.cons p257 (.cons p5501 .nil))))) (by decide +kernel)
private theorem row25738 : Covered 25738 25739 :=
  one (certified_pair (j:=25738) (d:=225) p10600349537 p10600349987 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p291209 : Nat.Prime 291209 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (409, 1)]) (.cons p2 (.cons p89 (.cons p409 .nil))) (by decide +kernel)
private theorem p10601172437 : Nat.Prime 10601172437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (479, 1), (291209, 1)]) (.cons p2 (.cons p19 (.cons p479 (.cons p291209 .nil)))) (by decide +kernel)
private theorem p41051 : Nat.Prime 41051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (821, 1)]) (.cons p2 (.cons p5 (.cons p821 .nil))) (by decide +kernel)
private theorem p5300587223 : Nat.Prime 5300587223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (401, 1), (41051, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p401 (.cons p41051 .nil))))) (by decide +kernel)
private theorem p10601174447 : Nat.Prime 10601174447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5300587223, 1)]) (.cons p2 (.cons p5300587223 .nil)) (by decide +kernel)
private theorem row25739 : Covered 25739 25740 :=
  one (certified_pair (j:=25739) (d:=1005) p10601172437 p10601174447 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p5504671 : Nat.Prime 5504671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1973 .nil))))) (by decide +kernel)
private theorem p10601996347 : Nat.Prime 10601996347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (107, 1), (5504671, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p5504671 .nil)))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p88349983 : Nat.Prime 88349983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (457, 1), (4603, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p457 (.cons p4603 .nil))))) (by decide +kernel)
private theorem p10601997961 : Nat.Prime 10601997961 :=
  certified_prime_with_fuel (fuel:=34) (a:=38) (f:=[(2, 3), (3, 1), (5, 1), (88349983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p88349983 .nil)))) (by decide +kernel)
private theorem row25740 : Covered 25740 25741 :=
  one (certified_pair (j:=25740) (d:=807) p10601996347 p10601997961 (by decide +kernel))
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p48079 : Nat.Prime 48079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (2671, 1)]) (.cons p2 (.cons p3 (.cons p2671 .nil))) (by decide +kernel)
private theorem p192317 : Nat.Prime 192317 :=
  certified_prime (a:=2) (f:=[(2, 2), (48079, 1)]) (.cons p2 (.cons p48079 .nil)) (by decide +kernel)
private theorem p757344347 : Nat.Prime 757344347 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (179, 1), (192317, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p192317 .nil)))) (by decide +kernel)
private theorem p10602820859 : Nat.Prime 10602820859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (757344347, 1)]) (.cons p2 (.cons p7 (.cons p757344347 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p32653 : Nat.Prime 32653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p10602820937 : Nat.Prime 10602820937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (37, 1), (1097, 1), (32653, 1)]) (.cons p2 (.cons p37 (.cons p1097 (.cons p32653 .nil)))) (by decide +kernel)
private theorem row25741 : Covered 25741 25742 :=
  one (certified_pair (j:=25741) (d:=39) p10602820859 p10602820937 (by decide +kernel))
private theorem p490183 : Nat.Prime 490183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1061 .nil))))) (by decide +kernel)
private theorem p1960733 : Nat.Prime 1960733 :=
  certified_prime (a:=2) (f:=[(2, 2), (490183, 1)]) (.cons p2 (.cons p490183 .nil)) (by decide +kernel)
private theorem p50979059 : Nat.Prime 50979059 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1960733, 1)]) (.cons p2 (.cons p13 (.cons p1960733 .nil))) (by decide +kernel)
private theorem p101958119 : Nat.Prime 101958119 :=
  certified_prime (a:=7) (f:=[(2, 1), (50979059, 1)]) (.cons p2 (.cons p50979059 .nil)) (by decide +kernel)
private theorem p10603644377 : Nat.Prime 10603644377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (101958119, 1)]) (.cons p2 (.cons p13 (.cons p101958119 .nil))) (by decide +kernel)
private theorem p222953 : Nat.Prime 222953 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 2)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p36564293 : Nat.Prime 36564293 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (222953, 1)]) (.cons p2 (.cons p41 (.cons p222953 .nil))) (by decide +kernel)
private theorem p10603644971 : Nat.Prime 10603644971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (36564293, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p36564293 .nil)))) (by decide +kernel)
private theorem row25742 : Covered 25742 25743 :=
  one (certified_pair (j:=25742) (d:=297) p10603644377 p10603644971 (by decide +kernel))
private theorem p918613 : Nat.Prime 918613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (17, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p79 .nil))))) (by decide +kernel)
private theorem p10604468473 : Nat.Prime 10604468473 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (37, 1), (918613, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p918613 .nil))))) (by decide +kernel)
private theorem p4590679 : Nat.Prime 4590679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (47, 1), (73, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p73 (.cons p223 .nil))))) (by decide +kernel)
private theorem p10604468491 : Nat.Prime 10604468491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (4590679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p4590679 .nil)))))) (by decide +kernel)
private theorem row25743 : Covered 25743 25744 :=
  one (certified_pair (j:=25743) (d:=9) p10604468473 p10604468491 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p69929 : Nat.Prime 69929 :=
  certified_prime (a:=3) (f:=[(2, 3), (8741, 1)]) (.cons p2 (.cons p8741 .nil)) (by decide +kernel)
private theorem p10605292283 : Nat.Prime 10605292283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (307, 1), (69929, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p307 (.cons p69929 .nil))))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p20394793 : Nat.Prime 20394793 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 2), (2341, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2341 .nil)))) (by decide +kernel)
private theorem p10605292361 : Nat.Prime 10605292361 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (20394793, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p20394793 .nil)))) (by decide +kernel)
private theorem row25744 : Covered 25744 25745 :=
  one (certified_pair (j:=25744) (d:=39) p10605292283 p10605292361 (by decide +kernel))
private theorem p6991 : Nat.Prime 6991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p21673 : Nat.Prime 21673 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10606116011 : Nat.Prime 10606116011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (6991, 1), (21673, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6991 (.cons p21673 .nil))))) (by decide +kernel)
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p1325764547 : Nat.Prime 1325764547 :=
  certified_prime (a:=2) (f:=[(2, 1), (181, 1), (401, 1), (9133, 1)]) (.cons p2 (.cons p181 (.cons p401 (.cons p9133 .nil)))) (by decide +kernel)
private theorem p10606116377 : Nat.Prime 10606116377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1325764547, 1)]) (.cons p2 (.cons p1325764547 .nil)) (by decide +kernel)
private theorem row25745 : Covered 25745 25746 :=
  one (certified_pair (j:=25745) (d:=183) p10606116011 p10606116377 (by decide +kernel))
private theorem p42017 : Nat.Prime 42017 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (101, 1)]) (.cons p2 (.cons p13 (.cons p101 .nil))) (by decide +kernel)
private theorem p10606939549 : Nat.Prime 10606939549 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (109, 1), (193, 1), (42017, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p193 (.cons p42017 .nil))))) (by decide +kernel)
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p10606940647 : Nat.Prime 10606940647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (383, 1), (8377, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p383 (.cons p8377 .nil)))))) (by decide +kernel)
private theorem row25746 : Covered 25746 25747 :=
  one (certified_pair (j:=25746) (d:=549) p10606939549 p10606940647 (by decide +kernel))
private theorem p119813 : Nat.Prime 119813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (389, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p389 .nil)))) (by decide +kernel)
private theorem p44570437 : Nat.Prime 44570437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (119813, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p119813 .nil)))) (by decide +kernel)
private theorem p10607764007 : Nat.Prime 10607764007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (44570437, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p44570437 .nil)))) (by decide +kernel)
private theorem p10607764061 : Nat.Prime 10607764061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (313, 1), (677, 1), (2503, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p677 (.cons p2503 .nil))))) (by decide +kernel)
private theorem row25747 : Covered 25747 25748 :=
  one (certified_pair (j:=25747) (d:=27) p10607764007 p10607764061 (by decide +kernel))
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p112857319 : Nat.Prime 112857319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (619, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p619 (.cons p1447 .nil))))) (by decide +kernel)
private theorem p10608587987 : Nat.Prime 10608587987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (112857319, 1)]) (.cons p2 (.cons p47 (.cons p112857319 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p93241 : Nat.Prime 93241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p10608588017 : Nat.Prime 10608588017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (547, 1), (93241, 1)]) (.cons p2 (.cons p13 (.cons p547 (.cons p93241 .nil)))) (by decide +kernel)
private theorem row25748 : Covered 25748 25749 :=
  one (certified_pair (j:=25748) (d:=15) p10608587987 p10608588017 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p19183 : Nat.Prime 19183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p139 .nil)))) (by decide +kernel)
private theorem p76733 : Nat.Prime 76733 :=
  certified_prime (a:=2) (f:=[(2, 2), (19183, 1)]) (.cons p2 (.cons p19183 .nil)) (by decide +kernel)
private theorem p10609411513 : Nat.Prime 10609411513 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (823, 1), (76733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p823 (.cons p76733 .nil))))) (by decide +kernel)
private theorem p1016227 : Nat.Prime 1016227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 6), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4064909 : Nat.Prime 4064909 :=
  certified_prime (a:=2) (f:=[(2, 2), (1016227, 1)]) (.cons p2 (.cons p1016227 .nil)) (by decide +kernel)
private theorem p10609412491 : Nat.Prime 10609412491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (29, 1), (4064909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p4064909 .nil))))) (by decide +kernel)
private theorem row25749 : Covered 25749 25750 :=
  one (certified_pair (j:=25749) (d:=489) p10609411513 p10609412491 (by decide +kernel))
private theorem p10610236001 : Nat.Prime 10610236001 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 3), (7, 1), (13, 1), (103, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p103 (.cons p283 .nil)))))) (by decide +kernel)
private theorem p2195827 : Nat.Prime 2195827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (509, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p719 .nil)))) (by decide +kernel)
private theorem p5305118033 : Nat.Prime 5305118033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (151, 1), (2195827, 1)]) (.cons p2 (.cons p151 (.cons p2195827 .nil))) (by decide +kernel)
private theorem p10610236067 : Nat.Prime 10610236067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5305118033, 1)]) (.cons p2 (.cons p5305118033 .nil)) (by decide +kernel)
private theorem row25750 : Covered 25750 25751 :=
  one (certified_pair (j:=25750) (d:=33) p10610236001 p10610236067 (by decide +kernel))
private theorem p102029423 : Nat.Prime 102029423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (89, 1), (107, 1), (487, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p107 (.cons p487 .nil))))) (by decide +kernel)
private theorem p10611059993 : Nat.Prime 10611059993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (102029423, 1)]) (.cons p2 (.cons p13 (.cons p102029423 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p10611060203 : Nat.Prime 10611060203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (59, 1), (101, 1), (181, 1), (4919, 1)]) (.cons p2 (.cons p59 (.cons p101 (.cons p181 (.cons p4919 .nil))))) (by decide +kernel)
private theorem row25751 : Covered 25751 25752 :=
  one (certified_pair (j:=25751) (d:=105) p10611059993 p10611060203 (by decide +kernel))
private theorem p3779161 : Nat.Prime 3779161 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p409 .nil)))))) (by decide +kernel)
private theorem p10611884089 : Nat.Prime 10611884089 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 3), (13, 1), (3779161, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3779161 .nil)))) (by decide +kernel)
private theorem p88432369 : Nat.Prime 88432369 :=
  certified_prime (a:=53) (f:=[(2, 4), (3, 1), (17, 1), (29, 1), (37, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p37 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p884323691 : Nat.Prime 884323691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (88432369, 1)]) (.cons p2 (.cons p5 (.cons p88432369 .nil))) (by decide +kernel)
private theorem p1768647383 : Nat.Prime 1768647383 :=
  certified_prime (a:=5) (f:=[(2, 1), (884323691, 1)]) (.cons p2 (.cons p884323691 .nil)) (by decide +kernel)
private theorem p10611884299 : Nat.Prime 10611884299 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1768647383, 1)]) (.cons p2 (.cons p3 (.cons p1768647383 .nil))) (by decide +kernel)
private theorem row25752 : Covered 25752 25753 :=
  one (certified_pair (j:=25752) (d:=105) p10611884089 p10611884299 (by decide +kernel))
private theorem p11636741 : Nat.Prime 11636741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (113, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p113 (.cons p271 .nil))))) (by decide +kernel)
private theorem p69820447 : Nat.Prime 69820447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11636741, 1)]) (.cons p2 (.cons p3 (.cons p11636741 .nil))) (by decide +kernel)
private theorem p279281789 : Nat.Prime 279281789 :=
  certified_prime (a:=2) (f:=[(2, 2), (69820447, 1)]) (.cons p2 (.cons p69820447 .nil)) (by decide +kernel)
private theorem p10612707983 : Nat.Prime 10612707983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (279281789, 1)]) (.cons p2 (.cons p19 (.cons p279281789 .nil))) (by decide +kernel)
private theorem p16927 : Nat.Prime 16927 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p67709 : Nat.Prime 67709 :=
  certified_prime (a:=2) (f:=[(2, 2), (16927, 1)]) (.cons p2 (.cons p16927 .nil)) (by decide +kernel)
private theorem p10612708661 : Nat.Prime 10612708661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (461, 1), (67709, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p461 (.cons p67709 .nil))))) (by decide +kernel)
private theorem row25753 : Covered 25753 25754 :=
  one (certified_pair (j:=25753) (d:=339) p10612707983 p10612708661 (by decide +kernel))
private theorem p10613532077 : Nat.Prime 10613532077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (101, 1), (239, 1), (383, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p101 (.cons p239 (.cons p383 .nil)))))) (by decide +kernel)
private theorem p25391227 : Nat.Prime 25391227 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (223, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 (.cons p2711 .nil))))) (by decide +kernel)
private theorem p10613532887 : Nat.Prime 10613532887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (25391227, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p25391227 .nil)))) (by decide +kernel)
private theorem row25754 : Covered 25754 25755 :=
  one (certified_pair (j:=25754) (d:=405) p10613532077 p10613532887 (by decide +kernel))
private theorem p34759 : Nat.Prime 34759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (1931, 1)]) (.cons p2 (.cons p3 (.cons p1931 .nil))) (by decide +kernel)
private theorem p10614355831 : Nat.Prime 10614355831 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (13, 1), (29, 1), (34759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p34759 .nil)))))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p1419791 : Nat.Prime 1419791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (6173, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p6173 .nil)))) (by decide +kernel)
private theorem p10614357517 : Nat.Prime 10614357517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (89, 1), (1419791, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p1419791 .nil))))) (by decide +kernel)
private theorem row25755 : Covered 25755 25756 :=
  one (certified_pair (j:=25755) (d:=843) p10614355831 p10614357517 (by decide +kernel))
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p10369 : Nat.Prime 10369 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p10615180799 : Nat.Prime 10615180799 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (293, 1), (1747, 1), (10369, 1)]) (.cons p2 (.cons p293 (.cons p1747 (.cons p10369 .nil)))) (by decide +kernel)
private theorem p99793 : Nat.Prime 99793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10615180997 : Nat.Prime 10615180997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (131, 1), (99793, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p131 (.cons p99793 .nil))))) (by decide +kernel)
private theorem row25756 : Covered 25756 25757 :=
  one (certified_pair (j:=25756) (d:=99) p10615180799 p10615180997 (by decide +kernel))
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p20431 : Nat.Prime 20431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p204311 : Nat.Prime 204311 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (20431, 1)]) (.cons p2 (.cons p5 (.cons p20431 .nil))) (by decide +kernel)
private theorem p2451733 : Nat.Prime 2451733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (204311, 1)]) (.cons p2 (.cons p3 (.cons p204311 .nil))) (by decide +kernel)
private theorem p10616003891 : Nat.Prime 10616003891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (433, 1), (2451733, 1)]) (.cons p2 (.cons p5 (.cons p433 (.cons p2451733 .nil)))) (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p1807903 : Nat.Prime 1807903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (47, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2137 .nil)))) (by decide +kernel)
private theorem p10616006417 : Nat.Prime 10616006417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (367, 1), (1807903, 1)]) (.cons p2 (.cons p367 (.cons p1807903 .nil))) (by decide +kernel)
private theorem row25757 : Covered 25757 25758 :=
  one (certified_pair (j:=25757) (d:=1263) p10616003891 p10616006417 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p183479 : Nat.Prime 183479 :=
  certified_prime (a:=7) (f:=[(2, 1), (199, 1), (461, 1)]) (.cons p2 (.cons p199 (.cons p461 .nil))) (by decide +kernel)
private theorem p10616828857 : Nat.Prime 10616828857 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (2411, 1), (183479, 1)]) (.cons p2 (.cons p3 (.cons p2411 (.cons p183479 .nil)))) (by decide +kernel)
private theorem p833477 : Nat.Prime 833477 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (17, 2), (103, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p103 .nil)))) (by decide +kernel)
private theorem p10616830027 : Nat.Prime 10616830027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1), (833477, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p833477 .nil))))) (by decide +kernel)
private theorem row25758 : Covered 25758 25759 :=
  one (certified_pair (j:=25758) (d:=585) p10616828857 p10616830027 (by decide +kernel))
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p530882663 : Nat.Prime 530882663 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (643, 1), (7789, 1)]) (.cons p2 (.cons p53 (.cons p643 (.cons p7789 .nil)))) (by decide +kernel)
private theorem p10617653261 : Nat.Prime 10617653261 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (530882663, 1)]) (.cons p2 (.cons p5 (.cons p530882663 .nil))) (by decide +kernel)
private theorem p239201 : Nat.Prime 239201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p38750563 : Nat.Prime 38750563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (239201, 1)]) (.cons p2 (.cons p3 (.cons p239201 .nil))) (by decide +kernel)
private theorem p10617654263 : Nat.Prime 10617654263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (137, 1), (38750563, 1)]) (.cons p2 (.cons p137 (.cons p38750563 .nil))) (by decide +kernel)
private theorem row25759 : Covered 25759 25760 :=
  one (certified_pair (j:=25759) (d:=501) p10617653261 p10617654263 (by decide +kernel))
private theorem p1878047 : Nat.Prime 1878047 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (41, 1), (619, 1)]) (.cons p2 (.cons p37 (.cons p41 (.cons p619 .nil)))) (by decide +kernel)
private theorem p10618477739 : Nat.Prime 10618477739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (257, 1), (1878047, 1)]) (.cons p2 (.cons p11 (.cons p257 (.cons p1878047 .nil)))) (by decide +kernel)
private theorem p1327309811 : Nat.Prime 1327309811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (43, 1), (79, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p43 (.cons p79 (.cons p953 .nil)))))) (by decide +kernel)
private theorem p10618478489 : Nat.Prime 10618478489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1327309811, 1)]) (.cons p2 (.cons p1327309811 .nil)) (by decide +kernel)
private theorem row25760 : Covered 25760 25761 :=
  one (certified_pair (j:=25760) (d:=375) p10618477739 p10618478489 (by decide +kernel))
private theorem p106877 : Nat.Prime 106877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p347 .nil)))) (by decide +kernel)
private theorem p3206311 : Nat.Prime 3206311 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (106877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p106877 .nil)))) (by decide +kernel)
private theorem p10619302033 : Nat.Prime 10619302033 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 2), (23, 1), (3206311, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3206311 .nil)))) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p5145011 : Nat.Prime 5145011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (2083, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p2083 .nil))))) (by decide +kernel)
private theorem p41160089 : Nat.Prime 41160089 :=
  certified_prime (a:=3) (f:=[(2, 3), (5145011, 1)]) (.cons p2 (.cons p5145011 .nil)) (by decide +kernel)
private theorem p10619302963 : Nat.Prime 10619302963 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (41160089, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p41160089 .nil)))) (by decide +kernel)
private theorem row25761 : Covered 25761 25762 :=
  one (certified_pair (j:=25761) (d:=465) p10619302033 p10619302963 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3682429 : Nat.Prime 3682429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p521 .nil))))) (by decide +kernel)
private theorem p10620125237 : Nat.Prime 10620125237 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (103, 1), (3682429, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p3682429 .nil)))) (by decide +kernel)
private theorem p138157 : Nat.Prime 138157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p397 .nil)))) (by decide +kernel)
private theorem p10620128591 : Nat.Prime 10620128591 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (7687, 1), (138157, 1)]) (.cons p2 (.cons p5 (.cons p7687 (.cons p138157 .nil)))) (by decide +kernel)
private theorem row25762 : Covered 25762 25763 :=
  one (certified_pair (j:=25762) (d:=1677) p10620125237 p10620128591 (by decide +kernel))
private theorem p1177489 : Nat.Prime 1177489 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (13, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p25904759 : Nat.Prime 25904759 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (1177489, 1)]) (.cons p2 (.cons p11 (.cons p1177489 .nil))) (by decide +kernel)
private theorem p10620951191 : Nat.Prime 10620951191 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (41, 1), (25904759, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p25904759 .nil)))) (by decide +kernel)
private theorem p86869 : Nat.Prime 86869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p127 .nil)))) (by decide +kernel)
private theorem p91559927 : Nat.Prime 91559927 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (31, 1), (86869, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p86869 .nil)))) (by decide +kernel)
private theorem p10620951533 : Nat.Prime 10620951533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (91559927, 1)]) (.cons p2 (.cons p29 (.cons p91559927 .nil))) (by decide +kernel)
private theorem row25763 : Covered 25763 25764 :=
  one (certified_pair (j:=25763) (d:=171) p10620951191 p10620951533 (by decide +kernel))
private theorem p13711 : Nat.Prime 13711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p10621774591 : Nat.Prime 10621774591 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (17, 1), (31, 1), (13711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p31 (.cons p13711 .nil))))))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p885148091 : Nat.Prime 885148091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (127, 1), (11813, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p127 (.cons p11813 .nil))))) (by decide +kernel)
private theorem p10621777093 : Nat.Prime 10621777093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (885148091, 1)]) (.cons p2 (.cons p3 (.cons p885148091 .nil))) (by decide +kernel)
private theorem row25764 : Covered 25764 25765 :=
  one (certified_pair (j:=25764) (d:=1251) p10621774591 p10621777093 (by decide +kernel))
private theorem p10622600249 : Nat.Prime 10622600249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (37, 1), (59, 1), (71, 1), (659, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p59 (.cons p71 (.cons p659 .nil)))))) (by decide +kernel)
private theorem p19483 : Nat.Prime 19483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p191 .nil)))) (by decide +kernel)
private theorem p12586019 : Nat.Prime 12586019 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (19483, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p19483 .nil)))) (by decide +kernel)
private theorem p25172039 : Nat.Prime 25172039 :=
  certified_prime (a:=7) (f:=[(2, 1), (12586019, 1)]) (.cons p2 (.cons p12586019 .nil)) (by decide +kernel)
private theorem p10622600459 : Nat.Prime 10622600459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (211, 1), (25172039, 1)]) (.cons p2 (.cons p211 (.cons p25172039 .nil))) (by decide +kernel)
private theorem row25765 : Covered 25765 25766 :=
  one (certified_pair (j:=25765) (d:=105) p10622600249 p10622600459 (by decide +kernel))
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p1114501 : Nat.Prime 1114501 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 3), (743, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p743 .nil)))) (by decide +kernel)
private theorem p10623423533 : Nat.Prime 10623423533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2383, 1), (1114501, 1)]) (.cons p2 (.cons p2383 (.cons p1114501 .nil))) (by decide +kernel)
private theorem p83777 : Nat.Prime 83777 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10623426263 : Nat.Prime 10623426263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (47, 1), (71, 1), (83777, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p71 (.cons p83777 .nil))))) (by decide +kernel)
private theorem row25766 : Covered 25766 25767 :=
  one (certified_pair (j:=25766) (d:=1365) p10623423533 p10623426263 (by decide +kernel))
private theorem p17203 : Nat.Prime 17203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p61 .nil)))) (by decide +kernel)
private theorem p516091 : Nat.Prime 516091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17203 .nil)))) (by decide +kernel)
private theorem p10624249327 : Nat.Prime 10624249327 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (73, 1), (516091, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p73 (.cons p516091 .nil))))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10624249621 : Nat.Prime 10624249621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (53, 1), (109, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 (.cons p109 (.cons p601 .nil))))))) (by decide +kernel)
private theorem row25767 : Covered 25767 25768 :=
  one (certified_pair (j:=25767) (d:=147) p10624249327 p10624249621 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p8329 : Nat.Prime 8329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p2656268023 : Nat.Prime 2656268023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (2311, 1), (8329, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2311 (.cons p8329 .nil))))) (by decide +kernel)
private theorem p10625072093 : Nat.Prime 10625072093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2656268023, 1)]) (.cons p2 (.cons p2656268023 .nil)) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11959 : Nat.Prime 11959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p1993 .nil))) (by decide +kernel)
private theorem p47837 : Nat.Prime 47837 :=
  certified_prime (a:=2) (f:=[(2, 2), (11959, 1)]) (.cons p2 (.cons p11959 .nil)) (by decide +kernel)
private theorem p10625076071 : Nat.Prime 10625076071 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (167, 1), (47837, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p167 (.cons p47837 .nil)))))) (by decide +kernel)
private theorem row25768 : Covered 25768 25769 :=
  one (certified_pair (j:=25768) (d:=1989) p10625072093 p10625076071 (by decide +kernel))
private theorem p11719 : Nat.Prime 11719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p10625898557 : Nat.Prime 10625898557 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (7, 1), (13, 1), (47, 1), (53, 1), (11719, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 (.cons p53 (.cons p11719 .nil)))))) (by decide +kernel)
private theorem p37537 : Nat.Prime 37537 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p70769 : Nat.Prime 70769 :=
  certified_prime (a:=3) (f:=[(2, 4), (4423, 1)]) (.cons p2 (.cons p4423 .nil)) (by decide +kernel)
private theorem p141539 : Nat.Prime 141539 :=
  certified_prime (a:=2) (f:=[(2, 1), (70769, 1)]) (.cons p2 (.cons p70769 .nil)) (by decide +kernel)
private theorem p10625898887 : Nat.Prime 10625898887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37537, 1), (141539, 1)]) (.cons p2 (.cons p37537 (.cons p141539 .nil))) (by decide +kernel)
private theorem row25769 : Covered 25769 25770 :=
  one (certified_pair (j:=25769) (d:=165) p10625898557 p10625898887 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p26227 : Nat.Prime 26227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p157363 : Nat.Prime 157363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (26227, 1)]) (.cons p2 (.cons p3 (.cons p26227 .nil))) (by decide +kernel)
private theorem p10626723391 : Nat.Prime 10626723391 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2251, 1), (157363, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2251 (.cons p157363 .nil))))) (by decide +kernel)
private theorem p10626723397 : Nat.Prime 10626723397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 6), (23, 2), (83, 2)]) (.cons p2 (.cons p3 (.cons p23 (.cons p83 .nil)))) (by decide +kernel)
private theorem row25770 : Covered 25770 25771 :=
  one (certified_pair (j:=25770) (d:=3) p10626723391 p10626723397 (by decide +kernel))
private theorem p183233581 : Nat.Prime 183233581 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (761, 1), (4013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p761 (.cons p4013 .nil))))) (by decide +kernel)
private theorem p10627547699 : Nat.Prime 10627547699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (183233581, 1)]) (.cons p2 (.cons p29 (.cons p183233581 .nil))) (by decide +kernel)
private theorem p8311 : Nat.Prime 8311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p99733 : Nat.Prime 99733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8311, 1)]) (.cons p2 (.cons p3 (.cons p8311 .nil))) (by decide +kernel)
private theorem p664221781 : Nat.Prime 664221781 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (5, 1), (37, 1), (99733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p99733 .nil))))) (by decide +kernel)
private theorem p10627548497 : Nat.Prime 10627548497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (664221781, 1)]) (.cons p2 (.cons p664221781 .nil)) (by decide +kernel)
private theorem row25771 : Covered 25771 25772 :=
  one (certified_pair (j:=25771) (d:=399) p10627547699 p10627548497 (by decide +kernel))
private theorem p1632121 : Nat.Prime 1632121 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p241553909 : Nat.Prime 241553909 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (1632121, 1)]) (.cons p2 (.cons p37 (.cons p1632121 .nil))) (by decide +kernel)
private theorem p10628371997 : Nat.Prime 10628371997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (241553909, 1)]) (.cons p2 (.cons p11 (.cons p241553909 .nil))) (by decide +kernel)
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p22613561 : Nat.Prime 22613561 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (113, 1), (5003, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p5003 .nil)))) (by decide +kernel)
private theorem p10628373671 : Nat.Prime 10628373671 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (22613561, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p22613561 .nil)))) (by decide +kernel)
private theorem row25772 : Covered 25772 25773 :=
  one (certified_pair (j:=25772) (d:=837) p10628371997 p10628373671 (by decide +kernel))
private theorem p354306581 : Nat.Prime 354306581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (163, 1), (251, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p251 (.cons p433 .nil))))) (by decide +kernel)
private theorem p10629197431 : Nat.Prime 10629197431 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (354306581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p354306581 .nil)))) (by decide +kernel)
private theorem p14657 : Nat.Prime 14657 :=
  certified_prime (a:=3) (f:=[(2, 6), (229, 1)]) (.cons p2 (.cons p229 .nil)) (by decide +kernel)
private theorem p10629197773 : Nat.Prime 10629197773 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (223, 1), (271, 1), (14657, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p271 (.cons p14657 .nil))))) (by decide +kernel)
private theorem row25773 : Covered 25773 25774 :=
  one (certified_pair (j:=25773) (d:=171) p10629197431 p10629197773 (by decide +kernel))
private theorem p7592873 : Nat.Prime 7592873 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (41, 1), (3307, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p3307 .nil)))) (by decide +kernel)
private theorem p10630022201 : Nat.Prime 10630022201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (7592873, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7592873 .nil)))) (by decide +kernel)
private theorem p18229 : Nat.Prime 18229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p18223 : Nat.Prime 18223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p3037 .nil))) (by decide +kernel)
private theorem p291569 : Nat.Prime 291569 :=
  certified_prime (a:=3) (f:=[(2, 4), (18223, 1)]) (.cons p2 (.cons p18223 .nil)) (by decide +kernel)
private theorem p10630022603 : Nat.Prime 10630022603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (18229, 1), (291569, 1)]) (.cons p2 (.cons p18229 (.cons p291569 .nil))) (by decide +kernel)
private theorem row25774 : Covered 25774 25775 :=
  one (certified_pair (j:=25774) (d:=201) p10630022201 p10630022603 (by decide +kernel))
private theorem p724567 : Nat.Prime 724567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (197, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p613 .nil)))) (by decide +kernel)
private theorem p5315423513 : Nat.Prime 5315423513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (131, 1), (724567, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p724567 .nil)))) (by decide +kernel)
private theorem p10630847027 : Nat.Prime 10630847027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5315423513, 1)]) (.cons p2 (.cons p5315423513 .nil)) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p132885593 : Nat.Prime 132885593 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (31, 1), (41, 1), (1867, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p41 (.cons p1867 .nil))))) (by decide +kernel)
private theorem p10630847441 : Nat.Prime 10630847441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (132885593, 1)]) (.cons p2 (.cons p5 (.cons p132885593 .nil))) (by decide +kernel)
private theorem row25775 : Covered 25775 25776 :=
  one (certified_pair (j:=25775) (d:=207) p10630847027 p10630847441 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p15443 : Nat.Prime 15443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1103, 1)]) (.cons p2 (.cons p7 (.cons p1103 .nil))) (by decide +kernel)
private theorem p10631671579 : Nat.Prime 10631671579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (19, 1), (61, 1), (15443, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p61 (.cons p15443 .nil)))))) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p33247 : Nat.Prime 33247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1847, 1)]) (.cons p2 (.cons p3 (.cons p1847 .nil))) (by decide +kernel)
private theorem p132989 : Nat.Prime 132989 :=
  certified_prime (a:=2) (f:=[(2, 2), (33247, 1)]) (.cons p2 (.cons p33247 .nil)) (by decide +kernel)
private theorem p10631672617 : Nat.Prime 10631672617 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (3331, 1), (132989, 1)]) (.cons p2 (.cons p3 (.cons p3331 (.cons p132989 .nil)))) (by decide +kernel)
private theorem row25776 : Covered 25776 25777 :=
  one (certified_pair (j:=25776) (d:=519) p10631671579 p10631672617 (by decide +kernel))
private theorem p25301 : Nat.Prime 25301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2580703 : Nat.Prime 2580703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (25301, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p25301 .nil)))) (by decide +kernel)
private theorem p10632496361 : Nat.Prime 10632496361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (103, 1), (2580703, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p2580703 .nil)))) (by decide +kernel)
private theorem p6869 : Nat.Prime 6869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p5316248813 : Nat.Prime 5316248813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (131, 1), (211, 1), (6869, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p211 (.cons p6869 .nil))))) (by decide +kernel)
private theorem p10632497627 : Nat.Prime 10632497627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5316248813, 1)]) (.cons p2 (.cons p5316248813 .nil)) (by decide +kernel)
private theorem row25777 : Covered 25777 25778 :=
  one (certified_pair (j:=25777) (d:=633) p10632496361 p10632497627 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p8291 : Nat.Prime 8291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p49747 : Nat.Prime 49747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8291, 1)]) (.cons p2 (.cons p3 (.cons p8291 .nil))) (by decide +kernel)
private theorem p53437 : Nat.Prime 53437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10633321757 : Nat.Prime 10633321757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (49747, 1), (53437, 1)]) (.cons p2 (.cons p49747 (.cons p53437 .nil))) (by decide +kernel)
private theorem p46337 : Nat.Prime 46337 :=
  certified_prime (a:=3) (f:=[(2, 8), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p10633322087 : Nat.Prime 10633322087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (179, 1), (641, 1), (46337, 1)]) (.cons p2 (.cons p179 (.cons p641 (.cons p46337 .nil)))) (by decide +kernel)
private theorem row25778 : Covered 25778 25779 :=
  one (certified_pair (j:=25778) (d:=165) p10633321757 p10633322087 (by decide +kernel))
private theorem p10634146231 : Nat.Prime 10634146231 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (331, 1), (613, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 (.cons p613 (.cons p1747 .nil)))))) (by decide +kernel)
private theorem p9883 : Nat.Prime 9883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p10634147533 : Nat.Prime 10634147533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 8), (41, 1), (9883, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p9883 .nil)))) (by decide +kernel)
private theorem row25779 : Covered 25779 25780 :=
  one (certified_pair (j:=25779) (d:=651) p10634146231 p10634147533 (by decide +kernel))
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p10634971409 : Nat.Prime 10634971409 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (29, 1), (3719, 1), (6163, 1)]) (.cons p2 (.cons p29 (.cons p3719 (.cons p6163 .nil)))) (by decide +kernel)
private theorem p13367 : Nat.Prime 13367 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p41 (.cons p163 .nil))) (by decide +kernel)
private theorem p66301 : Nat.Prime 66301 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p397807 : Nat.Prime 397807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (66301, 1)]) (.cons p2 (.cons p3 (.cons p66301 .nil))) (by decide +kernel)
private theorem p10634972339 : Nat.Prime 10634972339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13367, 1), (397807, 1)]) (.cons p2 (.cons p13367 (.cons p397807 .nil))) (by decide +kernel)
private theorem row25780 : Covered 25780 25781 :=
  one (certified_pair (j:=25780) (d:=465) p10634971409 p10634972339 (by decide +kernel))
private theorem p147457 : Nat.Prime 147457 :=
  certified_prime (a:=10) (f:=[(2, 14), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p589829 : Nat.Prime 589829 :=
  certified_prime (a:=2) (f:=[(2, 2), (147457, 1)]) (.cons p2 (.cons p147457 .nil)) (by decide +kernel)
private theorem p10635796529 : Nat.Prime 10635796529 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 2), (23, 1), (589829, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p589829 .nil)))) (by decide +kernel)
private theorem p9091 : Nat.Prime 9091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p584963 : Nat.Prime 584963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (47, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p127 .nil)))) (by decide +kernel)
private theorem p10635797267 : Nat.Prime 10635797267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (9091, 1), (584963, 1)]) (.cons p2 (.cons p9091 (.cons p584963 .nil))) (by decide +kernel)
private theorem row25781 : Covered 25781 25782 :=
  one (certified_pair (j:=25781) (d:=369) p10635796529 p10635797267 (by decide +kernel))
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p10636621741 : Nat.Prime 10636621741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (29, 1), (643, 1), (3169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p643 (.cons p3169 .nil)))))) (by decide +kernel)
private theorem p17827 : Nat.Prime 17827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p10636622167 : Nat.Prime 10636622167 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (277, 1), (359, 1), (17827, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p359 (.cons p17827 .nil))))) (by decide +kernel)
private theorem row25782 : Covered 25782 25783 :=
  one (certified_pair (j:=25782) (d:=213) p10636621741 p10636622167 (by decide +kernel))
private theorem p145543 : Nat.Prime 145543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (127, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p191 .nil)))) (by decide +kernel)
private theorem p332420213 : Nat.Prime 332420213 :=
  certified_prime (a:=2) (f:=[(2, 2), (571, 1), (145543, 1)]) (.cons p2 (.cons p571 (.cons p145543 .nil))) (by decide +kernel)
private theorem p10637446817 : Nat.Prime 10637446817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (332420213, 1)]) (.cons p2 (.cons p332420213 .nil)) (by decide +kernel)
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p582299 : Nat.Prime 582299 :=
  certified_prime (a:=2) (f:=[(2, 1), (359, 1), (811, 1)]) (.cons p2 (.cons p359 (.cons p811 .nil))) (by decide +kernel)
private theorem p1164599 : Nat.Prime 1164599 :=
  certified_prime (a:=7) (f:=[(2, 1), (582299, 1)]) (.cons p2 (.cons p582299 .nil)) (by decide +kernel)
private theorem p10637447267 : Nat.Prime 10637447267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4567, 1), (1164599, 1)]) (.cons p2 (.cons p4567 (.cons p1164599 .nil))) (by decide +kernel)
private theorem row25783 : Covered 25783 25784 :=
  one (certified_pair (j:=25783) (d:=225) p10637446817 p10637447267 (by decide +kernel))
private theorem p318473 : Nat.Prime 318473 :=
  certified_prime (a:=10) (f:=[(2, 3), (7, 1), (11, 2), (47, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10638272093 : Nat.Prime 10638272093 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (7, 1), (1193, 1), (318473, 1)]) (.cons p2 (.cons p7 (.cons p1193 (.cons p318473 .nil)))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p8887 : Nat.Prime 8887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p1481 .nil))) (by decide +kernel)
private theorem p1063827223 : Nat.Prime 1063827223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (281, 1), (8887, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p281 (.cons p8887 .nil))))) (by decide +kernel)
private theorem p10638272231 : Nat.Prime 10638272231 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1063827223, 1)]) (.cons p2 (.cons p5 (.cons p1063827223 .nil))) (by decide +kernel)
private theorem row25784 : Covered 25784 25785 :=
  one (certified_pair (j:=25784) (d:=69) p10638272093 p10638272231 (by decide +kernel))
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p1086509 : Nat.Prime 1086509 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (1823, 1)]) (.cons p2 (.cons p149 (.cons p1823 .nil))) (by decide +kernel)
private theorem p26076217 : Nat.Prime 26076217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1086509, 1)]) (.cons p2 (.cons p3 (.cons p1086509 .nil))) (by decide +kernel)
private theorem p10639096537 : Nat.Prime 10639096537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (26076217, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p26076217 .nil)))) (by decide +kernel)
private theorem p13134689 : Nat.Prime 13134689 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (191, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p307 .nil)))) (by decide +kernel)
private theorem p10639098091 : Nat.Prime 10639098091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (13134689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13134689 .nil)))) (by decide +kernel)
private theorem row25785 : Covered 25785 25786 :=
  one (certified_pair (j:=25785) (d:=777) p10639096537 p10639098091 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p8929 : Nat.Prime 8929 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p196439 : Nat.Prime 196439 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (8929, 1)]) (.cons p2 (.cons p11 (.cons p8929 .nil))) (by decide +kernel)
private theorem p10639921997 : Nat.Prime 10639921997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (1231, 1), (196439, 1)]) (.cons p2 (.cons p11 (.cons p1231 (.cons p196439 .nil)))) (by decide +kernel)
private theorem p36551 : Nat.Prime 36551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p145549 : Nat.Prime 145549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p311 .nil)))) (by decide +kernel)
private theorem p10639922999 : Nat.Prime 10639922999 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (36551, 1), (145549, 1)]) (.cons p2 (.cons p36551 (.cons p145549 .nil))) (by decide +kernel)
private theorem row25786 : Covered 25786 25787 :=
  one (certified_pair (j:=25786) (d:=501) p10639921997 p10639922999 (by decide +kernel))
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p29557631 : Nat.Prime 29557631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (509, 1), (5807, 1)]) (.cons p2 (.cons p5 (.cons p509 (.cons p5807 .nil)))) (by decide +kernel)
private theorem p1064074717 : Nat.Prime 1064074717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (29557631, 1)]) (.cons p2 (.cons p3 (.cons p29557631 .nil))) (by decide +kernel)
private theorem p10640747171 : Nat.Prime 10640747171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1064074717, 1)]) (.cons p2 (.cons p5 (.cons p1064074717 .nil))) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p320659 : Nat.Prime 320659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (4111, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4111 .nil)))) (by decide +kernel)
private theorem p10640748257 : Nat.Prime 10640748257 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (17, 1), (61, 1), (320659, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p320659 .nil)))) (by decide +kernel)
private theorem row25787 : Covered 25787 25788 :=
  one (certified_pair (j:=25787) (d:=543) p10640747171 p10640748257 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p1046369 : Nat.Prime 1046369 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (1721, 1)]) (.cons p2 (.cons p19 (.cons p1721 .nil))) (by decide +kernel)
private theorem p10641572731 : Nat.Prime 10641572731 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (113, 1), (1046369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p1046369 .nil))))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p249943 : Nat.Prime 249943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p541 .nil))))) (by decide +kernel)
private theorem p443398883 : Nat.Prime 443398883 :=
  certified_prime (a:=2) (f:=[(2, 1), (887, 1), (249943, 1)]) (.cons p2 (.cons p887 (.cons p249943 .nil))) (by decide +kernel)
private theorem p10641573193 : Nat.Prime 10641573193 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (443398883, 1)]) (.cons p2 (.cons p3 (.cons p443398883 .nil))) (by decide +kernel)
private theorem row25788 : Covered 25788 25789 :=
  one (certified_pair (j:=25788) (d:=231) p10641572731 p10641573193 (by decide +kernel))
private theorem p1742941 : Nat.Prime 1742941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p421 .nil))))) (by decide +kernel)
private theorem p10642397747 : Nat.Prime 10642397747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (71, 1), (1742941, 1)]) (.cons p2 (.cons p43 (.cons p71 (.cons p1742941 .nil)))) (by decide +kernel)
private theorem p14341 : Nat.Prime 14341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 .nil)))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p46381 : Nat.Prime 46381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p773 .nil)))) (by decide +kernel)
private theorem p10642398737 : Nat.Prime 10642398737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (14341, 1), (46381, 1)]) (.cons p2 (.cons p14341 (.cons p46381 .nil))) (by decide +kernel)
private theorem row25789 : Covered 25789 25790 :=
  one (certified_pair (j:=25789) (d:=495) p10642397747 p10642398737 (by decide +kernel))
private theorem p357347 : Nat.Prime 357347 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (439, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p439 .nil)))) (by decide +kernel)
private theorem p52172663 : Nat.Prime 52172663 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (357347, 1)]) (.cons p2 (.cons p73 (.cons p357347 .nil))) (by decide +kernel)
private theorem p313035979 : Nat.Prime 313035979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (52172663, 1)]) (.cons p2 (.cons p3 (.cons p52172663 .nil))) (by decide +kernel)
private theorem p10643223287 : Nat.Prime 10643223287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (313035979, 1)]) (.cons p2 (.cons p17 (.cons p313035979 .nil))) (by decide +kernel)
private theorem p156059 : Nat.Prime 156059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p157 .nil)))) (by decide +kernel)
private theorem p532161191 : Nat.Prime 532161191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (156059, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p156059 .nil))))) (by decide +kernel)
private theorem p10643223821 : Nat.Prime 10643223821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (532161191, 1)]) (.cons p2 (.cons p5 (.cons p532161191 .nil))) (by decide +kernel)
private theorem row25790 : Covered 25790 25791 :=
  one (certified_pair (j:=25790) (d:=267) p10643223287 p10643223821 (by decide +kernel))
private theorem p10644048637 : Nat.Prime 10644048637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (59, 2), (1153, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p59 (.cons p1153 .nil)))))) (by decide +kernel)
private theorem p214849 : Nat.Prime 214849 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p10644049159 : Nat.Prime 10644049159 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (359, 1), (214849, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p359 (.cons p214849 .nil))))) (by decide +kernel)
private theorem row25791 : Covered 25791 25792 :=
  one (certified_pair (j:=25791) (d:=261) p10644048637 p10644049159 (by decide +kernel))
private theorem p49787 : Nat.Prime 49787 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p73 .nil)))) (by decide +kernel)
private theorem p697019 : Nat.Prime 697019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (49787, 1)]) (.cons p2 (.cons p7 (.cons p49787 .nil))) (by decide +kernel)
private theorem p10644874169 : Nat.Prime 10644874169 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (83, 1), (697019, 1)]) (.cons p2 (.cons p23 (.cons p83 (.cons p697019 .nil)))) (by decide +kernel)
private theorem p97609 : Nat.Prime 97609 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p390437 : Nat.Prime 390437 :=
  certified_prime (a:=2) (f:=[(2, 2), (97609, 1)]) (.cons p2 (.cons p97609 .nil)) (by decide +kernel)
private theorem p1330609297 : Nat.Prime 1330609297 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (71, 1), (390437, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p390437 .nil)))) (by decide +kernel)
private theorem p5322437189 : Nat.Prime 5322437189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1330609297, 1)]) (.cons p2 (.cons p1330609297 .nil)) (by decide +kernel)
private theorem p10644874379 : Nat.Prime 10644874379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5322437189, 1)]) (.cons p2 (.cons p5322437189 .nil)) (by decide +kernel)
private theorem row25792 : Covered 25792 25793 :=
  one (certified_pair (j:=25792) (d:=105) p10644874169 p10644874379 (by decide +kernel))
private theorem p870031 : Nat.Prime 870031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1381 .nil))))) (by decide +kernel)
private theorem p40021427 : Nat.Prime 40021427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (870031, 1)]) (.cons p2 (.cons p23 (.cons p870031 .nil))) (by decide +kernel)
private theorem p10645699583 : Nat.Prime 10645699583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (40021427, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p40021427 .nil)))) (by decide +kernel)
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p10043113 : Nat.Prime 10043113 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (79, 1), (5297, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p5297 .nil)))) (by decide +kernel)
private theorem p10645699781 : Nat.Prime 10645699781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (10043113, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p10043113 .nil)))) (by decide +kernel)
private theorem row25793 : Covered 25793 25794 :=
  one (certified_pair (j:=25793) (d:=99) p10645699583 p10645699781 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p10646524183 : Nat.Prime 10646524183 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (67, 1), (107, 1), (1861, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p67 (.cons p107 (.cons p1861 .nil))))))) (by decide +kernel)
private theorem p11383 : Nat.Prime 11383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p45533 : Nat.Prime 45533 :=
  certified_prime (a:=2) (f:=[(2, 2), (11383, 1)]) (.cons p2 (.cons p11383 .nil)) (by decide +kernel)
private theorem p10646526061 : Nat.Prime 10646526061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (433, 1), (45533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p433 (.cons p45533 .nil))))) (by decide +kernel)
private theorem row25794 : Covered 25794 25795 :=
  one (certified_pair (j:=25794) (d:=939) p10646524183 p10646526061 (by decide +kernel))
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p214129 : Nat.Prime 214129 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (1487, 1)]) (.cons p2 (.cons p3 (.cons p1487 .nil))) (by decide +kernel)
private theorem p171731459 : Nat.Prime 171731459 :=
  certified_prime (a:=2) (f:=[(2, 1), (401, 1), (214129, 1)]) (.cons p2 (.cons p401 (.cons p214129 .nil))) (by decide +kernel)
private theorem p10647350459 : Nat.Prime 10647350459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (171731459, 1)]) (.cons p2 (.cons p31 (.cons p171731459 .nil))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p12569 : Nat.Prime 12569 :=
  certified_prime (a:=3) (f:=[(2, 3), (1571, 1)]) (.cons p2 (.cons p1571 .nil)) (by decide +kernel)
private theorem p10647350729 : Nat.Prime 10647350729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (2161, 1), (12569, 1)]) (.cons p2 (.cons p7 (.cons p2161 (.cons p12569 .nil)))) (by decide +kernel)
private theorem row25795 : Covered 25795 25796 :=
  one (certified_pair (j:=25795) (d:=135) p10647350459 p10647350729 (by decide +kernel))
private theorem p179383 : Nat.Prime 179383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (4271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4271 .nil)))) (by decide +kernel)
private theorem p12556811 : Nat.Prime 12556811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (179383, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p179383 .nil)))) (by decide +kernel)
private theorem p10648175729 : Nat.Prime 10648175729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (53, 1), (12556811, 1)]) (.cons p2 (.cons p53 (.cons p12556811 .nil))) (by decide +kernel)
private theorem p20543 : Nat.Prime 20543 :=
  certified_prime (a:=5) (f:=[(2, 1), (10271, 1)]) (.cons p2 (.cons p10271 .nil)) (by decide +kernel)
private theorem p665511029 : Nat.Prime 665511029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (89, 1), (20543, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p89 (.cons p20543 .nil))))) (by decide +kernel)
private theorem p5324088233 : Nat.Prime 5324088233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (665511029, 1)]) (.cons p2 (.cons p665511029 .nil)) (by decide +kernel)
private theorem p10648176467 : Nat.Prime 10648176467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5324088233, 1)]) (.cons p2 (.cons p5324088233 .nil)) (by decide +kernel)
private theorem row25796 : Covered 25796 25797 :=
  one (certified_pair (j:=25796) (d:=369) p10648175729 p10648176467 (by decide +kernel))
private theorem p10649001511 : Nat.Prime 10649001511 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (223, 1), (229, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p223 (.cons p229 (.cons p331 .nil))))))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p33613 : Nat.Prime 33613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p2801 .nil))) (by decide +kernel)
private theorem p10649001757 : Nat.Prime 10649001757 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (1553, 1), (33613, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1553 (.cons p33613 .nil))))) (by decide +kernel)
private theorem row25797 : Covered 25797 25798 :=
  one (certified_pair (j:=25797) (d:=123) p10649001511 p10649001757 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p39227 : Nat.Prime 39227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1783, 1)]) (.cons p2 (.cons p11 (.cons p1783 .nil))) (by decide +kernel)
private theorem p1019903 : Nat.Prime 1019903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (39227, 1)]) (.cons p2 (.cons p13 (.cons p39227 .nil))) (by decide +kernel)
private theorem p10649827127 : Nat.Prime 10649827127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (227, 1), (1019903, 1)]) (.cons p2 (.cons p23 (.cons p227 (.cons p1019903 .nil)))) (by decide +kernel)
private theorem p171539 : Nat.Prime 171539 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (431, 1)]) (.cons p2 (.cons p199 (.cons p431 .nil))) (by decide +kernel)
private theorem p10649827277 : Nat.Prime 10649827277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (83, 1), (171539, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p83 (.cons p171539 .nil))))) (by decide +kernel)
private theorem row25798 : Covered 25798 25799 :=
  one (certified_pair (j:=25798) (d:=75) p10649827127 p10649827277 (by decide +kernel))
private theorem p26104541 : Nat.Prime 26104541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 2), (23, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p313254493 : Nat.Prime 313254493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (26104541, 1)]) (.cons p2 (.cons p3 (.cons p26104541 .nil))) (by decide +kernel)
private theorem p10650652763 : Nat.Prime 10650652763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (313254493, 1)]) (.cons p2 (.cons p17 (.cons p313254493 .nil))) (by decide +kernel)
private theorem p25801 : Nat.Prime 25801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p266266321 : Nat.Prime 266266321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (43, 1), (25801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p25801 .nil))))) (by decide +kernel)
private theorem p10650652841 : Nat.Prime 10650652841 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (266266321, 1)]) (.cons p2 (.cons p5 (.cons p266266321 .nil))) (by decide +kernel)
private theorem row25799 : Covered 25799 25800 :=
  one (certified_pair (j:=25799) (d:=39) p10650652763 p10650652841 (by decide +kernel))
private theorem p30253 : Nat.Prime 30253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2521, 1)]) (.cons p2 (.cons p3 (.cons p2521 .nil))) (by decide +kernel)
private theorem p10891081 : Nat.Prime 10891081 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (30253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p30253 .nil)))) (by decide +kernel)
private theorem p10651477219 : Nat.Prime 10651477219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (10891081, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p10891081 .nil)))) (by decide +kernel)
private theorem p5839627 : Nat.Prime 5839627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 3), (443, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p443 .nil)))) (by decide +kernel)
private theorem p10651479649 : Nat.Prime 10651479649 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (19, 1), (5839627, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5839627 .nil)))) (by decide +kernel)
private theorem row25800 : Covered 25800 25801 :=
  one (certified_pair (j:=25800) (d:=1215) p10651477219 p10651479649 (by decide +kernel))
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p17383 : Nat.Prime 17383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2897, 1)]) (.cons p2 (.cons p3 (.cons p2897 .nil))) (by decide +kernel)
private theorem p6953201 : Nat.Prime 6953201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (17383, 1)]) (.cons p2 (.cons p5 (.cons p17383 .nil))) (by decide +kernel)
private theorem p10652303933 : Nat.Prime 10652303933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (383, 1), (6953201, 1)]) (.cons p2 (.cons p383 (.cons p6953201 .nil))) (by decide +kernel)
private theorem p9521 : Nat.Prime 9521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10652304263 : Nat.Prime 10652304263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (587, 1), (953, 1), (9521, 1)]) (.cons p2 (.cons p587 (.cons p953 (.cons p9521 .nil)))) (by decide +kernel)
private theorem row25801 : Covered 25801 25802 :=
  one (certified_pair (j:=25801) (d:=165) p10652303933 p10652304263 (by decide +kernel))
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p14699 : Nat.Prime 14699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7349, 1)]) (.cons p2 (.cons p7349 .nil)) (by decide +kernel)
private theorem p380468917 : Nat.Prime 380468917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (719, 1), (14699, 1)]) (.cons p2 (.cons p3 (.cons p719 (.cons p14699 .nil)))) (by decide +kernel)
private theorem p10653129677 : Nat.Prime 10653129677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (380468917, 1)]) (.cons p2 (.cons p7 (.cons p380468917 .nil))) (by decide +kernel)
private theorem p77191 : Nat.Prime 77191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p83 .nil))))) (by decide +kernel)
private theorem p10653129911 : Nat.Prime 10653129911 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (37, 1), (373, 1), (77191, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p373 (.cons p77191 .nil))))) (by decide +kernel)
private theorem row25802 : Covered 25802 25803 :=
  one (certified_pair (j:=25802) (d:=117) p10653129677 p10653129911 (by decide +kernel))
private theorem p8719 : Nat.Prime 8719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p1453 .nil))) (by decide +kernel)
private theorem p9257 : Nat.Prime 9257 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (89, 1)]) (.cons p2 (.cons p13 (.cons p89 .nil))) (by decide +kernel)
private theorem p10653955357 : Nat.Prime 10653955357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (8719, 1), (9257, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8719 (.cons p9257 .nil))))) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p29339 : Nat.Prime 29339 :=
  certified_prime (a:=2) (f:=[(2, 1), (14669, 1)]) (.cons p2 (.cons p14669 .nil)) (by decide +kernel)
private theorem p410747 : Nat.Prime 410747 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29339, 1)]) (.cons p2 (.cons p7 (.cons p29339 .nil))) (by decide +kernel)
private theorem p10653955687 : Nat.Prime 10653955687 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (131, 1), (410747, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 (.cons p410747 .nil))))) (by decide +kernel)
private theorem row25803 : Covered 25803 25804 :=
  one (certified_pair (j:=25803) (d:=165) p10653955357 p10653955687 (by decide +kernel))
private theorem p179579 : Nat.Prime 179579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (101, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p127 .nil)))) (by decide +kernel)
private theorem p761055803 : Nat.Prime 761055803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (163, 1), (179579, 1)]) (.cons p2 (.cons p13 (.cons p163 (.cons p179579 .nil)))) (by decide +kernel)
private theorem p10654781243 : Nat.Prime 10654781243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (761055803, 1)]) (.cons p2 (.cons p7 (.cons p761055803 .nil))) (by decide +kernel)
private theorem p266369533 : Nat.Prime 266369533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (17, 1), (23, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 (.cons p23 (.cons p397 .nil))))))) (by decide +kernel)
private theorem p10654781321 : Nat.Prime 10654781321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (266369533, 1)]) (.cons p2 (.cons p5 (.cons p266369533 .nil))) (by decide +kernel)
private theorem row25804 : Covered 25804 25805 :=
  one (certified_pair (j:=25804) (d:=39) p10654781243 p10654781321 (by decide +kernel))
private theorem p665975413 : Nat.Prime 665975413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (239, 1), (25801, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p25801 .nil)))) (by decide +kernel)
private theorem p10655606609 : Nat.Prime 10655606609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (665975413, 1)]) (.cons p2 (.cons p665975413 .nil)) (by decide +kernel)
private theorem p5521 : Nat.Prime 5521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p320219 : Nat.Prime 320219 :=
  certified_prime (a:=6) (f:=[(2, 1), (29, 1), (5521, 1)]) (.cons p2 (.cons p29 (.cons p5521 .nil))) (by decide +kernel)
private theorem p113357527 : Nat.Prime 113357527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (320219, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p320219 .nil)))) (by decide +kernel)
private theorem p10655607539 : Nat.Prime 10655607539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (113357527, 1)]) (.cons p2 (.cons p47 (.cons p113357527 .nil))) (by decide +kernel)
private theorem row25805 : Covered 25805 25806 :=
  one (certified_pair (j:=25805) (d:=465) p10655606609 p10655607539 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p93477479 : Nat.Prime 93477479 :=
  certified_prime (a:=7) (f:=[(2, 1), (53, 1), (389, 1), (2267, 1)]) (.cons p2 (.cons p53 (.cons p389 (.cons p2267 .nil)))) (by decide +kernel)
private theorem p10656432607 : Nat.Prime 10656432607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (93477479, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p93477479 .nil)))) (by decide +kernel)
private theorem p838561 : Nat.Prime 838561 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p10656433189 : Nat.Prime 10656433189 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (353, 1), (838561, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p838561 .nil)))) (by decide +kernel)
private theorem row25806 : Covered 25806 25807 :=
  one (certified_pair (j:=25806) (d:=291) p10656432607 p10656433189 (by decide +kernel))
private theorem p2808977 : Nat.Prime 2808977 :=
  certified_prime (a:=3) (f:=[(2, 4), (419, 2)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p10657258739 : Nat.Prime 10657258739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (271, 1), (2808977, 1)]) (.cons p2 (.cons p7 (.cons p271 (.cons p2808977 .nil)))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p102679 : Nat.Prime 102679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p157 .nil)))) (by decide +kernel)
private theorem p10657258769 : Nat.Prime 10657258769 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (13, 1), (499, 1), (102679, 1)]) (.cons p2 (.cons p13 (.cons p499 (.cons p102679 .nil)))) (by decide +kernel)
private theorem row25807 : Covered 25807 25808 :=
  one (certified_pair (j:=25807) (d:=15) p10657258739 p10657258769 (by decide +kernel))
private theorem p587287 : Nat.Prime 587287 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (7, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p79 .nil))))) (by decide +kernel)
private theorem p10658084477 : Nat.Prime 10658084477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (349, 1), (587287, 1)]) (.cons p2 (.cons p13 (.cons p349 (.cons p587287 .nil)))) (by decide +kernel)
private theorem p40679713 : Nat.Prime 40679713 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (197, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p239 .nil)))) (by decide +kernel)
private theorem p10658084807 : Nat.Prime 10658084807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (131, 1), (40679713, 1)]) (.cons p2 (.cons p131 (.cons p40679713 .nil))) (by decide +kernel)
private theorem row25808 : Covered 25808 25809 :=
  one (certified_pair (j:=25808) (d:=165) p10658084477 p10658084807 (by decide +kernel))
private theorem p42577 : Nat.Prime 42577 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p766387 : Nat.Prime 766387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (42577, 1)]) (.cons p2 (.cons p3 (.cons p42577 .nil))) (by decide +kernel)
private theorem p10658910397 : Nat.Prime 10658910397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (61, 1), (766387, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 (.cons p766387 .nil))))) (by decide +kernel)
private theorem p24421 : Nat.Prime 24421 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p683789 : Nat.Prime 683789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (24421, 1)]) (.cons p2 (.cons p7 (.cons p24421 .nil))) (by decide +kernel)
private theorem p1367579 : Nat.Prime 1367579 :=
  certified_prime (a:=2) (f:=[(2, 1), (683789, 1)]) (.cons p2 (.cons p683789 .nil)) (by decide +kernel)
private theorem p10658910727 : Nat.Prime 10658910727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (433, 1), (1367579, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p1367579 .nil)))) (by decide +kernel)
private theorem row25809 : Covered 25809 25810 :=
  one (certified_pair (j:=25809) (d:=165) p10658910397 p10658910727 (by decide +kernel))
private theorem p2192459 : Nat.Prime 2192459 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (103, 1), (367, 1)]) (.cons p2 (.cons p29 (.cons p103 (.cons p367 .nil)))) (by decide +kernel)
private theorem p10659735659 : Nat.Prime 10659735659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (17, 1), (2192459, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p2192459 .nil))))) (by decide +kernel)
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p190352453 : Nat.Prime 190352453 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (157, 1), (4969, 1)]) (.cons p2 (.cons p61 (.cons p157 (.cons p4969 .nil)))) (by decide +kernel)
private theorem p10659737369 : Nat.Prime 10659737369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (190352453, 1)]) (.cons p2 (.cons p7 (.cons p190352453 .nil))) (by decide +kernel)
private theorem row25810 : Covered 25810 25811 :=
  one (certified_pair (j:=25810) (d:=855) p10659735659 p10659737369 (by decide +kernel))
private theorem p1791089 : Nat.Prime 1791089 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (79, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p79 (.cons p109 .nil)))) (by decide +kernel)
private theorem p85972273 : Nat.Prime 85972273 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (1791089, 1)]) (.cons p2 (.cons p3 (.cons p1791089 .nil))) (by decide +kernel)
private theorem p10660561853 : Nat.Prime 10660561853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (85972273, 1)]) (.cons p2 (.cons p31 (.cons p85972273 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p57737 : Nat.Prime 57737 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1031, 1)]) (.cons p2 (.cons p7 (.cons p1031 .nil))) (by decide +kernel)
private theorem p4618961 : Nat.Prime 4618961 :=
  certified_prime (a:=11) (f:=[(2, 4), (5, 1), (57737, 1)]) (.cons p2 (.cons p5 (.cons p57737 .nil))) (by decide +kernel)
private theorem p9237923 : Nat.Prime 9237923 :=
  certified_prime (a:=2) (f:=[(2, 1), (4618961, 1)]) (.cons p2 (.cons p4618961 .nil)) (by decide +kernel)
private theorem p10660563143 : Nat.Prime 10660563143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (577, 1), (9237923, 1)]) (.cons p2 (.cons p577 (.cons p9237923 .nil))) (by decide +kernel)
private theorem row25811 : Covered 25811 25812 :=
  one (certified_pair (j:=25811) (d:=645) p10660561853 p10660563143 (by decide +kernel))
private theorem p26261 : Nat.Prime 26261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p10661388259 : Nat.Prime 10661388259 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (953, 1), (26261, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p953 (.cons p26261 .nil))))) (by decide +kernel)
private theorem p37018711 : Nat.Prime 37018711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (239, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p1721 .nil))))) (by decide +kernel)
private theorem p10661388769 : Nat.Prime 10661388769 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 2), (37018711, 1)]) (.cons p2 (.cons p3 (.cons p37018711 .nil))) (by decide +kernel)
private theorem row25812 : Covered 25812 25813 :=
  one (certified_pair (j:=25812) (d:=255) p10661388259 p10661388769 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p10662214331 : Nat.Prime 10662214331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (293, 1), (1049, 1), (3469, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p1049 (.cons p3469 .nil))))) (by decide +kernel)
private theorem p80341 : Nat.Prime 80341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p103 .nil))))) (by decide +kernel)
private theorem p10662214793 : Nat.Prime 10662214793 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (53, 1), (313, 1), (80341, 1)]) (.cons p2 (.cons p53 (.cons p313 (.cons p80341 .nil)))) (by decide +kernel)
private theorem row25813 : Covered 25813 25814 :=
  one (certified_pair (j:=25813) (d:=231) p10662214331 p10662214793 (by decide +kernel))
private theorem p16661 : Nat.Prime 16661 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p20826251 : Nat.Prime 20826251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (16661, 1)]) (.cons p2 (.cons p5 (.cons p16661 .nil))) (by decide +kernel)
private theorem p10663040513 : Nat.Prime 10663040513 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (20826251, 1)]) (.cons p2 (.cons p20826251 .nil)) (by decide +kernel)
private theorem p21407 : Nat.Prime 21407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p139 .nil)))) (by decide +kernel)
private theorem p49811 : Nat.Prime 49811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p293 .nil)))) (by decide +kernel)
private theorem p10663040771 : Nat.Prime 10663040771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (21407, 1), (49811, 1)]) (.cons p2 (.cons p5 (.cons p21407 (.cons p49811 .nil)))) (by decide +kernel)
private theorem row25814 : Covered 25814 25815 :=
  one (certified_pair (j:=25814) (d:=129) p10663040513 p10663040771 (by decide +kernel))
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p13997 : Nat.Prime 13997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3499, 1)]) (.cons p2 (.cons p3499 .nil)) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p21163 : Nat.Prime 21163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p3527 .nil))) (by decide +kernel)
private theorem p10663866397 : Nat.Prime 10663866397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (13997, 1), (21163, 1)]) (.cons p2 (.cons p3 (.cons p13997 (.cons p21163 .nil)))) (by decide +kernel)
private theorem p117353 : Nat.Prime 117353 :=
  certified_prime (a:=3) (f:=[(2, 3), (14669, 1)]) (.cons p2 (.cons p14669 .nil)) (by decide +kernel)
private theorem p10663867111 : Nat.Prime 10663867111 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (233, 1), (117353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p233 (.cons p117353 .nil)))))) (by decide +kernel)
private theorem row25815 : Covered 25815 25816 :=
  one (certified_pair (j:=25815) (d:=357) p10663866397 p10663867111 (by decide +kernel))
private theorem p59467 : Nat.Prime 59467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p89669 : Nat.Prime 89669 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (773, 1)]) (.cons p2 (.cons p29 (.cons p773 .nil))) (by decide +kernel)
private theorem p10664692847 : Nat.Prime 10664692847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59467, 1), (89669, 1)]) (.cons p2 (.cons p59467 (.cons p89669 .nil))) (by decide +kernel)
private theorem p14447 : Nat.Prime 14447 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (233, 1)]) (.cons p2 (.cons p31 (.cons p233 .nil))) (by decide +kernel)
private theorem p375623 : Nat.Prime 375623 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (14447, 1)]) (.cons p2 (.cons p13 (.cons p14447 .nil))) (by decide +kernel)
private theorem p2253739 : Nat.Prime 2253739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (375623, 1)]) (.cons p2 (.cons p3 (.cons p375623 .nil))) (by decide +kernel)
private theorem p10664692949 : Nat.Prime 10664692949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 2), (2253739, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2253739 .nil)))) (by decide +kernel)
private theorem row25816 : Covered 25816 25817 :=
  one (certified_pair (j:=25816) (d:=51) p10664692847 p10664692949 (by decide +kernel))
private theorem p37292023 : Nat.Prime 37292023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 2), (1913, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p10665518579 : Nat.Prime 10665518579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (37292023, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p37292023 .nil)))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p209687 : Nat.Prime 209687 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (1777, 1)]) (.cons p2 (.cons p59 (.cons p1777 .nil))) (by decide +kernel)
private theorem p10665519569 : Nat.Prime 10665519569 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (11, 1), (17, 2), (209687, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p209687 .nil)))) (by decide +kernel)
private theorem row25817 : Covered 25817 25818 :=
  one (certified_pair (j:=25817) (d:=495) p10665518579 p10665519569 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p10666344427 : Nat.Prime 10666344427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (3821, 1), (4517, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p3821 (.cons p4517 .nil))))) (by decide +kernel)
private theorem p18481 : Nat.Prime 18481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p444431089 : Nat.Prime 444431089 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (167, 1), (18481, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p18481 .nil)))) (by decide +kernel)
private theorem p10666346137 : Nat.Prime 10666346137 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (444431089, 1)]) (.cons p2 (.cons p3 (.cons p444431089 .nil))) (by decide +kernel)
private theorem row25818 : Covered 25818 25819 :=
  one (certified_pair (j:=25818) (d:=855) p10666344427 p10666346137 (by decide +kernel))
private theorem p551503 : Nat.Prime 551503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1459 .nil)))) (by decide +kernel)
private theorem p10667171027 : Nat.Prime 10667171027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (509, 1), (551503, 1)]) (.cons p2 (.cons p19 (.cons p509 (.cons p551503 .nil)))) (by decide +kernel)
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p162649 : Nat.Prime 162649 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 4), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p10667172017 : Nat.Prime 10667172017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (4099, 1), (162649, 1)]) (.cons p2 (.cons p4099 (.cons p162649 .nil))) (by decide +kernel)
private theorem row25819 : Covered 25819 25820 :=
  one (certified_pair (j:=25819) (d:=495) p10667171027 p10667172017 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10667997761 : Nat.Prime 10667997761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (7, 2), (17, 1), (31, 1), (1291, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p31 (.cons p1291 .nil)))))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p9413 : Nat.Prime 9413 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p181 .nil))) (by decide +kernel)
private theorem p188261 : Nat.Prime 188261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (9413, 1)]) (.cons p2 (.cons p5 (.cons p9413 .nil))) (by decide +kernel)
private theorem p10667997827 : Nat.Prime 10667997827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (977, 1), (188261, 1)]) (.cons p2 (.cons p29 (.cons p977 (.cons p188261 .nil)))) (by decide +kernel)
private theorem row25820 : Covered 25820 25821 :=
  one (certified_pair (j:=25820) (d:=33) p10667997761 p10667997827 (by decide +kernel))
private theorem p889068673 : Nat.Prime 889068673 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 2), (19, 1), (151, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p151 (.cons p269 .nil))))) (by decide +kernel)
private theorem p10668824077 : Nat.Prime 10668824077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (889068673, 1)]) (.cons p2 (.cons p3 (.cons p889068673 .nil))) (by decide +kernel)
private theorem p2744039 : Nat.Prime 2744039 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 2), (17, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p21952313 : Nat.Prime 21952313 :=
  certified_prime (a:=3) (f:=[(2, 3), (2744039, 1)]) (.cons p2 (.cons p2744039 .nil)) (by decide +kernel)
private theorem p10668824119 : Nat.Prime 10668824119 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 5), (21952313, 1)]) (.cons p2 (.cons p3 (.cons p21952313 .nil))) (by decide +kernel)
private theorem row25821 : Covered 25821 25822 :=
  one (certified_pair (j:=25821) (d:=21) p10668824077 p10668824119 (by decide +kernel))
private theorem p13681 : Nat.Prime 13681 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4323197 : Nat.Prime 4323197 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (13681, 1)]) (.cons p2 (.cons p79 (.cons p13681 .nil))) (by decide +kernel)
private theorem p10669650197 : Nat.Prime 10669650197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (617, 1), (4323197, 1)]) (.cons p2 (.cons p617 (.cons p4323197 .nil))) (by decide +kernel)
private theorem p10669650671 : Nat.Prime 10669650671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (71, 1), (293, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p71 (.cons p293 (.cons p431 .nil))))))) (by decide +kernel)
private theorem row25822 : Covered 25822 25823 :=
  one (certified_pair (j:=25822) (d:=237) p10669650197 p10669650671 (by decide +kernel))
private theorem p20231 : Nat.Prime 20231 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (7, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p65929 : Nat.Prime 65929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p67 .nil)))) (by decide +kernel)
private theorem p10670476793 : Nat.Prime 10670476793 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (20231, 1), (65929, 1)]) (.cons p2 (.cons p20231 (.cons p65929 .nil))) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p313009 : Nat.Prime 313009 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (6521, 1)]) (.cons p2 (.cons p3 (.cons p6521 .nil))) (by decide +kernel)
private theorem p10670476811 : Nat.Prime 10670476811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (487, 1), (313009, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p487 (.cons p313009 .nil))))) (by decide +kernel)
private theorem row25823 : Covered 25823 25824 :=
  one (certified_pair (j:=25823) (d:=9) p10670476793 p10670476811 (by decide +kernel))
private theorem p50527 : Nat.Prime 50527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 .nil)))) (by decide +kernel)
private theorem p80843201 : Nat.Prime 80843201 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (50527, 1)]) (.cons p2 (.cons p5 (.cons p50527 .nil))) (by decide +kernel)
private theorem p10671302533 : Nat.Prime 10671302533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (80843201, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p80843201 .nil)))) (by decide +kernel)
private theorem p95621 : Nat.Prime 95621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (683, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p683 .nil)))) (by decide +kernel)
private theorem p59285021 : Nat.Prime 59285021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (95621, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p95621 .nil)))) (by decide +kernel)
private theorem p118570043 : Nat.Prime 118570043 :=
  certified_prime (a:=2) (f:=[(2, 1), (59285021, 1)]) (.cons p2 (.cons p59285021 .nil)) (by decide +kernel)
private theorem p10671303871 : Nat.Prime 10671303871 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (118570043, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p118570043 .nil)))) (by decide +kernel)
private theorem row25824 : Covered 25824 25825 :=
  one (certified_pair (j:=25824) (d:=669) p10671302533 p10671303871 (by decide +kernel))
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p266803213 : Nat.Prime 266803213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (331, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p331 (.cons p5167 .nil))))) (by decide +kernel)
private theorem p10672128521 : Nat.Prime 10672128521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (266803213, 1)]) (.cons p2 (.cons p5 (.cons p266803213 .nil))) (by decide +kernel)
private theorem p34897 : Nat.Prime 34897 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p152909 : Nat.Prime 152909 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (43, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p127 .nil)))) (by decide +kernel)
private theorem p10672130747 : Nat.Prime 10672130747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (34897, 1), (152909, 1)]) (.cons p2 (.cons p34897 (.cons p152909 .nil))) (by decide +kernel)
private theorem row25825 : Covered 25825 25826 :=
  one (certified_pair (j:=25825) (d:=1113) p10672128521 p10672130747 (by decide +kernel))
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p131143 : Nat.Prime 131143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1987 .nil)))) (by decide +kernel)
private theorem p786859 : Nat.Prime 786859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (131143, 1)]) (.cons p2 (.cons p3 (.cons p131143 .nil))) (by decide +kernel)
private theorem p10672955477 : Nat.Prime 10672955477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3391, 1), (786859, 1)]) (.cons p2 (.cons p3391 (.cons p786859 .nil))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p201209 : Nat.Prime 201209 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (3593, 1)]) (.cons p2 (.cons p7 (.cons p3593 .nil))) (by decide +kernel)
private theorem p402419 : Nat.Prime 402419 :=
  certified_prime (a:=2) (f:=[(2, 1), (201209, 1)]) (.cons p2 (.cons p201209 .nil)) (by decide +kernel)
private theorem p10672956719 : Nat.Prime 10672956719 :=
  certified_prime_with_fuel (fuel:=34) (a:=41) (f:=[(2, 1), (89, 1), (149, 1), (402419, 1)]) (.cons p2 (.cons p89 (.cons p149 (.cons p402419 .nil)))) (by decide +kernel)
private theorem row25826 : Covered 25826 25827 :=
  one (certified_pair (j:=25826) (d:=621) p10672955477 p10672956719 (by decide +kernel))
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4392503 : Nat.Prime 4392503 :=
  certified_prime (a:=5) (f:=[(2, 1), (557, 1), (3943, 1)]) (.cons p2 (.cons p557 (.cons p3943 .nil))) (by decide +kernel)
private theorem p10673782291 : Nat.Prime 10673782291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (4392503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4392503 .nil)))) (by decide +kernel)
private theorem p4538173 : Nat.Prime 4538173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (317, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p10673782897 : Nat.Prime 10673782897 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (4538173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4538173 .nil)))) (by decide +kernel)
private theorem row25827 : Covered 25827 25828 :=
  one (certified_pair (j:=25827) (d:=303) p10673782291 p10673782897 (by decide +kernel))
private theorem p10739 : Nat.Prime 10739 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10674608957 : Nat.Prime 10674608957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (29, 1), (41, 1), (10739, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p29 (.cons p41 (.cons p10739 .nil)))))) (by decide +kernel)
private theorem p8369 : Nat.Prime 8369 :=
  certified_prime (a:=3) (f:=[(2, 4), (523, 1)]) (.cons p2 (.cons p523 .nil)) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p7247 : Nat.Prime 7247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3623, 1)]) (.cons p2 (.cons p3623 .nil)) (by decide +kernel)
private theorem p57977 : Nat.Prime 57977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7247, 1)]) (.cons p2 (.cons p7247 .nil)) (by decide +kernel)
private theorem p10674609287 : Nat.Prime 10674609287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (8369, 1), (57977, 1)]) (.cons p2 (.cons p11 (.cons p8369 (.cons p57977 .nil)))) (by decide +kernel)
private theorem row25828 : Covered 25828 25829 :=
  one (certified_pair (j:=25828) (d:=165) p10674608957 p10674609287 (by decide +kernel))
private theorem p27514009 : Nat.Prime 27514009 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (263, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p1453 .nil)))) (by decide +kernel)
private theorem p10675435493 : Nat.Prime 10675435493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (97, 1), (27514009, 1)]) (.cons p2 (.cons p97 (.cons p27514009 .nil))) (by decide +kernel)
private theorem p97049417 : Nat.Prime 97049417 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (311, 1), (2053, 1)]) (.cons p2 (.cons p19 (.cons p311 (.cons p2053 .nil)))) (by decide +kernel)
private theorem p10675435871 : Nat.Prime 10675435871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (97049417, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97049417 .nil)))) (by decide +kernel)
private theorem row25829 : Covered 25829 25830 :=
  one (certified_pair (j:=25829) (d:=189) p10675435493 p10675435871 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p30971 : Nat.Prime 30971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p163 .nil)))) (by decide +kernel)
private theorem p10676261179 : Nat.Prime 10676261179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (1741, 1), (30971, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1741 (.cons p30971 .nil))))) (by decide +kernel)
private theorem p1845827 : Nat.Prime 1845827 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (233, 2)]) (.cons p2 (.cons p17 (.cons p233 .nil))) (by decide +kernel)
private theorem p10676263369 : Nat.Prime 10676263369 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (241, 1), (1845827, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p1845827 .nil)))) (by decide +kernel)
private theorem row25830 : Covered 25830 25831 :=
  one (certified_pair (j:=25830) (d:=1095) p10676261179 p10676263369 (by decide +kernel))
private theorem p8231 : Nat.Prime 8231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p823 .nil))) (by decide +kernel)
private theorem p67576511 : Nat.Prime 67576511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (821, 1), (8231, 1)]) (.cons p2 (.cons p5 (.cons p821 (.cons p8231 .nil)))) (by decide +kernel)
private theorem p10677088739 : Nat.Prime 10677088739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (79, 1), (67576511, 1)]) (.cons p2 (.cons p79 (.cons p67576511 .nil))) (by decide +kernel)
private theorem p4699423 : Nat.Prime 4699423 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (19, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p10677089057 : Nat.Prime 10677089057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (71, 1), (4699423, 1)]) (.cons p2 (.cons p71 (.cons p4699423 .nil))) (by decide +kernel)
private theorem row25831 : Covered 25831 25832 :=
  one (certified_pair (j:=25831) (d:=159) p10677088739 p10677089057 (by decide +kernel))
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p38891 : Nat.Prime 38891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3889, 1)]) (.cons p2 (.cons p5 (.cons p3889 .nil))) (by decide +kernel)
private theorem p5133613 : Nat.Prime 5133613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (38891, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p38891 .nil)))) (by decide +kernel)
private theorem p2669478761 : Nat.Prime 2669478761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (5133613, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p5133613 .nil)))) (by decide +kernel)
private theorem p5338957523 : Nat.Prime 5338957523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2669478761, 1)]) (.cons p2 (.cons p2669478761 .nil)) (by decide +kernel)
private theorem p10677915047 : Nat.Prime 10677915047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5338957523, 1)]) (.cons p2 (.cons p5338957523 .nil)) (by decide +kernel)
private theorem p23857 : Nat.Prime 23857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10677916061 : Nat.Prime 10677916061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (23, 1), (139, 1), (23857, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p139 (.cons p23857 .nil)))))) (by decide +kernel)
private theorem row25832 : Covered 25832 25833 :=
  one (certified_pair (j:=25832) (d:=507) p10677915047 p10677916061 (by decide +kernel))
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p10678742017 : Nat.Prime 10678742017 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 10), (3, 1), (887, 1), (3919, 1)]) (.cons p2 (.cons p3 (.cons p887 (.cons p3919 .nil)))) (by decide +kernel)
private theorem p21187981 : Nat.Prime 21187981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (11, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p254255773 : Nat.Prime 254255773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (21187981, 1)]) (.cons p2 (.cons p3 (.cons p21187981 .nil))) (by decide +kernel)
private theorem p10678742467 : Nat.Prime 10678742467 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (254255773, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p254255773 .nil)))) (by decide +kernel)
private theorem row25833 : Covered 25833 25834 :=
  one (certified_pair (j:=25833) (d:=225) p10678742017 p10678742467 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p47911 : Nat.Prime 47911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p1054043 : Nat.Prime 1054043 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (47911, 1)]) (.cons p2 (.cons p11 (.cons p47911 .nil))) (by decide +kernel)
private theorem p2108087 : Nat.Prime 2108087 :=
  certified_prime (a:=5) (f:=[(2, 1), (1054043, 1)]) (.cons p2 (.cons p1054043 .nil)) (by decide +kernel)
private theorem p10679568743 : Nat.Prime 10679568743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (149, 1), (2108087, 1)]) (.cons p2 (.cons p17 (.cons p149 (.cons p2108087 .nil)))) (by decide +kernel)
private theorem p43891 : Nat.Prime 43891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p965603 : Nat.Prime 965603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43891, 1)]) (.cons p2 (.cons p11 (.cons p43891 .nil))) (by decide +kernel)
private theorem p10679569181 : Nat.Prime 10679569181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (79, 1), (965603, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p965603 .nil))))) (by decide +kernel)
private theorem row25834 : Covered 25834 25835 :=
  one (certified_pair (j:=25834) (d:=219) p10679568743 p10679569181 (by decide +kernel))
private theorem p492911 : Nat.Prime 492911 :=
  certified_prime (a:=33) (f:=[(2, 1), (5, 1), (11, 1), (4481, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4481 .nil)))) (by decide +kernel)
private theorem p10680395549 : Nat.Prime 10680395549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5417, 1), (492911, 1)]) (.cons p2 (.cons p5417 (.cons p492911 .nil))) (by decide +kernel)
private theorem p10680395879 : Nat.Prime 10680395879 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (97, 1), (137, 1), (251, 1), (1601, 1)]) (.cons p2 (.cons p97 (.cons p137 (.cons p251 (.cons p1601 .nil))))) (by decide +kernel)
private theorem row25835 : Covered 25835 25836 :=
  one (certified_pair (j:=25835) (d:=165) p10680395549 p10680395879 (by decide +kernel))
private theorem p13721 : Nat.Prime 13721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 3)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p10681222219 : Nat.Prime 10681222219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (5641, 1), (13721, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5641 (.cons p13721 .nil))))) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p51439 : Nat.Prime 51439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8573, 1)]) (.cons p2 (.cons p3 (.cons p8573 .nil))) (by decide +kernel)
private theorem p617269 : Nat.Prime 617269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (51439, 1)]) (.cons p2 (.cons p3 (.cons p51439 .nil))) (by decide +kernel)
private theorem p10681222777 : Nat.Prime 10681222777 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (103, 1), (617269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p617269 .nil))))) (by decide +kernel)
private theorem row25836 : Covered 25836 25837 :=
  one (certified_pair (j:=25836) (d:=279) p10681222219 p10681222777 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p431947 : Nat.Prime 431947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (19, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p421 .nil)))) (by decide +kernel)
private theorem p10682049311 : Nat.Prime 10682049311 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (2473, 1), (431947, 1)]) (.cons p2 (.cons p5 (.cons p2473 (.cons p431947 .nil)))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p10682049317 : Nat.Prime 10682049317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 2), (1667, 2)]) (.cons p2 (.cons p31 (.cons p1667 .nil))) (by decide +kernel)
private theorem row25837 : Covered 25837 25838 :=
  one (certified_pair (j:=25837) (d:=3) p10682049311 p10682049317 (by decide +kernel))
private theorem p429929 : Nat.Prime 429929 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (881, 1)]) (.cons p2 (.cons p61 (.cons p881 .nil))) (by decide +kernel)
private theorem p10682875793 : Nat.Prime 10682875793 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (1553, 1), (429929, 1)]) (.cons p2 (.cons p1553 (.cons p429929 .nil))) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p159541 : Nat.Prime 159541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2659 .nil)))) (by decide +kernel)
private theorem p957247 : Nat.Prime 957247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (159541, 1)]) (.cons p2 (.cons p3 (.cons p159541 .nil))) (by decide +kernel)
private theorem p1068287653 : Nat.Prime 1068287653 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (31, 1), (957247, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p957247 .nil)))) (by decide +kernel)
private theorem p10682876531 : Nat.Prime 10682876531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1068287653, 1)]) (.cons p2 (.cons p5 (.cons p1068287653 .nil))) (by decide +kernel)
private theorem row25838 : Covered 25838 25839 :=
  one (certified_pair (j:=25838) (d:=369) p10682875793 p10682876531 (by decide +kernel))
private theorem p10683702433 : Nat.Prime 10683702433 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (13, 1), (19, 1), (101, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p101 (.cons p1487 .nil)))))) (by decide +kernel)
private theorem p630307 : Nat.Prime 630307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p10683703651 : Nat.Prime 10683703651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (113, 1), (630307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p630307 .nil))))) (by decide +kernel)
private theorem row25839 : Covered 25839 25840 :=
  one (certified_pair (j:=25839) (d:=609) p10683702433 p10683703651 (by decide +kernel))
private theorem p23027 : Nat.Prime 23027 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (397, 1)]) (.cons p2 (.cons p29 (.cons p397 .nil))) (by decide +kernel)
private theorem p6677831 : Nat.Prime 6677831 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (29, 1), (23027, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p23027 .nil)))) (by decide +kernel)
private theorem p534226481 : Nat.Prime 534226481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (6677831, 1)]) (.cons p2 (.cons p5 (.cons p6677831 .nil))) (by decide +kernel)
private theorem p10684529621 : Nat.Prime 10684529621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (534226481, 1)]) (.cons p2 (.cons p5 (.cons p534226481 .nil))) (by decide +kernel)
private theorem p4973 : Nat.Prime 4973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p89521 : Nat.Prime 89521 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p373 .nil)))) (by decide +kernel)
private theorem p537127 : Nat.Prime 537127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89521, 1)]) (.cons p2 (.cons p3 (.cons p89521 .nil))) (by decide +kernel)
private theorem p5342265143 : Nat.Prime 5342265143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4973, 1), (537127, 1)]) (.cons p2 (.cons p4973 (.cons p537127 .nil))) (by decide +kernel)
private theorem p10684530287 : Nat.Prime 10684530287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5342265143, 1)]) (.cons p2 (.cons p5342265143 .nil)) (by decide +kernel)
private theorem row25840 : Covered 25840 25841 :=
  one (certified_pair (j:=25840) (d:=333) p10684529621 p10684530287 (by decide +kernel))
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p110807 : Nat.Prime 110807 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (3259, 1)]) (.cons p2 (.cons p17 (.cons p3259 .nil))) (by decide +kernel)
private theorem p664843 : Nat.Prime 664843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (110807, 1)]) (.cons p2 (.cons p3 (.cons p110807 .nil))) (by decide +kernel)
private theorem p10685356697 : Nat.Prime 10685356697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (41, 1), (664843, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p664843 .nil)))) (by decide +kernel)
private theorem p17077 : Nat.Prime 17077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p2151703 : Nat.Prime 2151703 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (17077, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17077 .nil)))) (by decide +kernel)
private theorem p10685357099 : Nat.Prime 10685357099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (191, 1), (2151703, 1)]) (.cons p2 (.cons p13 (.cons p191 (.cons p2151703 .nil)))) (by decide +kernel)
private theorem row25841 : Covered 25841 25842 :=
  one (certified_pair (j:=25841) (d:=201) p10685356697 p10685357099 (by decide +kernel))
private theorem p1000579 : Nat.Prime 1000579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (67, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 (.cons p131 .nil))))) (by decide +kernel)
private theorem p10686183721 : Nat.Prime 10686183721 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (89, 1), (1000579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p1000579 .nil))))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p254432953 : Nat.Prime 254432953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (19, 1), (61, 1), (3049, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 (.cons p3049 .nil))))) (by decide +kernel)
private theorem p10686184027 : Nat.Prime 10686184027 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (254432953, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p254432953 .nil)))) (by decide +kernel)
private theorem row25842 : Covered 25842 25843 :=
  one (certified_pair (j:=25842) (d:=153) p10686183721 p10686184027 (by decide +kernel))
private theorem p128203 : Nat.Prime 128203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p929 .nil)))) (by decide +kernel)
private theorem p1282031 : Nat.Prime 1282031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (128203, 1)]) (.cons p2 (.cons p5 (.cons p128203 .nil))) (by decide +kernel)
private theorem p10687010417 : Nat.Prime 10687010417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (521, 1), (1282031, 1)]) (.cons p2 (.cons p521 (.cons p1282031 .nil))) (by decide +kernel)
private theorem p2713817 : Nat.Prime 2713817 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 3), (23, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10687011347 : Nat.Prime 10687011347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (179, 1), (2713817, 1)]) (.cons p2 (.cons p11 (.cons p179 (.cons p2713817 .nil)))) (by decide +kernel)
private theorem row25843 : Covered 25843 25844 :=
  one (certified_pair (j:=25843) (d:=465) p10687010417 p10687011347 (by decide +kernel))
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p23209 : Nat.Prime 23209 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p967 .nil))) (by decide +kernel)
private theorem p10687837337 : Nat.Prime 10687837337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (5233, 1), (23209, 1)]) (.cons p2 (.cons p11 (.cons p5233 (.cons p23209 .nil)))) (by decide +kernel)
private theorem p986509 : Nat.Prime 986509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (67, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p409 .nil)))) (by decide +kernel)
private theorem p10687838507 : Nat.Prime 10687838507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5417, 1), (986509, 1)]) (.cons p2 (.cons p5417 (.cons p986509 .nil))) (by decide +kernel)
private theorem row25844 : Covered 25844 25845 :=
  one (certified_pair (j:=25844) (d:=585) p10687837337 p10687838507 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p25733 : Nat.Prime 25733 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (919, 1)]) (.cons p2 (.cons p7 (.cons p919 .nil))) (by decide +kernel)
private theorem p65979413 : Nat.Prime 65979413 :=
  certified_prime (a:=2) (f:=[(2, 2), (641, 1), (25733, 1)]) (.cons p2 (.cons p641 (.cons p25733 .nil))) (by decide +kernel)
private theorem p10688664907 : Nat.Prime 10688664907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (65979413, 1)]) (.cons p2 (.cons p3 (.cons p65979413 .nil))) (by decide +kernel)
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p126703 : Nat.Prime 126703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7039, 1)]) (.cons p2 (.cons p3 (.cons p7039 .nil))) (by decide +kernel)
private theorem p10688665081 : Nat.Prime 10688665081 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (37, 1), (126703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 (.cons p126703 .nil)))))) (by decide +kernel)
private theorem row25845 : Covered 25845 25846 :=
  one (certified_pair (j:=25845) (d:=87) p10688664907 p10688665081 (by decide +kernel))
private theorem p581393 : Nat.Prime 581393 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (29, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p179 .nil)))) (by decide +kernel)
private theorem p10689491699 : Nat.Prime 10689491699 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (317, 1), (581393, 1)]) (.cons p2 (.cons p29 (.cons p317 (.cons p581393 .nil)))) (by decide +kernel)
private theorem p6911 : Nat.Prime 6911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p691 .nil))) (by decide +kernel)
private theorem p96671 : Nat.Prime 96671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1381, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1381 .nil)))) (by decide +kernel)
private theorem p10689492497 : Nat.Prime 10689492497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (6911, 1), (96671, 1)]) (.cons p2 (.cons p6911 (.cons p96671 .nil))) (by decide +kernel)
private theorem row25846 : Covered 25846 25847 :=
  one (certified_pair (j:=25846) (d:=399) p10689491699 p10689492497 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p845753 : Nat.Prime 845753 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (1489, 1)]) (.cons p2 (.cons p71 (.cons p1489 .nil))) (by decide +kernel)
private theorem p16915061 : Nat.Prime 16915061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (845753, 1)]) (.cons p2 (.cons p5 (.cons p845753 .nil))) (by decide +kernel)
private theorem p33830123 : Nat.Prime 33830123 :=
  certified_prime (a:=2) (f:=[(2, 1), (16915061, 1)]) (.cons p2 (.cons p16915061 .nil)) (by decide +kernel)
private theorem p67660247 : Nat.Prime 67660247 :=
  certified_prime (a:=5) (f:=[(2, 1), (33830123, 1)]) (.cons p2 (.cons p33830123 .nil)) (by decide +kernel)
private theorem p10690319027 : Nat.Prime 10690319027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (79, 1), (67660247, 1)]) (.cons p2 (.cons p79 (.cons p67660247 .nil))) (by decide +kernel)
private theorem p15233 : Nat.Prime 15233 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p30467 : Nat.Prime 30467 :=
  certified_prime (a:=2) (f:=[(2, 1), (15233, 1)]) (.cons p2 (.cons p15233 .nil)) (by decide +kernel)
private theorem p182803 : Nat.Prime 182803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (30467, 1)]) (.cons p2 (.cons p3 (.cons p30467 .nil))) (by decide +kernel)
private theorem p10690319441 : Nat.Prime 10690319441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (43, 1), (182803, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p182803 .nil))))) (by decide +kernel)
private theorem row25847 : Covered 25847 25848 :=
  one (certified_pair (j:=25847) (d:=207) p10690319027 p10690319441 (by decide +kernel))
private theorem p20047 : Nat.Prime 20047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p197984173 : Nat.Prime 197984173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (823, 1), (20047, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p20047 .nil)))) (by decide +kernel)
private theorem p10691145343 : Nat.Prime 10691145343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (197984173, 1)]) (.cons p2 (.cons p3 (.cons p197984173 .nil))) (by decide +kernel)
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p25455113 : Nat.Prime 25455113 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (37, 1), (3739, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p3739 .nil)))) (by decide +kernel)
private theorem p10691147461 : Nat.Prime 10691147461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (25455113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p25455113 .nil))))) (by decide +kernel)
private theorem row25848 : Covered 25848 25849 :=
  one (certified_pair (j:=25848) (d:=1059) p10691145343 p10691147461 (by decide +kernel))
private theorem p29569 : Nat.Prime 29569 :=
  certified_prime (a:=17) (f:=[(2, 7), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p180797 : Nat.Prime 180797 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p587 .nil)))) (by decide +kernel)
private theorem p10691972987 : Nat.Prime 10691972987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29569, 1), (180797, 1)]) (.cons p2 (.cons p29569 (.cons p180797 .nil))) (by decide +kernel)
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p38231 : Nat.Prime 38231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (3823, 1)]) (.cons p2 (.cons p5 (.cons p3823 .nil))) (by decide +kernel)
private theorem p76463 : Nat.Prime 76463 :=
  certified_prime (a:=5) (f:=[(2, 1), (38231, 1)]) (.cons p2 (.cons p38231 .nil)) (by decide +kernel)
private theorem p10691974217 : Nat.Prime 10691974217 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (227, 1), (76463, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p227 (.cons p76463 .nil))))) (by decide +kernel)
private theorem row25849 : Covered 25849 25850 :=
  one (certified_pair (j:=25849) (d:=615) p10691972987 p10691974217 (by decide +kernel))
private theorem p10831 : Nat.Prime 10831 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2469469 : Nat.Prime 2469469 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (10831, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p10831 .nil)))) (by decide +kernel)
private theorem p10692800771 : Nat.Prime 10692800771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (433, 1), (2469469, 1)]) (.cons p2 (.cons p5 (.cons p433 (.cons p2469469 .nil)))) (by decide +kernel)
private theorem p4913971 : Nat.Prime 4913971 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (37, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p10692800897 : Nat.Prime 10692800897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (17, 1), (4913971, 1)]) (.cons p2 (.cons p17 (.cons p4913971 .nil))) (by decide +kernel)
private theorem row25850 : Covered 25850 25851 :=
  one (certified_pair (j:=25850) (d:=63) p10692800771 p10692800897 (by decide +kernel))
private theorem p10693628059 : Nat.Prime 10693628059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (181, 1), (337, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p181 (.cons p337 (.cons p479 .nil)))))) (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p577909 : Nat.Prime 577909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5351, 1)]) (.cons p2 (.cons p3 (.cons p5351 .nil))) (by decide +kernel)
private theorem p10693628137 : Nat.Prime 10693628137 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (257, 1), (577909, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p577909 .nil)))) (by decide +kernel)
private theorem row25851 : Covered 25851 25852 :=
  one (certified_pair (j:=25851) (d:=39) p10693628059 p10693628137 (by decide +kernel))
private theorem p13613 : Nat.Prime 13613 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (83, 1)]) (.cons p2 (.cons p41 (.cons p83 .nil))) (by decide +kernel)
private theorem p392803 : Nat.Prime 392803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (3851, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3851 .nil)))) (by decide +kernel)
private theorem p10694454479 : Nat.Prime 10694454479 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (13613, 1), (392803, 1)]) (.cons p2 (.cons p13613 (.cons p392803 .nil))) (by decide +kernel)
private theorem p15914369 : Nat.Prime 15914369 :=
  certified_prime (a:=3) (f:=[(2, 7), (101, 1), (1231, 1)]) (.cons p2 (.cons p101 (.cons p1231 .nil))) (by decide +kernel)
private theorem p31828739 : Nat.Prime 31828739 :=
  certified_prime (a:=2) (f:=[(2, 1), (15914369, 1)]) (.cons p2 (.cons p15914369 .nil)) (by decide +kernel)
private theorem p2673614077 : Nat.Prime 2673614077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (31828739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31828739 .nil)))) (by decide +kernel)
private theorem p10694456309 : Nat.Prime 10694456309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2673614077, 1)]) (.cons p2 (.cons p2673614077 .nil)) (by decide +kernel)
private theorem row25852 : Covered 25852 25853 :=
  one (certified_pair (j:=25852) (d:=915) p10694454479 p10694456309 (by decide +kernel))
private theorem p10695282551 : Nat.Prime 10695282551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (41, 1), (443, 1), (11777, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p443 (.cons p11777 .nil))))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p363439 : Nat.Prime 363439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (61, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p331 .nil)))) (by decide +kernel)
private theorem p10695282893 : Nat.Prime 10695282893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (1051, 1), (363439, 1)]) (.cons p2 (.cons p7 (.cons p1051 (.cons p363439 .nil)))) (by decide +kernel)
private theorem row25853 : Covered 25853 25854 :=
  one (certified_pair (j:=25853) (d:=171) p10695282551 p10695282893 (by decide +kernel))
private theorem p6043 : Nat.Prime 6043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p10696110001 : Nat.Prime 10696110001 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 4), (59, 1), (6043, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p6043 .nil))))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p14543 : Nat.Prime 14543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (661, 1)]) (.cons p2 (.cons p11 (.cons p661 .nil))) (by decide +kernel)
private theorem p436291 : Nat.Prime 436291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (14543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14543 .nil)))) (by decide +kernel)
private theorem p1782685027 : Nat.Prime 1782685027 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (227, 1), (436291, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p436291 .nil)))) (by decide +kernel)
private theorem p10696110163 : Nat.Prime 10696110163 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1782685027, 1)]) (.cons p2 (.cons p3 (.cons p1782685027 .nil))) (by decide +kernel)
private theorem row25854 : Covered 25854 25855 :=
  one (certified_pair (j:=25854) (d:=81) p10696110001 p10696110163 (by decide +kernel))
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p558937 : Nat.Prime 558937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p10696936307 : Nat.Prime 10696936307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (1367, 1), (558937, 1)]) (.cons p2 (.cons p7 (.cons p1367 (.cons p558937 .nil)))) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p21713 : Nat.Prime 21713 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (59, 1)]) (.cons p2 (.cons p23 (.cons p59 .nil))) (by decide +kernel)
private theorem p43427 : Nat.Prime 43427 :=
  certified_prime (a:=2) (f:=[(2, 1), (21713, 1)]) (.cons p2 (.cons p21713 .nil)) (by decide +kernel)
private theorem p10696938641 : Nat.Prime 10696938641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (3079, 1), (43427, 1)]) (.cons p2 (.cons p5 (.cons p3079 (.cons p43427 .nil)))) (by decide +kernel)
private theorem row25855 : Covered 25855 25856 :=
  one (certified_pair (j:=25855) (d:=1167) p10696936307 p10696938641 (by decide +kernel))
private theorem p548153 : Nat.Prime 548153 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (6229, 1)]) (.cons p2 (.cons p11 (.cons p6229 .nil))) (by decide +kernel)
private theorem p1096307 : Nat.Prime 1096307 :=
  certified_prime (a:=2) (f:=[(2, 1), (548153, 1)]) (.cons p2 (.cons p548153 .nil)) (by decide +kernel)
private theorem p10697763707 : Nat.Prime 10697763707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (41, 1), (1096307, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p41 (.cons p1096307 .nil))))) (by decide +kernel)
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1337220761 : Nat.Prime 1337220761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (181, 1), (9721, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p181 (.cons p9721 .nil))))) (by decide +kernel)
private theorem p10697766089 : Nat.Prime 10697766089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1337220761, 1)]) (.cons p2 (.cons p1337220761 .nil)) (by decide +kernel)
private theorem row25856 : Covered 25856 25857 :=
  one (certified_pair (j:=25856) (d:=1191) p10697763707 p10697766089 (by decide +kernel))
private theorem p131371 : Nat.Prime 131371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p151 .nil))))) (by decide +kernel)
private theorem p10698591499 : Nat.Prime 10698591499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (277, 1), (131371, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 (.cons p131371 .nil))))) (by decide +kernel)
private theorem p89657 : Nat.Prime 89657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1601, 1)]) (.cons p2 (.cons p7 (.cons p1601 .nil))) (by decide +kernel)
private theorem p3944909 : Nat.Prime 3944909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89657, 1)]) (.cons p2 (.cons p11 (.cons p89657 .nil))) (by decide +kernel)
private theorem p10698593209 : Nat.Prime 10698593209 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (113, 1), (3944909, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p3944909 .nil)))) (by decide +kernel)
private theorem row25857 : Covered 25857 25858 :=
  one (certified_pair (j:=25857) (d:=855) p10698591499 p10698593209 (by decide +kernel))
private theorem p36894551 : Nat.Prime 36894551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (11, 1), (37, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p10699419791 : Nat.Prime 10699419791 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (36894551, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p36894551 .nil)))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p7798411 : Nat.Prime 7798411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (17, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1699 .nil))))) (by decide +kernel)
private theorem p10699419893 : Nat.Prime 10699419893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 3), (7798411, 1)]) (.cons p2 (.cons p7 (.cons p7798411 .nil))) (by decide +kernel)
private theorem row25858 : Covered 25858 25859 :=
  one (certified_pair (j:=25858) (d:=51) p10699419791 p10699419893 (by decide +kernel))
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p8423 : Nat.Prime 8423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1)]) (.cons p2 (.cons p4211 .nil)) (by decide +kernel)
private theorem p2189981 : Nat.Prime 2189981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (8423, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p8423 .nil)))) (by decide +kernel)
private theorem p10700247167 : Nat.Prime 10700247167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (349, 1), (2189981, 1)]) (.cons p2 (.cons p7 (.cons p349 (.cons p2189981 .nil)))) (by decide +kernel)
private theorem p15139 : Nat.Prime 15139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p4541701 : Nat.Prime 4541701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (15139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15139 .nil)))) (by decide +kernel)
private theorem p10700247557 : Nat.Prime 10700247557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (31, 1), (4541701, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p4541701 .nil)))) (by decide +kernel)
private theorem row25859 : Covered 25859 25860 :=
  one (certified_pair (j:=25859) (d:=195) p10700247167 p10700247557 (by decide +kernel))
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p10701074899 : Nat.Prime 10701074899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (23, 1), (1151, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p1151 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem p222939061 : Nat.Prime 222939061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1), (233, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p233 (.cons p431 .nil)))))) (by decide +kernel)
private theorem p10701074929 : Nat.Prime 10701074929 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (222939061, 1)]) (.cons p2 (.cons p3 (.cons p222939061 .nil))) (by decide +kernel)
private theorem row25860 : Covered 25860 25861 :=
  one (certified_pair (j:=25860) (d:=15) p10701074899 p10701074929 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p2131853 : Nat.Prime 2131853 :=
  certified_prime (a:=2) (f:=[(2, 2), (449, 1), (1187, 1)]) (.cons p2 (.cons p449 (.cons p1187 .nil))) (by decide +kernel)
private theorem p5350951031 : Nat.Prime 5350951031 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 1), (5, 1), (251, 1), (2131853, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p2131853 .nil)))) (by decide +kernel)
private theorem p10701902063 : Nat.Prime 10701902063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5350951031, 1)]) (.cons p2 (.cons p5350951031 .nil)) (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p45599 : Nat.Prime 45599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (3257, 1)]) (.cons p2 (.cons p7 (.cons p3257 .nil))) (by decide +kernel)
private theorem p382210819 : Nat.Prime 382210819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (127, 1), (45599, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p127 (.cons p45599 .nil))))) (by decide +kernel)
private theorem p10701902933 : Nat.Prime 10701902933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (382210819, 1)]) (.cons p2 (.cons p7 (.cons p382210819 .nil))) (by decide +kernel)
private theorem row25861 : Covered 25861 25862 :=
  one (certified_pair (j:=25861) (d:=435) p10701902063 p10701902933 (by decide +kernel))
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p668920561 : Nat.Prime 668920561 :=
  certified_prime (a:=41) (f:=[(2, 4), (3, 1), (5, 1), (7, 2), (11, 1), (5171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p5171 .nil)))))) (by decide +kernel)
private theorem p10702728977 : Nat.Prime 10702728977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (668920561, 1)]) (.cons p2 (.cons p668920561 .nil)) (by decide +kernel)
private theorem p12973 : Nat.Prime 12973 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1712437 : Nat.Prime 1712437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (12973, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p12973 .nil)))) (by decide +kernel)
private theorem p10702731251 : Nat.Prime 10702731251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 5), (1712437, 1)]) (.cons p2 (.cons p5 (.cons p1712437 .nil))) (by decide +kernel)
private theorem row25862 : Covered 25862 25863 :=
  one (certified_pair (j:=25862) (d:=1137) p10702728977 p10702731251 (by decide +kernel))
private theorem p55343 : Nat.Prime 55343 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p67 .nil)))) (by decide +kernel)
private theorem p10703557573 : Nat.Prime 10703557573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (227, 1), (55343, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p227 (.cons p55343 .nil))))) (by decide +kernel)
private theorem p1928569 : Nat.Prime 1928569 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (107, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p751 .nil)))) (by decide +kernel)
private theorem p10703557951 : Nat.Prime 10703557951 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (37, 1), (1928569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p1928569 .nil))))) (by decide +kernel)
private theorem row25863 : Covered 25863 25864 :=
  one (certified_pair (j:=25863) (d:=189) p10703557573 p10703557951 (by decide +kernel))
private theorem p50492381 : Nat.Prime 50492381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (97, 1), (1531, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p97 (.cons p1531 .nil))))) (by decide +kernel)
private theorem p10704384773 : Nat.Prime 10704384773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53, 1), (50492381, 1)]) (.cons p2 (.cons p53 (.cons p50492381 .nil))) (by decide +kernel)
private theorem p97312601 : Nat.Prime 97312601 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 2), (7, 1), (11, 1), (71, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p71 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p10704386111 : Nat.Prime 10704386111 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (97312601, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97312601 .nil)))) (by decide +kernel)
private theorem row25864 : Covered 25864 25865 :=
  one (certified_pair (j:=25864) (d:=669) p10704384773 p10704386111 (by decide +kernel))
private theorem p82347787 : Nat.Prime 82347787 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (19, 1), (83, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 (.cons p967 .nil))))) (by decide +kernel)
private theorem p10705212311 : Nat.Prime 10705212311 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (13, 1), (82347787, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p82347787 .nil)))) (by decide +kernel)
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p19597 : Nat.Prime 19597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10705213997 : Nat.Prime 10705213997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (3691, 1), (19597, 1)]) (.cons p2 (.cons p37 (.cons p3691 (.cons p19597 .nil)))) (by decide +kernel)
private theorem row25865 : Covered 25865 25866 :=
  one (certified_pair (j:=25865) (d:=843) p10705212311 p10705213997 (by decide +kernel))
private theorem p73009 : Nat.Prime 73009 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p9491171 : Nat.Prime 9491171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (73009, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73009 .nil)))) (by decide +kernel)
private theorem p10706040889 : Nat.Prime 10706040889 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (47, 1), (9491171, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p9491171 .nil)))) (by decide +kernel)
private theorem p598571 : Nat.Prime 598571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p503 .nil))))) (by decide +kernel)
private theorem p10706040907 : Nat.Prime 10706040907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (271, 1), (598571, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p271 (.cons p598571 .nil))))) (by decide +kernel)
private theorem row25866 : Covered 25866 25867 :=
  one (certified_pair (j:=25866) (d:=9) p10706040889 p10706040907 (by decide +kernel))
private theorem p8779 : Nat.Prime 8779 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p10706868401 : Nat.Prime 10706868401 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (5, 2), (3049, 1), (8779, 1)]) (.cons p2 (.cons p5 (.cons p3049 (.cons p8779 .nil)))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p45953 : Nat.Prime 45953 :=
  certified_prime (a:=3) (f:=[(2, 7), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p2849087 : Nat.Prime 2849087 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (45953, 1)]) (.cons p2 (.cons p31 (.cons p45953 .nil))) (by decide +kernel)
private theorem p10706868947 : Nat.Prime 10706868947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1879, 1), (2849087, 1)]) (.cons p2 (.cons p1879 (.cons p2849087 .nil))) (by decide +kernel)
private theorem row25867 : Covered 25867 25868 :=
  one (certified_pair (j:=25867) (d:=273) p10706868401 p10706868947 (by decide +kernel))
private theorem p7177 : Nat.Prime 7177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p745973 : Nat.Prime 745973 :=
  certified_prime (a:=2) (f:=[(2, 2), (251, 1), (743, 1)]) (.cons p2 (.cons p251 (.cons p743 .nil))) (by decide +kernel)
private theorem p10707696443 : Nat.Prime 10707696443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7177, 1), (745973, 1)]) (.cons p2 (.cons p7177 (.cons p745973 .nil))) (by decide +kernel)
private theorem p8623 : Nat.Prime 8623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p267692413 : Nat.Prime 267692413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (199, 1), (8623, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p199 (.cons p8623 .nil))))) (by decide +kernel)
private theorem p10707696521 : Nat.Prime 10707696521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (267692413, 1)]) (.cons p2 (.cons p5 (.cons p267692413 .nil))) (by decide +kernel)
private theorem row25868 : Covered 25868 25869 :=
  one (certified_pair (j:=25868) (d:=39) p10707696443 p10707696521 (by decide +kernel))
private theorem p12059149 : Nat.Prime 12059149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (227, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p227 (.cons p233 .nil))))) (by decide +kernel)
private theorem p10708524313 : Nat.Prime 10708524313 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (12059149, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p12059149 .nil)))) (by decide +kernel)
private theorem p81199 : Nat.Prime 81199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p347 .nil)))) (by decide +kernel)
private theorem p50992973 : Nat.Prime 50992973 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (81199, 1)]) (.cons p2 (.cons p157 (.cons p81199 .nil))) (by decide +kernel)
private theorem p10708524331 : Nat.Prime 10708524331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (50992973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p50992973 .nil))))) (by decide +kernel)
private theorem row25869 : Covered 25869 25870 :=
  one (certified_pair (j:=25869) (d:=9) p10708524313 p10708524331 (by decide +kernel))
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p9629 : Nat.Prime 9629 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (83, 1)]) (.cons p2 (.cons p29 (.cons p83 .nil))) (by decide +kernel)
private theorem p19259 : Nat.Prime 19259 :=
  certified_prime (a:=2) (f:=[(2, 1), (9629, 1)]) (.cons p2 (.cons p9629 .nil)) (by decide +kernel)
private theorem p10709352131 : Nat.Prime 10709352131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (3271, 1), (19259, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p3271 (.cons p19259 .nil))))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p10709352257 : Nat.Prime 10709352257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (31, 1), (773, 1), (6983, 1)]) (.cons p2 (.cons p31 (.cons p773 (.cons p6983 .nil)))) (by decide +kernel)
private theorem row25870 : Covered 25870 25871 :=
  one (certified_pair (j:=25870) (d:=63) p10709352131 p10709352257 (by decide +kernel))
private theorem p62501 : Nat.Prime 62501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 6)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1250021 : Nat.Prime 1250021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (62501, 1)]) (.cons p2 (.cons p5 (.cons p62501 .nil))) (by decide +kernel)
private theorem p2677544983 : Nat.Prime 2677544983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (1250021, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p1250021 .nil))))) (by decide +kernel)
private theorem p10710179933 : Nat.Prime 10710179933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2677544983, 1)]) (.cons p2 (.cons p2677544983 .nil)) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p10710180263 : Nat.Prime 10710180263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (241, 1), (353, 1), (3313, 1)]) (.cons p2 (.cons p19 (.cons p241 (.cons p353 (.cons p3313 .nil))))) (by decide +kernel)
private theorem row25871 : Covered 25871 25872 :=
  one (certified_pair (j:=25871) (d:=165) p10710179933 p10710180263 (by decide +kernel))
private theorem p15919 : Nat.Prime 15919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 .nil)))) (by decide +kernel)
private theorem p159191 : Nat.Prime 159191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (15919, 1)]) (.cons p2 (.cons p5 (.cons p15919 .nil))) (by decide +kernel)
private theorem p20058067 : Nat.Prime 20058067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (159191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p159191 .nil)))) (by decide +kernel)
private theorem p10711007779 : Nat.Prime 10711007779 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (20058067, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p20058067 .nil)))) (by decide +kernel)
private theorem p16319 : Nat.Prime 16319 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (199, 1)]) (.cons p2 (.cons p41 (.cons p199 .nil))) (by decide +kernel)
private theorem p10711008289 : Nat.Prime 10711008289 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (3, 2), (43, 1), (53, 1), (16319, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p53 (.cons p16319 .nil))))) (by decide +kernel)
private theorem row25872 : Covered 25872 25873 :=
  one (certified_pair (j:=25872) (d:=255) p10711007779 p10711008289 (by decide +kernel))
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10711835423 : Nat.Prime 10711835423 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (17, 1), (277, 1), (379, 1), (3001, 1)]) (.cons p2 (.cons p17 (.cons p277 (.cons p379 (.cons p3001 .nil))))) (by decide +kernel)
private theorem p427789 : Nat.Prime 427789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (17, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p233 .nil)))) (by decide +kernel)
private theorem p535591829 : Nat.Prime 535591829 :=
  certified_prime (a:=2) (f:=[(2, 2), (313, 1), (427789, 1)]) (.cons p2 (.cons p313 (.cons p427789 .nil))) (by decide +kernel)
private theorem p10711836581 : Nat.Prime 10711836581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (535591829, 1)]) (.cons p2 (.cons p5 (.cons p535591829 .nil))) (by decide +kernel)
private theorem row25873 : Covered 25873 25874 :=
  one (certified_pair (j:=25873) (d:=579) p10711835423 p10711836581 (by decide +kernel))
private theorem p9817 : Nat.Prime 9817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p272809 : Nat.Prime 272809 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (421, 1)]) (.cons p2 (.cons p3 (.cons p421 .nil))) (by decide +kernel)
private theorem p10712663813 : Nat.Prime 10712663813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (9817, 1), (272809, 1)]) (.cons p2 (.cons p9817 (.cons p272809 .nil))) (by decide +kernel)
private theorem p5918599 : Nat.Prime 5918599 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (7, 1), (107, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p439 .nil))))) (by decide +kernel)
private theorem p10712664191 : Nat.Prime 10712664191 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (181, 1), (5918599, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p5918599 .nil)))) (by decide +kernel)
private theorem row25874 : Covered 25874 25875 :=
  one (certified_pair (j:=25874) (d:=189) p10712663813 p10712664191 (by decide +kernel))
private theorem p7877 : Nat.Prime 7877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p179 .nil))) (by decide +kernel)
private theorem p10713491947 : Nat.Prime 10713491947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (89, 1), (283, 1), (7877, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p283 (.cons p7877 .nil))))) (by decide +kernel)
private theorem p5647 : Nat.Prime 5647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p2879971 : Nat.Prime 2879971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (5647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p5647 .nil))))) (by decide +kernel)
private theorem p10713492121 : Nat.Prime 10713492121 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (2879971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p2879971 .nil))))) (by decide +kernel)
private theorem row25875 : Covered 25875 25876 :=
  one (certified_pair (j:=25875) (d:=87) p10713491947 p10713492121 (by decide +kernel))
private theorem p10714319639 : Nat.Prime 10714319639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (229, 1), (587, 1), (3623, 1)]) (.cons p2 (.cons p11 (.cons p229 (.cons p587 (.cons p3623 .nil))))) (by decide +kernel)
private theorem p3624601 : Nat.Prime 3624601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p863 .nil))))) (by decide +kernel)
private theorem p10714320557 : Nat.Prime 10714320557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (739, 1), (3624601, 1)]) (.cons p2 (.cons p739 (.cons p3624601 .nil))) (by decide +kernel)
private theorem row25876 : Covered 25876 25877 :=
  one (certified_pair (j:=25876) (d:=459) p10714319639 p10714320557 (by decide +kernel))
private theorem p17394721 : Nat.Prime 17394721 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (31, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p382683863 : Nat.Prime 382683863 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17394721, 1)]) (.cons p2 (.cons p11 (.cons p17394721 .nil))) (by decide +kernel)
private theorem p5357574083 : Nat.Prime 5357574083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (382683863, 1)]) (.cons p2 (.cons p7 (.cons p382683863 .nil))) (by decide +kernel)
private theorem p10715148167 : Nat.Prime 10715148167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5357574083, 1)]) (.cons p2 (.cons p5357574083 .nil)) (by decide +kernel)
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p76536773 : Nat.Prime 76536773 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (233, 1), (6317, 1)]) (.cons p2 (.cons p13 (.cons p233 (.cons p6317 .nil)))) (by decide +kernel)
private theorem p10715148221 : Nat.Prime 10715148221 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (76536773, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p76536773 .nil)))) (by decide +kernel)
private theorem row25877 : Covered 25877 25878 :=
  one (certified_pair (j:=25877) (d:=27) p10715148167 p10715148221 (by decide +kernel))
private theorem p2522593 : Nat.Prime 2522593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (19, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p461 .nil)))) (by decide +kernel)
private theorem p10090373 : Nat.Prime 10090373 :=
  certified_prime (a:=2) (f:=[(2, 2), (2522593, 1)]) (.cons p2 (.cons p2522593 .nil)) (by decide +kernel)
private theorem p10715976127 : Nat.Prime 10715976127 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (59, 1), (10090373, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p10090373 .nil)))) (by decide +kernel)
private theorem p100213 : Nat.Prime 100213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p10715976517 : Nat.Prime 10715976517 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (67, 1), (100213, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p67 (.cons p100213 .nil)))))) (by decide +kernel)
private theorem row25878 : Covered 25878 25879 :=
  one (certified_pair (j:=25878) (d:=195) p10715976127 p10715976517 (by decide +kernel))
private theorem p18313 : Nat.Prime 18313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p292601 : Nat.Prime 292601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p10716804227 : Nat.Prime 10716804227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (18313, 1), (292601, 1)]) (.cons p2 (.cons p18313 (.cons p292601 .nil))) (by decide +kernel)
private theorem p10716804737 : Nat.Prime 10716804737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (11, 1), (23, 1), (149, 1), (2221, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p149 (.cons p2221 .nil))))) (by decide +kernel)
private theorem row25879 : Covered 25879 25880 :=
  one (certified_pair (j:=25879) (d:=255) p10716804227 p10716804737 (by decide +kernel))
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p10709 : Nat.Prime 10709 :=
  certified_prime (a:=2) (f:=[(2, 2), (2677, 1)]) (.cons p2 (.cons p2677 .nil)) (by decide +kernel)
private theorem p21419 : Nat.Prime 21419 :=
  certified_prime (a:=2) (f:=[(2, 1), (10709, 1)]) (.cons p2 (.cons p10709 .nil)) (by decide +kernel)
private theorem p42839 : Nat.Prime 42839 :=
  certified_prime (a:=11) (f:=[(2, 1), (21419, 1)]) (.cons p2 (.cons p21419 .nil)) (by decide +kernel)
private theorem p10717632377 : Nat.Prime 10717632377 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (11, 1), (2843, 1), (42839, 1)]) (.cons p2 (.cons p11 (.cons p2843 (.cons p42839 .nil)))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p25183 : Nat.Prime 25183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p10717632971 : Nat.Prime 10717632971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (53, 1), (73, 1), (25183, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p73 (.cons p25183 .nil)))))) (by decide +kernel)
private theorem row25880 : Covered 25880 25881 :=
  one (certified_pair (j:=25880) (d:=297) p10717632377 p10717632971 (by decide +kernel))
private theorem p10150057 : Nat.Prime 10150057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 3), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p40600229 : Nat.Prime 40600229 :=
  certified_prime (a:=2) (f:=[(2, 2), (10150057, 1)]) (.cons p2 (.cons p10150057 .nil)) (by decide +kernel)
private theorem p10718460457 : Nat.Prime 10718460457 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (40600229, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p40600229 .nil)))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p24953 : Nat.Prime 24953 :=
  certified_prime (a:=3) (f:=[(2, 3), (3119, 1)]) (.cons p2 (.cons p3119 .nil)) (by decide +kernel)
private theorem p10718461339 : Nat.Prime 10718461339 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (5507, 1), (24953, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5507 (.cons p24953 .nil))))) (by decide +kernel)
private theorem row25881 : Covered 25881 25882 :=
  one (certified_pair (j:=25881) (d:=441) p10718460457 p10718461339 (by decide +kernel))
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p1243537 : Nat.Prime 1243537 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (3701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3701 .nil)))) (by decide +kernel)
private theorem p10719288941 : Nat.Prime 10719288941 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (431, 1), (1243537, 1)]) (.cons p2 (.cons p5 (.cons p431 (.cons p1243537 .nil)))) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p280639 : Nat.Prime 280639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5197, 1)]) (.cons p2 (.cons p3 (.cons p5197 .nil))) (by decide +kernel)
private theorem p5051503 : Nat.Prime 5051503 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (280639, 1)]) (.cons p2 (.cons p3 (.cons p280639 .nil))) (by decide +kernel)
private theorem p10719289367 : Nat.Prime 10719289367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1061, 1), (5051503, 1)]) (.cons p2 (.cons p1061 (.cons p5051503 .nil))) (by decide +kernel)
private theorem row25882 : Covered 25882 25883 :=
  one (certified_pair (j:=25882) (d:=213) p10719288941 p10719289367 (by decide +kernel))
private theorem p521153 : Nat.Prime 521153 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (479, 1)]) (.cons p2 (.cons p17 (.cons p479 .nil))) (by decide +kernel)
private theorem p10720117211 : Nat.Prime 10720117211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (17, 1), (521153, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p521153 .nil))))) (by decide +kernel)
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p14449 : Nat.Prime 14449 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10720117673 : Nat.Prime 10720117673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (8431, 1), (14449, 1)]) (.cons p2 (.cons p11 (.cons p8431 (.cons p14449 .nil)))) (by decide +kernel)
private theorem row25883 : Covered 25883 25884 :=
  one (certified_pair (j:=25883) (d:=231) p10720117211 p10720117673 (by decide +kernel))
private theorem p8627 : Nat.Prime 8627 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p19 (.cons p227 .nil))) (by decide +kernel)
private theorem p10720945441 : Nat.Prime 10720945441 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (863, 1), (8627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p863 (.cons p8627 .nil))))) (by decide +kernel)
private theorem p3315073 : Nat.Prime 3315073 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (89, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p97 .nil)))) (by decide +kernel)
private theorem p10720946083 : Nat.Prime 10720946083 :=
  certified_prime_with_fuel (fuel:=34) (a:=30) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (3315073, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p3315073 .nil))))) (by decide +kernel)
private theorem row25884 : Covered 25884 25885 :=
  one (certified_pair (j:=25884) (d:=321) p10720945441 p10720946083 (by decide +kernel))
private theorem p10721774057 : Nat.Prime 10721774057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (59, 1), (823, 1), (3943, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p823 (.cons p3943 .nil))))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p17839 : Nat.Prime 17839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (991, 1)]) (.cons p2 (.cons p3 (.cons p991 .nil))) (by decide +kernel)
private theorem p60103 : Nat.Prime 60103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p10721774171 : Nat.Prime 10721774171 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (17839, 1), (60103, 1)]) (.cons p2 (.cons p5 (.cons p17839 (.cons p60103 .nil)))) (by decide +kernel)
private theorem row25885 : Covered 25885 25886 :=
  one (certified_pair (j:=25885) (d:=57) p10721774057 p10721774171 (by decide +kernel))
private theorem p20143 : Nat.Prime 20143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p10722602333 : Nat.Prime 10722602333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (353, 1), (20143, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p353 (.cons p20143 .nil))))) (by decide +kernel)
private theorem p31223 : Nat.Prime 31223 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (233, 1)]) (.cons p2 (.cons p67 (.cons p233 .nil))) (by decide +kernel)
private theorem p5361301331 : Nat.Prime 5361301331 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (223, 1), (31223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p223 (.cons p31223 .nil)))))) (by decide +kernel)
private theorem p10722602663 : Nat.Prime 10722602663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5361301331, 1)]) (.cons p2 (.cons p5361301331 .nil)) (by decide +kernel)
private theorem row25886 : Covered 25886 25887 :=
  one (certified_pair (j:=25886) (d:=165) p10722602333 p10722602663 (by decide +kernel))
private theorem p6661 : Nat.Prime 6661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p146543 : Nat.Prime 146543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (6661, 1)]) (.cons p2 (.cons p11 (.cons p6661 .nil))) (by decide +kernel)
private theorem p10723430569 : Nat.Prime 10723430569 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (3049, 1), (146543, 1)]) (.cons p2 (.cons p3 (.cons p3049 (.cons p146543 .nil)))) (by decide +kernel)
private theorem p21149 : Nat.Prime 21149 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (311, 1)]) (.cons p2 (.cons p17 (.cons p311 .nil))) (by decide +kernel)
private theorem p10723431259 : Nat.Prime 10723431259 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (1657, 1), (21149, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1657 (.cons p21149 .nil))))) (by decide +kernel)
private theorem row25887 : Covered 25887 25888 :=
  one (certified_pair (j:=25887) (d:=345) p10723430569 p10723431259 (by decide +kernel))
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p164291 : Nat.Prime 164291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2347, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p10724259317 : Nat.Prime 10724259317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (16319, 1), (164291, 1)]) (.cons p2 (.cons p16319 (.cons p164291 .nil))) (by decide +kernel)
private theorem p75041 : Nat.Prime 75041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p766018529 : Nat.Prime 766018529 :=
  certified_prime (a:=6) (f:=[(2, 5), (11, 1), (29, 1), (75041, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p75041 .nil)))) (by decide +kernel)
private theorem p10724259407 : Nat.Prime 10724259407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (766018529, 1)]) (.cons p2 (.cons p7 (.cons p766018529 .nil))) (by decide +kernel)
private theorem row25888 : Covered 25888 25889 :=
  one (certified_pair (j:=25888) (d:=45) p10724259317 p10724259407 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p78860939 : Nat.Prime 78860939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (463, 1), (6551, 1)]) (.cons p2 (.cons p13 (.cons p463 (.cons p6551 .nil)))) (by decide +kernel)
private theorem p5362543853 : Nat.Prime 5362543853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (78860939, 1)]) (.cons p2 (.cons p17 (.cons p78860939 .nil))) (by decide +kernel)
private theorem p10725087707 : Nat.Prime 10725087707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5362543853, 1)]) (.cons p2 (.cons p5362543853 .nil)) (by decide +kernel)
private theorem p78860941 : Nat.Prime 78860941 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (863, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p863 (.cons p1523 .nil))))) (by decide +kernel)
private theorem p10725087977 : Nat.Prime 10725087977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (78860941, 1)]) (.cons p2 (.cons p17 (.cons p78860941 .nil))) (by decide +kernel)
private theorem row25889 : Covered 25889 25890 :=
  one (certified_pair (j:=25889) (d:=135) p10725087707 p10725087977 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p119176847 : Nat.Prime 119176847 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (1483, 1), (1747, 1)]) (.cons p2 (.cons p23 (.cons p1483 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p10725916231 : Nat.Prime 10725916231 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (119176847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p119176847 .nil)))) (by decide +kernel)
private theorem p81256943 : Nat.Prime 81256943 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1), (23857, 1)]) (.cons p2 (.cons p13 (.cons p131 (.cons p23857 .nil)))) (by decide +kernel)
private theorem p10725916477 : Nat.Prime 10725916477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (81256943, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p81256943 .nil)))) (by decide +kernel)
private theorem row25890 : Covered 25890 25891 :=
  one (certified_pair (j:=25890) (d:=123) p10725916231 p10725916477 (by decide +kernel))
private theorem p418751 : Nat.Prime 418751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 5), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p837503 : Nat.Prime 837503 :=
  certified_prime (a:=5) (f:=[(2, 1), (418751, 1)]) (.cons p2 (.cons p418751 .nil)) (by decide +kernel)
private theorem p1675007 : Nat.Prime 1675007 :=
  certified_prime (a:=5) (f:=[(2, 1), (837503, 1)]) (.cons p2 (.cons p837503 .nil)) (by decide +kernel)
private theorem p10726744829 : Nat.Prime 10726744829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1601, 1), (1675007, 1)]) (.cons p2 (.cons p1601 (.cons p1675007 .nil))) (by decide +kernel)
private theorem p10726744967 : Nat.Prime 10726744967 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (41, 1), (607, 1), (1811, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p41 (.cons p607 (.cons p1811 .nil)))))) (by decide +kernel)
private theorem row25891 : Covered 25891 25892 :=
  one (certified_pair (j:=25891) (d:=69) p10726744829 p10726744967 (by decide +kernel))
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 :=
  certified_prime (a:=11) (f:=[(2, 1), (3359, 1)]) (.cons p2 (.cons p3359 .nil)) (by decide +kernel)
private theorem p604711 : Nat.Prime 604711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (6719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6719 .nil)))) (by decide +kernel)
private theorem p10727573141 : Nat.Prime 10727573141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (887, 1), (604711, 1)]) (.cons p2 (.cons p5 (.cons p887 (.cons p604711 .nil)))) (by decide +kernel)
private theorem p93493 : Nat.Prime 93493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p10727573807 : Nat.Prime 10727573807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (103, 1), (557, 1), (93493, 1)]) (.cons p2 (.cons p103 (.cons p557 (.cons p93493 .nil)))) (by decide +kernel)
private theorem row25892 : Covered 25892 25893 :=
  one (certified_pair (j:=25892) (d:=333) p10727573141 p10727573807 (by decide +kernel))
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p42089 : Nat.Prime 42089 :=
  certified_prime (a:=3) (f:=[(2, 3), (5261, 1)]) (.cons p2 (.cons p5261 .nil)) (by decide +kernel)
private theorem p10728401923 : Nat.Prime 10728401923 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (17, 2), (42089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p42089 .nil))))) (by decide +kernel)
private theorem p141461 : Nat.Prime 141461 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (11, 1), (643, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p643 .nil)))) (by decide +kernel)
private theorem p10728402241 : Nat.Prime 10728402241 :=
  certified_prime_with_fuel (fuel:=34) (a:=33) (f:=[(2, 6), (3, 1), (5, 1), (79, 1), (141461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p141461 .nil))))) (by decide +kernel)
private theorem row25893 : Covered 25893 25894 :=
  one (certified_pair (j:=25893) (d:=159) p10728401923 p10728402241 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p10631 : Nat.Prime 10631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p1063 .nil))) (by decide +kernel)
private theorem p46648829 : Nat.Prime 46648829 :=
  certified_prime (a:=2) (f:=[(2, 2), (1097, 1), (10631, 1)]) (.cons p2 (.cons p1097 (.cons p10631 .nil))) (by decide +kernel)
private theorem p10729230671 : Nat.Prime 10729230671 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (46648829, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p46648829 .nil)))) (by decide +kernel)
private theorem p2826457 : Nat.Prime 2826457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 (.cons p131 .nil))))) (by decide +kernel)
private theorem p10729230773 : Nat.Prime 10729230773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (73, 1), (2826457, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p2826457 .nil)))) (by decide +kernel)
private theorem row25894 : Covered 25894 25895 :=
  one (certified_pair (j:=25894) (d:=51) p10729230671 p10729230773 (by decide +kernel))
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p103173647 : Nat.Prime 103173647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (281, 1), (10799, 1)]) (.cons p2 (.cons p17 (.cons p281 (.cons p10799 .nil)))) (by decide +kernel)
private theorem p10730059289 : Nat.Prime 10730059289 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (103173647, 1)]) (.cons p2 (.cons p13 (.cons p103173647 .nil))) (by decide +kernel)
private theorem p11717 : Nat.Prime 11717 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (101, 1)]) (.cons p2 (.cons p29 (.cons p101 .nil))) (by decide +kernel)
private theorem p1851287 : Nat.Prime 1851287 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (11717, 1)]) (.cons p2 (.cons p79 (.cons p11717 .nil))) (by decide +kernel)
private theorem p233262163 : Nat.Prime 233262163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (1851287, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1851287 .nil)))) (by decide +kernel)
private theorem p10730059499 : Nat.Prime 10730059499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (233262163, 1)]) (.cons p2 (.cons p23 (.cons p233262163 .nil))) (by decide +kernel)
private theorem row25895 : Covered 25895 25896 :=
  one (certified_pair (j:=25895) (d:=105) p10730059289 p10730059499 (by decide +kernel))
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p599759 : Nat.Prime 599759 :=
  certified_prime (a:=19) (f:=[(2, 1), (83, 1), (3613, 1)]) (.cons p2 (.cons p83 (.cons p3613 .nil))) (by decide +kernel)
private theorem p10730888029 : Nat.Prime 10730888029 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (71, 1), (599759, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p599759 .nil))))) (by decide +kernel)
private theorem p1397251 : Nat.Prime 1397251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p22356017 : Nat.Prime 22356017 :=
  certified_prime (a:=3) (f:=[(2, 4), (1397251, 1)]) (.cons p2 (.cons p1397251 .nil)) (by decide +kernel)
private theorem p1788481361 : Nat.Prime 1788481361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (22356017, 1)]) (.cons p2 (.cons p5 (.cons p22356017 .nil))) (by decide +kernel)
private theorem p10730888167 : Nat.Prime 10730888167 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1788481361, 1)]) (.cons p2 (.cons p3 (.cons p1788481361 .nil))) (by decide +kernel)
private theorem row25896 : Covered 25896 25897 :=
  one (certified_pair (j:=25896) (d:=69) p10730888029 p10730888167 (by decide +kernel))
private theorem p4903 : Nat.Prime 4903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p372629 : Nat.Prime 372629 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (4903, 1)]) (.cons p2 (.cons p19 (.cons p4903 .nil))) (by decide +kernel)
private theorem p18631451 : Nat.Prime 18631451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (372629, 1)]) (.cons p2 (.cons p5 (.cons p372629 .nil))) (by decide +kernel)
private theorem p223577413 : Nat.Prime 223577413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (18631451, 1)]) (.cons p2 (.cons p3 (.cons p18631451 .nil))) (by decide +kernel)
private theorem p2682928957 : Nat.Prime 2682928957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223577413, 1)]) (.cons p2 (.cons p3 (.cons p223577413 .nil))) (by decide +kernel)
private theorem p10731715829 : Nat.Prime 10731715829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2682928957, 1)]) (.cons p2 (.cons p2682928957 .nil)) (by decide +kernel)
private theorem p10358801 : Nat.Prime 10358801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (19, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p47 .nil))))) (by decide +kernel)
private theorem p5365858919 : Nat.Prime 5365858919 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (10358801, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p10358801 .nil)))) (by decide +kernel)
private theorem p10731717839 : Nat.Prime 10731717839 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5365858919, 1)]) (.cons p2 (.cons p5365858919 .nil)) (by decide +kernel)
private theorem row25897 : Covered 25897 25898 :=
  one (certified_pair (j:=25897) (d:=1005) p10731715829 p10731717839 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p7873 : Nat.Prime 7873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p1212443 : Nat.Prime 1212443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (7873, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p7873 .nil)))) (by decide +kernel)
private theorem p10732545437 : Nat.Prime 10732545437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2213, 1), (1212443, 1)]) (.cons p2 (.cons p2213 (.cons p1212443 .nil))) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p10732545767 : Nat.Prime 10732545767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (643, 1), (2707, 1), (3083, 1)]) (.cons p2 (.cons p643 (.cons p2707 (.cons p3083 .nil)))) (by decide +kernel)
private theorem row25898 : Covered 25898 25899 :=
  one (certified_pair (j:=25898) (d:=165) p10732545437 p10732545767 (by decide +kernel))
private theorem p894447793 : Nat.Prime 894447793 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (7, 1), (17, 1), (127, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p127 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p10733373517 : Nat.Prime 10733373517 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 2), (3, 1), (894447793, 1)]) (.cons p2 (.cons p3 (.cons p894447793 .nil))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p10733375287 : Nat.Prime 10733375287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 4), (113, 1), (457, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p457 (.cons p1283 .nil))))) (by decide +kernel)
private theorem row25899 : Covered 25899 25900 :=
  one (certified_pair (j:=25899) (d:=885) p10733373517 p10733375287 (by decide +kernel))
private theorem p290821 : Nat.Prime 290821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p131 .nil))))) (by decide +kernel)
private theorem p10734203111 : Nat.Prime 10734203111 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (3691, 1), (290821, 1)]) (.cons p2 (.cons p5 (.cons p3691 (.cons p290821 .nil)))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p197117 : Nat.Prime 197117 :=
  certified_prime (a:=2) (f:=[(2, 2), (49279, 1)]) (.cons p2 (.cons p49279 .nil)) (by decide +kernel)
private theorem p2683550839 : Nat.Prime 2683550839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2269, 1), (197117, 1)]) (.cons p2 (.cons p3 (.cons p2269 (.cons p197117 .nil)))) (by decide +kernel)
private theorem p10734203357 : Nat.Prime 10734203357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2683550839, 1)]) (.cons p2 (.cons p2683550839 .nil)) (by decide +kernel)
private theorem row25900 : Covered 25900 25901 :=
  one (certified_pair (j:=25900) (d:=123) p10734203111 p10734203357 (by decide +kernel))
private theorem p8770451 : Nat.Prime 8770451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (103, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p103 (.cons p131 .nil))))) (by decide +kernel)
private theorem p315736237 : Nat.Prime 315736237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (8770451, 1)]) (.cons p2 (.cons p3 (.cons p8770451 .nil))) (by decide +kernel)
private theorem p10735032059 : Nat.Prime 10735032059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (315736237, 1)]) (.cons p2 (.cons p17 (.cons p315736237 .nil))) (by decide +kernel)
private theorem p20959 : Nat.Prime 20959 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p499 .nil)))) (by decide +kernel)
private theorem p1341879017 : Nat.Prime 1341879017 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (151, 1), (20959, 1)]) (.cons p2 (.cons p53 (.cons p151 (.cons p20959 .nil)))) (by decide +kernel)
private theorem p10735032137 : Nat.Prime 10735032137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1341879017, 1)]) (.cons p2 (.cons p1341879017 .nil)) (by decide +kernel)
private theorem row25901 : Covered 25901 25902 :=
  one (certified_pair (j:=25901) (d:=39) p10735032059 p10735032137 (by decide +kernel))
private theorem p18834841 : Nat.Prime 18834841 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (113, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p463 .nil))))) (by decide +kernel)
private theorem p10735859371 : Nat.Prime 10735859371 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (18834841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p18834841 .nil))))) (by decide +kernel)
private theorem p213623 : Nat.Prime 213623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (61, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p103 .nil)))) (by decide +kernel)
private theorem p427247 : Nat.Prime 427247 :=
  certified_prime (a:=5) (f:=[(2, 1), (213623, 1)]) (.cons p2 (.cons p213623 .nil)) (by decide +kernel)
private theorem p10735862617 : Nat.Prime 10735862617 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (349, 1), (427247, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p427247 .nil)))) (by decide +kernel)
private theorem row25902 : Covered 25902 25903 :=
  one (certified_pair (j:=25902) (d:=1623) p10735859371 p10735862617 (by decide +kernel))
private theorem p16249 : Nat.Prime 16249 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p16519 : Nat.Prime 16519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p10736689241 : Nat.Prime 10736689241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (16249, 1), (16519, 1)]) (.cons p2 (.cons p5 (.cons p16249 (.cons p16519 .nil)))) (by decide +kernel)
private theorem p70423 : Nat.Prime 70423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p488031391 : Nat.Prime 488031391 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (70423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p70423 .nil)))))) (by decide +kernel)
private theorem p10736690603 : Nat.Prime 10736690603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (488031391, 1)]) (.cons p2 (.cons p11 (.cons p488031391 .nil))) (by decide +kernel)
private theorem row25903 : Covered 25903 25904 :=
  one (certified_pair (j:=25903) (d:=681) p10736689241 p10736690603 (by decide +kernel))
private theorem p33203 : Nat.Prime 33203 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1277, 1)]) (.cons p2 (.cons p13 (.cons p1277 .nil))) (by decide +kernel)
private theorem p10737518171 : Nat.Prime 10737518171 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (73, 1), (443, 1), (33203, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p443 (.cons p33203 .nil))))) (by decide +kernel)
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p372107 : Nat.Prime 372107 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (3797, 1)]) (.cons p2 (.cons p7 (.cons p3797 .nil))) (by decide +kernel)
private theorem p10737519593 : Nat.Prime 10737519593 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (3607, 1), (372107, 1)]) (.cons p2 (.cons p3607 (.cons p372107 .nil))) (by decide +kernel)
private theorem row25904 : Covered 25904 25905 :=
  one (certified_pair (j:=25904) (d:=711) p10737518171 p10737519593 (by decide +kernel))
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p10738347121 : Nat.Prime 10738347121 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (857, 1), (5801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p857 (.cons p5801 .nil))))) (by decide +kernel)
private theorem p89041 : Nat.Prime 89041 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2671231 : Nat.Prime 2671231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (89041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89041 .nil)))) (by decide +kernel)
private theorem p1789724771 : Nat.Prime 1789724771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (2671231, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p2671231 .nil)))) (by decide +kernel)
private theorem p10738348627 : Nat.Prime 10738348627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1789724771, 1)]) (.cons p2 (.cons p3 (.cons p1789724771 .nil))) (by decide +kernel)
private theorem row25905 : Covered 25905 25906 :=
  one (certified_pair (j:=25905) (d:=753) p10738347121 p10738348627 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p651017 : Nat.Prime 651017 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (4283, 1)]) (.cons p2 (.cons p19 (.cons p4283 .nil))) (by decide +kernel)
private theorem p10739176433 : Nat.Prime 10739176433 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (1031, 1), (651017, 1)]) (.cons p2 (.cons p1031 (.cons p651017 .nil))) (by decide +kernel)
private theorem p19463 : Nat.Prime 19463 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (263, 1)]) (.cons p2 (.cons p37 (.cons p263 .nil))) (by decide +kernel)
private theorem p10739177363 : Nat.Prime 10739177363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (263, 1), (1049, 1), (19463, 1)]) (.cons p2 (.cons p263 (.cons p1049 (.cons p19463 .nil)))) (by decide +kernel)
private theorem row25906 : Covered 25906 25907 :=
  one (certified_pair (j:=25906) (d:=465) p10739176433 p10739177363 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p39679 : Nat.Prime 39679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p389 .nil)))) (by decide +kernel)
private theorem p952297 : Nat.Prime 952297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (39679, 1)]) (.cons p2 (.cons p3 (.cons p39679 .nil))) (by decide +kernel)
private theorem p10740005567 : Nat.Prime 10740005567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5639, 1), (952297, 1)]) (.cons p2 (.cons p5639 (.cons p952297 .nil))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p156241 : Nat.Prime 156241 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p10740006341 : Nat.Prime 10740006341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (491, 1), (156241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p491 (.cons p156241 .nil))))) (by decide +kernel)
private theorem row25907 : Covered 25907 25908 :=
  one (certified_pair (j:=25907) (d:=387) p10740005567 p10740006341 (by decide +kernel))
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p10740834547 : Nat.Prime 10740834547 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (1811, 1), (5849, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1811 (.cons p5849 .nil))))) (by decide +kernel)
private theorem p104711 : Nat.Prime 104711 :=
  certified_prime (a:=43) (f:=[(2, 1), (5, 1), (37, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p283 .nil)))) (by decide +kernel)
private theorem p10740835537 : Nat.Prime 10740835537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (2137, 1), (104711, 1)]) (.cons p2 (.cons p3 (.cons p2137 (.cons p104711 .nil)))) (by decide +kernel)
private theorem row25908 : Covered 25908 25909 :=
  one (certified_pair (j:=25908) (d:=495) p10740834547 p10740835537 (by decide +kernel))
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p564163 : Nat.Prime 564163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (5531, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5531 .nil)))) (by decide +kernel)
private theorem p19181543 : Nat.Prime 19181543 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (564163, 1)]) (.cons p2 (.cons p17 (.cons p564163 .nil))) (by decide +kernel)
private theorem p383630861 : Nat.Prime 383630861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19181543, 1)]) (.cons p2 (.cons p5 (.cons p19181543 .nil))) (by decide +kernel)
private theorem p767261723 : Nat.Prime 767261723 :=
  certified_prime (a:=2) (f:=[(2, 1), (383630861, 1)]) (.cons p2 (.cons p383630861 .nil)) (by decide +kernel)
private theorem p10741664123 : Nat.Prime 10741664123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (767261723, 1)]) (.cons p2 (.cons p7 (.cons p767261723 .nil))) (by decide +kernel)
private theorem p3159313 : Nat.Prime 3159313 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (61, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p83 .nil))))) (by decide +kernel)
private theorem p10741664201 : Nat.Prime 10741664201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (17, 1), (3159313, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p3159313 .nil)))) (by decide +kernel)
private theorem row25909 : Covered 25909 25910 :=
  one (certified_pair (j:=25909) (d:=39) p10741664123 p10741664201 (by decide +kernel))
private theorem p25913 : Nat.Prime 25913 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (79, 1)]) (.cons p2 (.cons p41 (.cons p79 .nil))) (by decide +kernel)
private theorem p51827 : Nat.Prime 51827 :=
  certified_prime (a:=2) (f:=[(2, 1), (25913, 1)]) (.cons p2 (.cons p25913 .nil)) (by decide +kernel)
private theorem p233532463 : Nat.Prime 233532463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (751, 1), (51827, 1)]) (.cons p2 (.cons p3 (.cons p751 (.cons p51827 .nil)))) (by decide +kernel)
private theorem p10742493299 : Nat.Prime 10742493299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (233532463, 1)]) (.cons p2 (.cons p23 (.cons p233532463 .nil))) (by decide +kernel)
private theorem p1572379 : Nat.Prime 1572379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p503 (.cons p521 .nil)))) (by decide +kernel)
private theorem p10742493329 : Nat.Prime 10742493329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (61, 1), (1572379, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p1572379 .nil)))) (by decide +kernel)
private theorem row25910 : Covered 25910 25911 :=
  one (certified_pair (j:=25910) (d:=15) p10742493299 p10742493329 (by decide +kernel))
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p58511 : Nat.Prime 58511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (5851, 1)]) (.cons p2 (.cons p5 (.cons p5851 .nil))) (by decide +kernel)
private theorem p10743321733 : Nat.Prime 10743321733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (107, 1), (58511, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p107 (.cons p58511 .nil)))))) (by decide +kernel)
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p10743323263 : Nat.Prime 10743323263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (457, 1), (11909, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p457 (.cons p11909 .nil)))))) (by decide +kernel)
private theorem row25911 : Covered 25911 25912 :=
  one (certified_pair (j:=25911) (d:=765) p10743321733 p10743323263 (by decide +kernel))
private theorem p10744151309 : Nat.Prime 10744151309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (47, 1), (53, 1), (61, 1), (1607, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p53 (.cons p61 (.cons p1607 .nil)))))) (by decide +kernel)
private theorem p21587 : Nat.Prime 21587 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (251, 1)]) (.cons p2 (.cons p43 (.cons p251 .nil))) (by decide +kernel)
private theorem p10744152119 : Nat.Prime 10744152119 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (73, 1), (487, 1), (21587, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p487 (.cons p21587 .nil))))) (by decide +kernel)
private theorem row25912 : Covered 25912 25913 :=
  one (certified_pair (j:=25912) (d:=405) p10744151309 p10744152119 (by decide +kernel))
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10477 : Nat.Prime 10477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p10744980707 : Nat.Prime 10744980707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (79, 1), (6491, 1), (10477, 1)]) (.cons p2 (.cons p79 (.cons p6491 (.cons p10477 .nil)))) (by decide +kernel)
private theorem p6949 : Nat.Prime 6949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p69491 : Nat.Prime 69491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6949, 1)]) (.cons p2 (.cons p5 (.cons p6949 .nil))) (by decide +kernel)
private theorem p2223713 : Nat.Prime 2223713 :=
  certified_prime (a:=3) (f:=[(2, 5), (69491, 1)]) (.cons p2 (.cons p69491 .nil)) (by decide +kernel)
private theorem p10744981217 : Nat.Prime 10744981217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (151, 1), (2223713, 1)]) (.cons p2 (.cons p151 (.cons p2223713 .nil))) (by decide +kernel)
private theorem row25913 : Covered 25913 25914 :=
  one (certified_pair (j:=25913) (d:=255) p10744980707 p10744981217 (by decide +kernel))
private theorem p10745809957 : Nat.Prime 10745809957 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (7, 4), (17, 1), (71, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p71 (.cons p103 .nil)))))) (by decide +kernel)
private theorem p3071987 : Nat.Prime 3071987 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (73, 1), (397, 1)]) (.cons p2 (.cons p53 (.cons p73 (.cons p397 .nil)))) (by decide +kernel)
private theorem p10745810527 : Nat.Prime 10745810527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (53, 1), (3071987, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p3071987 .nil))))) (by decide +kernel)
private theorem row25914 : Covered 25914 25915 :=
  one (certified_pair (j:=25914) (d:=285) p10745809957 p10745810527 (by decide +kernel))
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p10746639377 : Nat.Prime 10746639377 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (11, 1), (61, 1), (419, 1), (2389, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p419 (.cons p2389 .nil))))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p18553 : Nat.Prime 18553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p1074663973 : Nat.Prime 1074663973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1609, 1), (18553, 1)]) (.cons p2 (.cons p3 (.cons p1609 (.cons p18553 .nil)))) (by decide +kernel)
private theorem p10746639731 : Nat.Prime 10746639731 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (1074663973, 1)]) (.cons p2 (.cons p5 (.cons p1074663973 .nil))) (by decide +kernel)
private theorem row25915 : Covered 25915 25916 :=
  one (certified_pair (j:=25915) (d:=177) p10746639377 p10746639731 (by decide +kernel))
private theorem p10747468367 : Nat.Prime 10747468367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (53, 1), (61, 1), (167, 1), (269, 1)]) (.cons p2 (.cons p37 (.cons p53 (.cons p61 (.cons p167 (.cons p269 .nil)))))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p158051021 : Nat.Prime 158051021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (227, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p227 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p10747469429 : Nat.Prime 10747469429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (158051021, 1)]) (.cons p2 (.cons p17 (.cons p158051021 .nil))) (by decide +kernel)
private theorem row25916 : Covered 25916 25917 :=
  one (certified_pair (j:=25916) (d:=531) p10747468367 p10747469429 (by decide +kernel))
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p10748297941 : Nat.Prime 10748297941 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (2137, 1), (4931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p2137 (.cons p4931 .nil)))))) (by decide +kernel)
private theorem p651649 : Nat.Prime 651649 :=
  certified_prime (a:=14) (f:=[(2, 7), (3, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p1697 .nil))) (by decide +kernel)
private theorem p10748298607 : Nat.Prime 10748298607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (2749, 1), (651649, 1)]) (.cons p2 (.cons p3 (.cons p2749 (.cons p651649 .nil)))) (by decide +kernel)
private theorem row25917 : Covered 25917 25918 :=
  one (certified_pair (j:=25917) (d:=333) p10748297941 p10748298607 (by decide +kernel))
private theorem p112361 : Nat.Prime 112361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53, 2)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p10749127427 : Nat.Prime 10749127427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (1543, 1), (112361, 1)]) (.cons p2 (.cons p31 (.cons p1543 (.cons p112361 .nil)))) (by decide +kernel)
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1447889 : Nat.Prime 1447889 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (6961, 1)]) (.cons p2 (.cons p13 (.cons p6961 .nil))) (by decide +kernel)
private theorem p10749127937 : Nat.Prime 10749127937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (29, 1), (1447889, 1)]) (.cons p2 (.cons p29 (.cons p1447889 .nil))) (by decide +kernel)
private theorem row25918 : Covered 25918 25919 :=
  one (certified_pair (j:=25918) (d:=255) p10749127427 p10749127937 (by decide +kernel))
private theorem p56053 : Nat.Prime 56053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p95891 : Nat.Prime 95891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p223 .nil)))) (by decide +kernel)
private theorem p10749956447 : Nat.Prime 10749956447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (56053, 1), (95891, 1)]) (.cons p2 (.cons p56053 (.cons p95891 .nil))) (by decide +kernel)
private theorem p27427 : Nat.Prime 27427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p653 .nil)))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p97987 : Nat.Prime 97987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2333 .nil)))) (by decide +kernel)
private theorem p10749957797 : Nat.Prime 10749957797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (27427, 1), (97987, 1)]) (.cons p2 (.cons p27427 (.cons p97987 .nil))) (by decide +kernel)
private theorem row25919 : Covered 25919 25920 :=
  one (certified_pair (j:=25919) (d:=675) p10749956447 p10749957797 (by decide +kernel))
private theorem p86111 : Nat.Prime 86111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (79, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p109 .nil)))) (by decide +kernel)
private theorem p597265897 : Nat.Prime 597265897 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (17, 2), (86111, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p86111 .nil)))) (by decide +kernel)
private theorem p10750786147 : Nat.Prime 10750786147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (597265897, 1)]) (.cons p2 (.cons p3 (.cons p597265897 .nil))) (by decide +kernel)
private theorem p35951 : Nat.Prime 35951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (719, 1)]) (.cons p2 (.cons p5 (.cons p719 .nil))) (by decide +kernel)
private theorem p10750787041 : Nat.Prime 10750787041 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 5), (3, 1), (5, 1), (7, 1), (89, 1), (35951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 (.cons p35951 .nil)))))) (by decide +kernel)
private theorem row25920 : Covered 25920 25921 :=
  one (certified_pair (j:=25920) (d:=447) p10750786147 p10750787041 (by decide +kernel))
private theorem p10751615729 : Nat.Prime 10751615729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (19, 1), (439, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p439 (.cons p677 .nil)))))) (by decide +kernel)
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p41299 : Nat.Prime 41299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6883, 1)]) (.cons p2 (.cons p3 (.cons p6883 .nil))) (by decide +kernel)
private theorem p5375808233 : Nat.Prime 5375808233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (53, 1), (307, 1), (41299, 1)]) (.cons p2 (.cons p53 (.cons p307 (.cons p41299 .nil)))) (by decide +kernel)
private theorem p10751616467 : Nat.Prime 10751616467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5375808233, 1)]) (.cons p2 (.cons p5375808233 .nil)) (by decide +kernel)
private theorem row25921 : Covered 25921 25922 :=
  one (certified_pair (j:=25921) (d:=369) p10751615729 p10751616467 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p121067 : Nat.Prime 121067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (5503, 1)]) (.cons p2 (.cons p11 (.cons p5503 .nil))) (by decide +kernel)
private theorem p10752444539 : Nat.Prime 10752444539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 2), (367, 1), (121067, 1)]) (.cons p2 (.cons p11 (.cons p367 (.cons p121067 .nil)))) (by decide +kernel)
private theorem p9020509 : Nat.Prime 9020509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (23, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p10752446729 : Nat.Prime 10752446729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (149, 1), (9020509, 1)]) (.cons p2 (.cons p149 (.cons p9020509 .nil))) (by decide +kernel)
private theorem row25922 : Covered 25922 25923 :=
  one (certified_pair (j:=25922) (d:=1095) p10752444539 p10752446729 (by decide +kernel))
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p10753274641 : Nat.Prime 10753274641 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (179, 1), (10883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p179 (.cons p10883 .nil)))))) (by decide +kernel)
private theorem p597404209 : Nat.Prime 597404209 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (23, 1), (139, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p139 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p10753275763 : Nat.Prime 10753275763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (597404209, 1)]) (.cons p2 (.cons p3 (.cons p597404209 .nil))) (by decide +kernel)
private theorem row25923 : Covered 25923 25924 :=
  one (certified_pair (j:=25923) (d:=561) p10753274641 p10753275763 (by decide +kernel))
private theorem p569603 : Nat.Prime 569603 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (1523, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p5377052321 : Nat.Prime 5377052321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (59, 1), (569603, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p569603 .nil)))) (by decide +kernel)
private theorem p10754104643 : Nat.Prime 10754104643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5377052321, 1)]) (.cons p2 (.cons p5377052321 .nil)) (by decide +kernel)
private theorem p188801 : Nat.Prime 188801 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p10754104961 : Nat.Prime 10754104961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (5, 1), (89, 1), (188801, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p188801 .nil)))) (by decide +kernel)
private theorem row25924 : Covered 25924 25925 :=
  one (certified_pair (j:=25924) (d:=159) p10754104643 p10754104961 (by decide +kernel))
private theorem p7510429 : Nat.Prime 7510429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (197, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p353 .nil)))) (by decide +kernel)
private theorem p10754934329 : Nat.Prime 10754934329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (179, 1), (7510429, 1)]) (.cons p2 (.cons p179 (.cons p7510429 .nil))) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p55691 : Nat.Prime 55691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5569, 1)]) (.cons p2 (.cons p5 (.cons p5569 .nil))) (by decide +kernel)
private theorem p10754934539 : Nat.Prime 10754934539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (223, 1), (433, 1), (55691, 1)]) (.cons p2 (.cons p223 (.cons p433 (.cons p55691 .nil)))) (by decide +kernel)
private theorem row25925 : Covered 25925 25926 :=
  one (certified_pair (j:=25925) (d:=105) p10754934329 p10754934539 (by decide +kernel))
private theorem p6637 : Nat.Prime 6637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p13181083 : Nat.Prime 13181083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1), (6637, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p6637 .nil)))) (by decide +kernel)
private theorem p52724333 : Nat.Prime 52724333 :=
  certified_prime (a:=2) (f:=[(2, 2), (13181083, 1)]) (.cons p2 (.cons p13181083 .nil)) (by decide +kernel)
private theorem p10755763933 : Nat.Prime 10755763933 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 1), (17, 1), (52724333, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p52724333 .nil)))) (by decide +kernel)
private theorem p92413 : Nat.Prime 92413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p151 .nil)))) (by decide +kernel)
private theorem p597542459 : Nat.Prime 597542459 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (61, 1), (92413, 1)]) (.cons p2 (.cons p53 (.cons p61 (.cons p92413 .nil)))) (by decide +kernel)
private theorem p10755764263 : Nat.Prime 10755764263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (597542459, 1)]) (.cons p2 (.cons p3 (.cons p597542459 .nil))) (by decide +kernel)
private theorem row25926 : Covered 25926 25927 :=
  one (certified_pair (j:=25926) (d:=165) p10755763933 p10755764263 (by decide +kernel))
private theorem p233838991 : Nat.Prime 233838991 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (41, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p41 (.cons p823 .nil))))))) (by decide +kernel)
private theorem p10756593587 : Nat.Prime 10756593587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (233838991, 1)]) (.cons p2 (.cons p23 (.cons p233838991 .nil))) (by decide +kernel)
private theorem p10756594001 : Nat.Prime 10756594001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 3), (23, 1), (197, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p197 (.cons p1187 .nil))))) (by decide +kernel)
private theorem row25927 : Covered 25927 25928 :=
  one (certified_pair (j:=25927) (d:=207) p10756593587 p10756594001 (by decide +kernel))
private theorem p605779 : Nat.Prime 605779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (5939, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5939 .nil)))) (by decide +kernel)
private theorem p10757423483 : Nat.Prime 10757423483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (683, 1), (605779, 1)]) (.cons p2 (.cons p13 (.cons p683 (.cons p605779 .nil)))) (by decide +kernel)
private theorem p713357 : Nat.Prime 713357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (73, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p349 .nil)))) (by decide +kernel)
private theorem p10757423561 : Nat.Prime 10757423561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (29, 1), (713357, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p713357 .nil))))) (by decide +kernel)
private theorem row25928 : Covered 25928 25929 :=
  one (certified_pair (j:=25928) (d:=39) p10757423483 p10757423561 (by decide +kernel))
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p3049391 : Nat.Prime 3049391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (61, 1), (4999, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p4999 .nil)))) (by decide +kernel)
private theorem p6098783 : Nat.Prime 6098783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3049391, 1)]) (.cons p2 (.cons p3049391 .nil)) (by decide +kernel)
private theorem p10758253213 : Nat.Prime 10758253213 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (7, 2), (6098783, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6098783 .nil)))) (by decide +kernel)
private theorem p1379263 : Nat.Prime 1379263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (67, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p67 (.cons p73 .nil))))) (by decide +kernel)
private theorem p5517053 : Nat.Prime 5517053 :=
  certified_prime (a:=2) (f:=[(2, 2), (1379263, 1)]) (.cons p2 (.cons p1379263 .nil)) (by decide +kernel)
private theorem p10758253351 : Nat.Prime 10758253351 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (5517053, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p5517053 .nil))))) (by decide +kernel)
private theorem row25929 : Covered 25929 25930 :=
  one (certified_pair (j:=25929) (d:=69) p10758253213 p10758253351 (by decide +kernel))
private theorem p9643 : Nat.Prime 9643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p27893 : Nat.Prime 27893 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (367, 1)]) (.cons p2 (.cons p19 (.cons p367 .nil))) (by decide +kernel)
private theorem p55787 : Nat.Prime 55787 :=
  certified_prime (a:=2) (f:=[(2, 1), (27893, 1)]) (.cons p2 (.cons p27893 .nil)) (by decide +kernel)
private theorem p10759080821 : Nat.Prime 10759080821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (9643, 1), (55787, 1)]) (.cons p2 (.cons p5 (.cons p9643 (.cons p55787 .nil)))) (by decide +kernel)
private theorem p17929 : Nat.Prime 17929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p27277 : Nat.Prime 27277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (2273, 1)]) (.cons p2 (.cons p3 (.cons p2273 .nil))) (by decide +kernel)
private theorem p10759085327 : Nat.Prime 10759085327 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (17929, 1), (27277, 1)]) (.cons p2 (.cons p11 (.cons p17929 (.cons p27277 .nil)))) (by decide +kernel)
private theorem row25930 : Covered 25930 25931 :=
  one (certified_pair (j:=25930) (d:=2253) p10759080821 p10759085327 (by decide +kernel))
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p278581 : Nat.Prime 278581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (4643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4643 .nil)))) (by decide +kernel)
private theorem p39558503 : Nat.Prime 39558503 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (278581, 1)]) (.cons p2 (.cons p71 (.cons p278581 .nil))) (by decide +kernel)
private theorem p10759912817 : Nat.Prime 10759912817 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (17, 1), (39558503, 1)]) (.cons p2 (.cons p17 (.cons p39558503 .nil))) (by decide +kernel)
private theorem p3500297 : Nat.Prime 3500297 :=
  certified_prime (a:=3) (f:=[(2, 3), (197, 1), (2221, 1)]) (.cons p2 (.cons p197 (.cons p2221 .nil))) (by decide +kernel)
private theorem p10759912979 : Nat.Prime 10759912979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (53, 1), (3500297, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p3500297 .nil)))) (by decide +kernel)
private theorem row25931 : Covered 25931 25932 :=
  one (certified_pair (j:=25931) (d:=81) p10759912817 p10759912979 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p36691 : Nat.Prime 36691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p1907933 : Nat.Prime 1907933 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (36691, 1)]) (.cons p2 (.cons p13 (.cons p36691 .nil))) (by decide +kernel)
private theorem p10760742121 : Nat.Prime 10760742121 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (47, 1), (1907933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p1907933 .nil))))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8419987 : Nat.Prime 8419987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (359, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p1303 .nil)))) (by decide +kernel)
private theorem p10760743387 : Nat.Prime 10760743387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (71, 1), (8419987, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p8419987 .nil)))) (by decide +kernel)
private theorem row25932 : Covered 25932 25933 :=
  one (certified_pair (j:=25932) (d:=633) p10760742121 p10760743387 (by decide +kernel))
private theorem p102667 : Nat.Prime 102667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p241 .nil)))) (by decide +kernel)
private theorem p616003 : Nat.Prime 616003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (102667, 1)]) (.cons p2 (.cons p3 (.cons p102667 .nil))) (by decide +kernel)
private theorem p10761572411 : Nat.Prime 10761572411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1747, 1), (616003, 1)]) (.cons p2 (.cons p5 (.cons p1747 (.cons p616003 .nil)))) (by decide +kernel)
private theorem p189491 : Nat.Prime 189491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2707, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2707 .nil)))) (by decide +kernel)
private theorem p10761572873 : Nat.Prime 10761572873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (31, 1), (229, 1), (189491, 1)]) (.cons p2 (.cons p31 (.cons p229 (.cons p189491 .nil)))) (by decide +kernel)
private theorem row25933 : Covered 25933 25934 :=
  one (certified_pair (j:=25933) (d:=231) p10761572411 p10761572873 (by decide +kernel))
private theorem p116881 : Nat.Prime 116881 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p487 .nil)))) (by decide +kernel)
private theorem p10762402481 : Nat.Prime 10762402481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (1151, 1), (116881, 1)]) (.cons p2 (.cons p5 (.cons p1151 (.cons p116881 .nil)))) (by decide +kernel)
private theorem p887987 : Nat.Prime 887987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (181, 1), (223, 1)]) (.cons p2 (.cons p11 (.cons p181 (.cons p223 .nil)))) (by decide +kernel)
private theorem p53279221 : Nat.Prime 53279221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (887987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p887987 .nil)))) (by decide +kernel)
private theorem p10762402643 : Nat.Prime 10762402643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (101, 1), (53279221, 1)]) (.cons p2 (.cons p101 (.cons p53279221 .nil))) (by decide +kernel)
private theorem row25934 : Covered 25934 25935 :=
  one (certified_pair (j:=25934) (d:=81) p10762402481 p10762402643 (by decide +kernel))
private theorem p73351 : Nat.Prime 73351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p149489339 : Nat.Prime 149489339 :=
  certified_prime (a:=2) (f:=[(2, 1), (1019, 1), (73351, 1)]) (.cons p2 (.cons p1019 (.cons p73351 .nil))) (by decide +kernel)
private theorem p10763232409 : Nat.Prime 10763232409 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (149489339, 1)]) (.cons p2 (.cons p3 (.cons p149489339 .nil))) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p205319 : Nat.Prime 205319 :=
  certified_prime (a:=7) (f:=[(2, 1), (251, 1), (409, 1)]) (.cons p2 (.cons p251 (.cons p409 .nil))) (by decide +kernel)
private theorem p10763232619 : Nat.Prime 10763232619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (8737, 1), (205319, 1)]) (.cons p2 (.cons p3 (.cons p8737 (.cons p205319 .nil)))) (by decide +kernel)
private theorem row25935 : Covered 25935 25936 :=
  one (certified_pair (j:=25935) (d:=105) p10763232409 p10763232619 (by decide +kernel))
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p10764062303 : Nat.Prime 10764062303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (293, 1), (617, 1), (4253, 1)]) (.cons p2 (.cons p7 (.cons p293 (.cons p617 (.cons p4253 .nil))))) (by decide +kernel)
private theorem p23911 : Nat.Prime 23911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p797 .nil)))) (by decide +kernel)
private theorem p18757 : Nat.Prime 18757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p112543 : Nat.Prime 112543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18757, 1)]) (.cons p2 (.cons p3 (.cons p18757 .nil))) (by decide +kernel)
private theorem p10764062693 : Nat.Prime 10764062693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23911, 1), (112543, 1)]) (.cons p2 (.cons p23911 (.cons p112543 .nil))) (by decide +kernel)
private theorem row25936 : Covered 25936 25937 :=
  one (certified_pair (j:=25936) (d:=195) p10764062303 p10764062693 (by decide +kernel))
private theorem p20021 : Nat.Prime 20021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p9409871 : Nat.Prime 9409871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (20021, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p20021 .nil)))) (by decide +kernel)
private theorem p5382446213 : Nat.Prime 5382446213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (9409871, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p9409871 .nil)))) (by decide +kernel)
private theorem p10764892427 : Nat.Prime 10764892427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5382446213, 1)]) (.cons p2 (.cons p5382446213 .nil)) (by decide +kernel)
private theorem p22549 : Nat.Prime 22549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p1879 .nil))) (by decide +kernel)
private theorem p10764892601 : Nat.Prime 10764892601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (11, 1), (31, 1), (22549, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p22549 .nil)))))) (by decide +kernel)
private theorem row25937 : Covered 25937 25938 :=
  one (certified_pair (j:=25937) (d:=87) p10764892427 p10764892601 (by decide +kernel))
private theorem p28541 : Nat.Prime 28541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1427, 1)]) (.cons p2 (.cons p5 (.cons p1427 .nil))) (by decide +kernel)
private theorem p10765722283 : Nat.Prime 10765722283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (1283, 1), (28541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1283 (.cons p28541 .nil))))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p89714357 : Nat.Prime 89714357 :=
  certified_prime (a:=2) (f:=[(2, 2), (4451, 1), (5039, 1)]) (.cons p2 (.cons p4451 (.cons p5039 .nil))) (by decide +kernel)
private theorem p10765722841 : Nat.Prime 10765722841 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (89714357, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89714357 .nil)))) (by decide +kernel)
private theorem row25938 : Covered 25938 25939 :=
  one (certified_pair (j:=25938) (d:=279) p10765722283 p10765722841 (by decide +kernel))
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p67290953 : Nat.Prime 67290953 :=
  certified_prime (a:=3) (f:=[(2, 3), (1621, 1), (5189, 1)]) (.cons p2 (.cons p1621 (.cons p5189 .nil))) (by decide +kernel)
private theorem p134581907 : Nat.Prime 134581907 :=
  certified_prime (a:=2) (f:=[(2, 1), (67290953, 1)]) (.cons p2 (.cons p67290953 .nil)) (by decide +kernel)
private theorem p10766552561 : Nat.Prime 10766552561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (134581907, 1)]) (.cons p2 (.cons p5 (.cons p134581907 .nil))) (by decide +kernel)
private theorem p40189 : Nat.Prime 40189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p197 .nil)))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p33487 : Nat.Prime 33487 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5581, 1)]) (.cons p2 (.cons p3 (.cons p5581 .nil))) (by decide +kernel)
private theorem p133949 : Nat.Prime 133949 :=
  certified_prime (a:=2) (f:=[(2, 2), (33487, 1)]) (.cons p2 (.cons p33487 .nil)) (by decide +kernel)
private theorem p10766552723 : Nat.Prime 10766552723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (40189, 1), (133949, 1)]) (.cons p2 (.cons p40189 (.cons p133949 .nil))) (by decide +kernel)
private theorem row25939 : Covered 25939 25940 :=
  one (certified_pair (j:=25939) (d:=81) p10766552561 p10766552723 (by decide +kernel))
private theorem p8412017 : Nat.Prime 8412017 :=
  certified_prime (a:=3) (f:=[(2, 4), (281, 1), (1871, 1)]) (.cons p2 (.cons p281 (.cons p1871 .nil))) (by decide +kernel)
private theorem p168240341 : Nat.Prime 168240341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (8412017, 1)]) (.cons p2 (.cons p5 (.cons p8412017 .nil))) (by decide +kernel)
private theorem p5383690913 : Nat.Prime 5383690913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (168240341, 1)]) (.cons p2 (.cons p168240341 .nil)) (by decide +kernel)
private theorem p10767381827 : Nat.Prime 10767381827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5383690913, 1)]) (.cons p2 (.cons p5383690913 .nil)) (by decide +kernel)
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p112913 : Nat.Prime 112913 :=
  certified_prime (a:=3) (f:=[(2, 4), (7057, 1)]) (.cons p2 (.cons p7057 .nil)) (by decide +kernel)
private theorem p10767383681 : Nat.Prime 10767383681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (5, 1), (149, 1), (112913, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p112913 .nil)))) (by decide +kernel)
private theorem row25940 : Covered 25940 25941 :=
  one (certified_pair (j:=25940) (d:=927) p10767381827 p10767383681 (by decide +kernel))
private theorem p136417 : Nat.Prime 136417 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p10768212313 : Nat.Prime 10768212313 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (23, 1), (136417, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p23 (.cons p136417 .nil)))))) (by decide +kernel)
private theorem p7266001 : Nat.Prime 7266001 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 3), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p173 .nil))))) (by decide +kernel)
private theorem p10768213483 : Nat.Prime 10768213483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (7266001, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p7266001 .nil))))) (by decide +kernel)
private theorem row25941 : Covered 25941 25942 :=
  one (certified_pair (j:=25941) (d:=585) p10768212313 p10768213483 (by decide +kernel))
private theorem p29105521 : Nat.Prime 29105521 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (173, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p701 .nil))))) (by decide +kernel)
private theorem p10769042771 : Nat.Prime 10769042771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (29105521, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p29105521 .nil)))) (by decide +kernel)
private theorem p238591 : Nat.Prime 238591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p241 .nil))))) (by decide +kernel)
private theorem p10769043377 : Nat.Prime 10769043377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (31, 1), (238591, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p238591 .nil))))) (by decide +kernel)
private theorem row25942 : Covered 25942 25943 :=
  one (certified_pair (j:=25942) (d:=303) p10769042771 p10769043377 (by decide +kernel))
private theorem p10769873141 : Nat.Prime 10769873141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 2), (97, 1), (107, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 (.cons p107 (.cons p307 .nil)))))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p10769873423 : Nat.Prime 10769873423 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (17, 2), (61, 1), (3967, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p61 (.cons p3967 .nil)))))) (by decide +kernel)
private theorem row25943 : Covered 25943 25944 :=
  one (certified_pair (j:=25943) (d:=141) p10769873141 p10769873423 (by decide +kernel))
private theorem p8647 : Nat.Prime 8647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p10770703201 : Nat.Prime 10770703201 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 2), (5, 2), (173, 1), (8647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p8647 .nil))))) (by decide +kernel)
private theorem p12914513 : Nat.Prime 12914513 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (29, 1), (2141, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p2141 .nil)))) (by decide +kernel)
private theorem p10770703843 : Nat.Prime 10770703843 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (139, 1), (12914513, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p12914513 .nil)))) (by decide +kernel)
private theorem row25944 : Covered 25944 25945 :=
  one (certified_pair (j:=25944) (d:=321) p10770703201 p10770703843 (by decide +kernel))
private theorem p16871 : Nat.Prime 16871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p241 .nil)))) (by decide +kernel)
private theorem p1450907 : Nat.Prime 1450907 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (16871, 1)]) (.cons p2 (.cons p43 (.cons p16871 .nil))) (by decide +kernel)
private theorem p10771533569 : Nat.Prime 10771533569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (29, 1), (1450907, 1)]) (.cons p2 (.cons p29 (.cons p1450907 .nil))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p123439 : Nat.Prime 123439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (2939, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2939 .nil)))) (by decide +kernel)
private theorem p10771534019 : Nat.Prime 10771534019 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (23, 1), (271, 1), (123439, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p271 (.cons p123439 .nil))))) (by decide +kernel)
private theorem row25945 : Covered 25945 25946 :=
  one (certified_pair (j:=25945) (d:=225) p10771533569 p10771534019 (by decide +kernel))
private theorem p79208557 : Nat.Prime 79208557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (109, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p109 (.cons p211 .nil)))))) (by decide +kernel)
private theorem p10772363753 : Nat.Prime 10772363753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (79208557, 1)]) (.cons p2 (.cons p17 (.cons p79208557 .nil))) (by decide +kernel)
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p75289 : Nat.Prime 75289 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (3137, 1)]) (.cons p2 (.cons p3 (.cons p3137 .nil))) (by decide +kernel)
private theorem p752891 : Nat.Prime 752891 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (75289, 1)]) (.cons p2 (.cons p5 (.cons p75289 .nil))) (by decide +kernel)
private theorem p769454603 : Nat.Prime 769454603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (752891, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p752891 .nil)))) (by decide +kernel)
private theorem p10772364443 : Nat.Prime 10772364443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (769454603, 1)]) (.cons p2 (.cons p7 (.cons p769454603 .nil))) (by decide +kernel)
private theorem row25946 : Covered 25946 25947 :=
  one (certified_pair (j:=25946) (d:=345) p10772363753 p10772364443 (by decide +kernel))
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p10773194041 : Nat.Prime 10773194041 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (571, 1), (7487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p571 (.cons p7487 .nil)))))) (by decide +kernel)
private theorem p49633 : Nat.Prime 49633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p198533 : Nat.Prime 198533 :=
  certified_prime (a:=2) (f:=[(2, 2), (49633, 1)]) (.cons p2 (.cons p49633 .nil)) (by decide +kernel)
private theorem p94501709 : Nat.Prime 94501709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (198533, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p198533 .nil)))) (by decide +kernel)
private theorem p10773194827 : Nat.Prime 10773194827 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (94501709, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p94501709 .nil)))) (by decide +kernel)
private theorem row25947 : Covered 25947 25948 :=
  one (certified_pair (j:=25947) (d:=393) p10773194041 p10773194827 (by decide +kernel))
private theorem p101009 : Nat.Prime 101009 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (107, 1)]) (.cons p2 (.cons p59 (.cons p107 .nil))) (by decide +kernel)
private theorem p10774023977 : Nat.Prime 10774023977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (67, 1), (199, 1), (101009, 1)]) (.cons p2 (.cons p67 (.cons p199 (.cons p101009 .nil)))) (by decide +kernel)
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p8456849 : Nat.Prime 8456849 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1), (5449, 1)]) (.cons p2 (.cons p97 (.cons p5449 .nil))) (by decide +kernel)
private theorem p10774025627 : Nat.Prime 10774025627 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (8456849, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p8456849 .nil)))) (by decide +kernel)
private theorem row25948 : Covered 25948 25949 :=
  one (certified_pair (j:=25948) (d:=825) p10774023977 p10774025627 (by decide +kernel))
private theorem p25771 : Nat.Prime 25771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p859 .nil)))) (by decide +kernel)
private theorem p215497103 : Nat.Prime 215497103 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (113, 1), (25771, 1)]) (.cons p2 (.cons p37 (.cons p113 (.cons p25771 .nil)))) (by decide +kernel)
private theorem p10774855151 : Nat.Prime 10774855151 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (215497103, 1)]) (.cons p2 (.cons p5 (.cons p215497103 .nil))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p372523 : Nat.Prime 372523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p10774855253 : Nat.Prime 10774855253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (1033, 1), (372523, 1)]) (.cons p2 (.cons p7 (.cons p1033 (.cons p372523 .nil)))) (by decide +kernel)
private theorem row25949 : Covered 25949 25950 :=
  one (certified_pair (j:=25949) (d:=51) p10774855151 p10774855253 (by decide +kernel))
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p359189503 : Nat.Prime 359189503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (353, 1), (3461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 (.cons p3461 .nil))))) (by decide +kernel)
private theorem p10775685091 : Nat.Prime 10775685091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (359189503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359189503 .nil)))) (by decide +kernel)
private theorem p18049 : Nat.Prime 18049 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p10775686177 : Nat.Prime 10775686177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 3), (691, 1), (18049, 1)]) (.cons p2 (.cons p3 (.cons p691 (.cons p18049 .nil)))) (by decide +kernel)
private theorem row25950 : Covered 25950 25951 :=
  one (certified_pair (j:=25950) (d:=543) p10775685091 p10775686177 (by decide +kernel))
private theorem p39569 : Nat.Prime 39569 :=
  certified_prime (a:=3) (f:=[(2, 4), (2473, 1)]) (.cons p2 (.cons p2473 .nil)) (by decide +kernel)
private theorem p79139 : Nat.Prime 79139 :=
  certified_prime (a:=2) (f:=[(2, 1), (39569, 1)]) (.cons p2 (.cons p39569 .nil)) (by decide +kernel)
private theorem p10776515909 : Nat.Prime 10776515909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (59, 1), (577, 1), (79139, 1)]) (.cons p2 (.cons p59 (.cons p577 (.cons p79139 .nil)))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2761793 : Nat.Prime 2761793 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (3923, 1)]) (.cons p2 (.cons p11 (.cons p3923 .nil))) (by decide +kernel)
private theorem p10776516287 : Nat.Prime 10776516287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1951, 1), (2761793, 1)]) (.cons p2 (.cons p1951 (.cons p2761793 .nil))) (by decide +kernel)
private theorem row25951 : Covered 25951 25952 :=
  one (certified_pair (j:=25951) (d:=189) p10776515909 p10776516287 (by decide +kernel))
private theorem p10777346561 : Nat.Prime 10777346561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 9), (5, 1), (29, 1), (179, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p179 (.cons p811 .nil))))) (by decide +kernel)
private theorem p5388673313 : Nat.Prime 5388673313 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (11, 1), (23, 2), (43, 1), (673, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p43 (.cons p673 .nil))))) (by decide +kernel)
private theorem p10777346627 : Nat.Prime 10777346627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5388673313, 1)]) (.cons p2 (.cons p5388673313 .nil)) (by decide +kernel)
private theorem row25952 : Covered 25952 25953 :=
  one (certified_pair (j:=25952) (d:=33) p10777346561 p10777346627 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p163305707 : Nat.Prime 163305707 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (31, 1), (41, 1), (3779, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p41 (.cons p3779 .nil))))) (by decide +kernel)
private theorem p10778176663 : Nat.Prime 10778176663 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (163305707, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163305707 .nil)))) (by decide +kernel)
private theorem p34499 : Nat.Prime 34499 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (367, 1)]) (.cons p2 (.cons p47 (.cons p367 .nil))) (by decide +kernel)
private theorem p10778177581 : Nat.Prime 10778177581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (41, 1), (127, 1), (34499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p127 (.cons p34499 .nil)))))) (by decide +kernel)
private theorem row25953 : Covered 25953 25954 :=
  one (certified_pair (j:=25953) (d:=459) p10778176663 p10778177581 (by decide +kernel))
private theorem p10779007073 : Nat.Prime 10779007073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (47, 1), (157, 1), (191, 1), (239, 1)]) (.cons p2 (.cons p47 (.cons p157 (.cons p191 (.cons p239 .nil))))) (by decide +kernel)
private theorem p201401 : Nat.Prime 201401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p402803 : Nat.Prime 402803 :=
  certified_prime (a:=2) (f:=[(2, 1), (201401, 1)]) (.cons p2 (.cons p201401 .nil)) (by decide +kernel)
private theorem p1077900829 : Nat.Prime 1077900829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1), (402803, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p402803 .nil)))) (by decide +kernel)
private theorem p10779008291 : Nat.Prime 10779008291 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (1077900829, 1)]) (.cons p2 (.cons p5 (.cons p1077900829 .nil))) (by decide +kernel)
private theorem row25954 : Covered 25954 25955 :=
  one (certified_pair (j:=25954) (d:=609) p10779007073 p10779008291 (by decide +kernel))
private theorem p879269 : Nat.Prime 879269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (37, 1), (457, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p457 .nil)))) (by decide +kernel)
private theorem p10779837941 : Nat.Prime 10779837941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (613, 1), (879269, 1)]) (.cons p2 (.cons p5 (.cons p613 (.cons p879269 .nil)))) (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p37309 : Nat.Prime 37309 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (3109, 1)]) (.cons p2 (.cons p3 (.cons p3109 .nil))) (by decide +kernel)
private theorem p10779838607 : Nat.Prime 10779838607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (73, 1), (1979, 1), (37309, 1)]) (.cons p2 (.cons p73 (.cons p1979 (.cons p37309 .nil)))) (by decide +kernel)
private theorem row25955 : Covered 25955 25956 :=
  one (certified_pair (j:=25955) (d:=333) p10779837941 p10779838607 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p6737 : Nat.Prime 6737 :=
  certified_prime (a:=3) (f:=[(2, 4), (421, 1)]) (.cons p2 (.cons p421 .nil)) (by decide +kernel)
private theorem p10780668667 : Nat.Prime 10780668667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (4679, 1), (6737, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4679 (.cons p6737 .nil))))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1714483 : Nat.Prime 1714483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1237 .nil))))) (by decide +kernel)
private theorem p449194547 : Nat.Prime 449194547 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (1714483, 1)]) (.cons p2 (.cons p131 (.cons p1714483 .nil))) (by decide +kernel)
private theorem p10780669129 : Nat.Prime 10780669129 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (449194547, 1)]) (.cons p2 (.cons p3 (.cons p449194547 .nil))) (by decide +kernel)
private theorem row25956 : Covered 25956 25957 :=
  one (certified_pair (j:=25956) (d:=231) p10780668667 p10780669129 (by decide +kernel))
private theorem p9533 : Nat.Prime 9533 :=
  certified_prime (a:=2) (f:=[(2, 2), (2383, 1)]) (.cons p2 (.cons p2383 .nil)) (by decide +kernel)
private theorem p565483 : Nat.Prime 565483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p10781498879 : Nat.Prime 10781498879 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (9533, 1), (565483, 1)]) (.cons p2 (.cons p9533 (.cons p565483 .nil))) (by decide +kernel)
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p28517 : Nat.Prime 28517 :=
  certified_prime (a:=2) (f:=[(2, 2), (7129, 1)]) (.cons p2 (.cons p7129 .nil)) (by decide +kernel)
private theorem p513307 : Nat.Prime 513307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (28517, 1)]) (.cons p2 (.cons p3 (.cons p28517 .nil))) (by decide +kernel)
private theorem p10781500229 : Nat.Prime 10781500229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (59, 1), (89, 1), (513307, 1)]) (.cons p2 (.cons p59 (.cons p89 (.cons p513307 .nil)))) (by decide +kernel)
private theorem row25957 : Covered 25957 25958 :=
  one (certified_pair (j:=25957) (d:=675) p10781498879 p10781500229 (by decide +kernel))
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p578203 : Nat.Prime 578203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (3323, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p3323 .nil)))) (by decide +kernel)
private theorem p72853579 : Nat.Prime 72853579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (578203, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p578203 .nil)))) (by decide +kernel)
private theorem p10782329693 : Nat.Prime 10782329693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (72853579, 1)]) (.cons p2 (.cons p37 (.cons p72853579 .nil))) (by decide +kernel)
private theorem p482863 : Nat.Prime 482863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (3499, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3499 .nil)))) (by decide +kernel)
private theorem p10782330791 : Nat.Prime 10782330791 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (29, 1), (482863, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p482863 .nil)))))) (by decide +kernel)
private theorem row25958 : Covered 25958 25959 :=
  one (certified_pair (j:=25958) (d:=549) p10782329693 p10782330791 (by decide +kernel))
private theorem p44929837 : Nat.Prime 44929837 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (103, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p577 .nil))))) (by decide +kernel)
private theorem p10783160881 : Nat.Prime 10783160881 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (44929837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p44929837 .nil)))) (by decide +kernel)
private theorem p16796201 : Nat.Prime 16796201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (137, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p613 .nil)))) (by decide +kernel)
private theorem p10783161043 : Nat.Prime 10783161043 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (107, 1), (16796201, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p16796201 .nil)))) (by decide +kernel)
private theorem row25959 : Covered 25959 25960 :=
  one (certified_pair (j:=25959) (d:=81) p10783160881 p10783161043 (by decide +kernel))
private theorem p9283 : Nat.Prime 9283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p92831 : Nat.Prime 92831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (9283, 1)]) (.cons p2 (.cons p5 (.cons p9283 .nil))) (by decide +kernel)
private theorem p10783991609 : Nat.Prime 10783991609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (1117, 1), (92831, 1)]) (.cons p2 (.cons p13 (.cons p1117 (.cons p92831 .nil)))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p5391995909 : Nat.Prime 5391995909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (149, 1), (389, 1), (1789, 1)]) (.cons p2 (.cons p13 (.cons p149 (.cons p389 (.cons p1789 .nil))))) (by decide +kernel)
private theorem p10783991819 : Nat.Prime 10783991819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5391995909, 1)]) (.cons p2 (.cons p5391995909 .nil)) (by decide +kernel)
private theorem row25960 : Covered 25960 25961 :=
  one (certified_pair (j:=25960) (d:=105) p10783991609 p10783991819 (by decide +kernel))
private theorem p38713 : Nat.Prime 38713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p10784822393 : Nat.Prime 10784822393 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (97, 1), (359, 1), (38713, 1)]) (.cons p2 (.cons p97 (.cons p359 (.cons p38713 .nil)))) (by decide +kernel)
private theorem p135829 : Nat.Prime 135829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5392411301 : Nat.Prime 5392411301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (397, 1), (135829, 1)]) (.cons p2 (.cons p5 (.cons p397 (.cons p135829 .nil)))) (by decide +kernel)
private theorem p10784822603 : Nat.Prime 10784822603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5392411301, 1)]) (.cons p2 (.cons p5392411301 .nil)) (by decide +kernel)
private theorem row25961 : Covered 25961 25962 :=
  one (certified_pair (j:=25961) (d:=105) p10784822393 p10784822603 (by decide +kernel))
private theorem p10785653311 : Nat.Prime 10785653311 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (71, 1), (557, 1), (9091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p557 (.cons p9091 .nil)))))) (by decide +kernel)
private theorem p10785653317 : Nat.Prime 10785653317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (19, 2), (911, 2)]) (.cons p2 (.cons p3 (.cons p19 (.cons p911 .nil)))) (by decide +kernel)
private theorem row25962 : Covered 25962 25963 :=
  one (certified_pair (j:=25962) (d:=3) p10785653311 p10785653317 (by decide +kernel))
private theorem p11059 : Nat.Prime 11059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p28687 : Nat.Prime 28687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p683 .nil)))) (by decide +kernel)
private theorem p10786484123 : Nat.Prime 10786484123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (11059, 1), (28687, 1)]) (.cons p2 (.cons p17 (.cons p11059 (.cons p28687 .nil)))) (by decide +kernel)
private theorem p1457633 : Nat.Prime 1457633 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p101 .nil)))) (by decide +kernel)
private theorem p10786484201 : Nat.Prime 10786484201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (37, 1), (1457633, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1457633 .nil)))) (by decide +kernel)
private theorem row25963 : Covered 25963 25964 :=
  one (certified_pair (j:=25963) (d:=39) p10786484123 p10786484201 (by decide +kernel))
private theorem p1826501 : Nat.Prime 1826501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (13, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p281 .nil)))) (by decide +kernel)
private theorem p10787314907 : Nat.Prime 10787314907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2953, 1), (1826501, 1)]) (.cons p2 (.cons p2953 (.cons p1826501 .nil))) (by decide +kernel)
private theorem p10787315177 : Nat.Prime 10787315177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (139, 1), (461, 1), (1913, 1)]) (.cons p2 (.cons p11 (.cons p139 (.cons p461 (.cons p1913 .nil))))) (by decide +kernel)
private theorem row25964 : Covered 25964 25965 :=
  one (certified_pair (j:=25964) (d:=135) p10787314907 p10787315177 (by decide +kernel))
private theorem p13883 : Nat.Prime 13883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p631 .nil))) (by decide +kernel)
private theorem p27767 : Nat.Prime 27767 :=
  certified_prime (a:=5) (f:=[(2, 1), (13883, 1)]) (.cons p2 (.cons p13883 .nil)) (by decide +kernel)
private theorem p32377 : Nat.Prime 32377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10788145909 : Nat.Prime 10788145909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (27767, 1), (32377, 1)]) (.cons p2 (.cons p3 (.cons p27767 (.cons p32377 .nil)))) (by decide +kernel)
private theorem p2791963 : Nat.Prime 2791963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (149, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p347 .nil)))) (by decide +kernel)
private theorem p11167853 : Nat.Prime 11167853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2791963, 1)]) (.cons p2 (.cons p2791963 .nil)) (by decide +kernel)
private theorem p10788145999 : Nat.Prime 10788145999 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (11167853, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p11167853 .nil))))) (by decide +kernel)
private theorem row25965 : Covered 25965 25966 :=
  one (certified_pair (j:=25965) (d:=45) p10788145909 p10788145999 (by decide +kernel))
private theorem p4194781 : Nat.Prime 4194781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (151, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p463 .nil))))) (by decide +kernel)
private theorem p10788976733 : Nat.Prime 10788976733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (643, 1), (4194781, 1)]) (.cons p2 (.cons p643 (.cons p4194781 .nil))) (by decide +kernel)
private theorem p117371 : Nat.Prime 117371 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 2), (97, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p10788977063 : Nat.Prime 10788977063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (41, 1), (59, 1), (117371, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p59 (.cons p117371 .nil))))) (by decide +kernel)
private theorem row25966 : Covered 25966 25967 :=
  one (certified_pair (j:=25966) (d:=165) p10788976733 p10788977063 (by decide +kernel))
private theorem p3709 : Nat.Prime 3709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p29642329 : Nat.Prime 29642329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (37, 1), (3709, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p3709 .nil)))) (by decide +kernel)
private theorem p10789807757 : Nat.Prime 10789807757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (29642329, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29642329 .nil)))) (by decide +kernel)
private theorem p10789807991 : Nat.Prime 10789807991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (283, 1), (313, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p283 (.cons p313 (.cons p937 .nil)))))) (by decide +kernel)
private theorem row25967 : Covered 25967 25968 :=
  one (certified_pair (j:=25967) (d:=117) p10789807757 p10789807991 (by decide +kernel))
private theorem p49956661 : Nat.Prime 49956661 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (37, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p577 .nil)))))) (by decide +kernel)
private theorem p10790638777 : Nat.Prime 10790638777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (49956661, 1)]) (.cons p2 (.cons p3 (.cons p49956661 .nil))) (by decide +kernel)
private theorem p73607 : Nat.Prime 73607 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (149, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p149 .nil)))) (by decide +kernel)
private theorem p10790638987 : Nat.Prime 10790638987 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (461, 1), (73607, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p461 (.cons p73607 .nil))))) (by decide +kernel)
private theorem row25968 : Covered 25968 25969 :=
  one (certified_pair (j:=25968) (d:=105) p10790638777 p10790638987 (by decide +kernel))
private theorem p26449681 : Nat.Prime 26449681 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (191, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p577 .nil))))) (by decide +kernel)
private theorem p2697867463 : Nat.Prime 2697867463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (26449681, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p26449681 .nil)))) (by decide +kernel)
private theorem p10791469853 : Nat.Prime 10791469853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2697867463, 1)]) (.cons p2 (.cons p2697867463 .nil)) (by decide +kernel)
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p25469 : Nat.Prime 25469 :=
  certified_prime (a:=2) (f:=[(2, 2), (6367, 1)]) (.cons p2 (.cons p6367 .nil)) (by decide +kernel)
private theorem p10791469991 : Nat.Prime 10791469991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (6053, 1), (25469, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6053 (.cons p25469 .nil))))) (by decide +kernel)
private theorem row25969 : Covered 25969 25970 :=
  one (certified_pair (j:=25969) (d:=69) p10791469853 p10791469991 (by decide +kernel))
private theorem p12983 : Nat.Prime 12983 :=
  certified_prime (a:=5) (f:=[(2, 1), (6491, 1)]) (.cons p2 (.cons p6491 .nil)) (by decide +kernel)
private theorem p674518783 : Nat.Prime 674518783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1237, 1), (12983, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1237 (.cons p12983 .nil))))) (by decide +kernel)
private theorem p10792300529 : Nat.Prime 10792300529 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (674518783, 1)]) (.cons p2 (.cons p674518783 .nil)) (by decide +kernel)
private theorem p1012601 : Nat.Prime 1012601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (61, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p83 .nil)))) (by decide +kernel)
private theorem p10792301459 : Nat.Prime 10792301459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 2), (1012601, 1)]) (.cons p2 (.cons p73 (.cons p1012601 .nil))) (by decide +kernel)
private theorem row25970 : Covered 25970 25971 :=
  one (certified_pair (j:=25970) (d:=465) p10792300529 p10792301459 (by decide +kernel))
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p10793131147 : Nat.Prime 10793131147 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (19, 1), (449, 1), (3347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p449 (.cons p3347 .nil)))))) (by decide +kernel)
private theorem p187069 : Nat.Prime 187069 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p131 .nil))))) (by decide +kernel)
private theorem p449713877 : Nat.Prime 449713877 :=
  certified_prime (a:=2) (f:=[(2, 2), (601, 1), (187069, 1)]) (.cons p2 (.cons p601 (.cons p187069 .nil))) (by decide +kernel)
private theorem p10793133049 : Nat.Prime 10793133049 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (449713877, 1)]) (.cons p2 (.cons p3 (.cons p449713877 .nil))) (by decide +kernel)
private theorem row25971 : Covered 25971 25972 :=
  one (certified_pair (j:=25971) (d:=951) p10793131147 p10793133049 (by decide +kernel))
private theorem p1607201 : Nat.Prime 1607201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (7, 2), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p10793961917 : Nat.Prime 10793961917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (73, 1), (1607201, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p1607201 .nil)))) (by decide +kernel)
private theorem p22051 : Nat.Prime 22051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p215879291 : Nat.Prime 215879291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (89, 1), (22051, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 (.cons p22051 .nil))))) (by decide +kernel)
private theorem p10793964551 : Nat.Prime 10793964551 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (5, 2), (215879291, 1)]) (.cons p2 (.cons p5 (.cons p215879291 .nil))) (by decide +kernel)
private theorem row25972 : Covered 25972 25973 :=
  one (certified_pair (j:=25972) (d:=1317) p10793961917 p10793964551 (by decide +kernel))
private theorem p11437 : Nat.Prime 11437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p953 .nil))) (by decide +kernel)
private theorem p114371 : Nat.Prime 114371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11437, 1)]) (.cons p2 (.cons p5 (.cons p11437 .nil))) (by decide +kernel)
private theorem p7777229 : Nat.Prime 7777229 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (114371, 1)]) (.cons p2 (.cons p17 (.cons p114371 .nil))) (by decide +kernel)
private theorem p10794793853 : Nat.Prime 10794793853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (347, 1), (7777229, 1)]) (.cons p2 (.cons p347 (.cons p7777229 .nil))) (by decide +kernel)
private theorem p167491 : Nat.Prime 167491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (1861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1861 .nil)))) (by decide +kernel)
private theorem p10794794951 : Nat.Prime 10794794951 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 2), (1289, 1), (167491, 1)]) (.cons p2 (.cons p5 (.cons p1289 (.cons p167491 .nil)))) (by decide +kernel)
private theorem row25973 : Covered 25973 25974 :=
  one (certified_pair (j:=25973) (d:=549) p10794793853 p10794794951 (by decide +kernel))
private theorem p74969621 : Nat.Prime 74969621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (433, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p433 (.cons p787 .nil))))) (by decide +kernel)
private theorem p149939243 : Nat.Prime 149939243 :=
  certified_prime (a:=2) (f:=[(2, 1), (74969621, 1)]) (.cons p2 (.cons p74969621 .nil)) (by decide +kernel)
private theorem p10795625497 : Nat.Prime 10795625497 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (149939243, 1)]) (.cons p2 (.cons p3 (.cons p149939243 .nil))) (by decide +kernel)
private theorem p40597 : Nat.Prime 40597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p199 .nil)))) (by decide +kernel)
private theorem p162389 : Nat.Prime 162389 :=
  certified_prime (a:=2) (f:=[(2, 2), (40597, 1)]) (.cons p2 (.cons p40597 .nil)) (by decide +kernel)
private theorem p3247781 : Nat.Prime 3247781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (162389, 1)]) (.cons p2 (.cons p5 (.cons p162389 .nil))) (by decide +kernel)
private theorem p6495563 : Nat.Prime 6495563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3247781, 1)]) (.cons p2 (.cons p3247781 .nil)) (by decide +kernel)
private theorem p10795625707 : Nat.Prime 10795625707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (277, 1), (6495563, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p6495563 .nil)))) (by decide +kernel)
private theorem row25974 : Covered 25974 25975 :=
  one (certified_pair (j:=25974) (d:=105) p10795625497 p10795625707 (by decide +kernel))
private theorem p4861 : Nat.Prime 4861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10796455997 : Nat.Prime 10796455997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (43, 1), (349, 1), (4861, 1)]) (.cons p2 (.cons p37 (.cons p43 (.cons p349 (.cons p4861 .nil))))) (by decide +kernel)
private theorem p11839 : Nat.Prime 11839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p1973 .nil))) (by decide +kernel)
private theorem p15199 : Nat.Prime 15199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 .nil)))) (by decide +kernel)
private theorem p1079645767 : Nat.Prime 1079645767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11839, 1), (15199, 1)]) (.cons p2 (.cons p3 (.cons p11839 (.cons p15199 .nil)))) (by decide +kernel)
private theorem p10796457671 : Nat.Prime 10796457671 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (1079645767, 1)]) (.cons p2 (.cons p5 (.cons p1079645767 .nil))) (by decide +kernel)
private theorem row25975 : Covered 25975 25976 :=
  one (certified_pair (j:=25975) (d:=837) p10796455997 p10796457671 (by decide +kernel))
private theorem p10797287087 : Nat.Prime 10797287087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (71, 1), (97, 1), (149, 1), (5261, 1)]) (.cons p2 (.cons p71 (.cons p97 (.cons p149 (.cons p5261 .nil))))) (by decide +kernel)
private theorem p10797289109 : Nat.Prime 10797289109 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53, 1), (107, 1), (401, 1), (1187, 1)]) (.cons p2 (.cons p53 (.cons p107 (.cons p401 (.cons p1187 .nil))))) (by decide +kernel)
private theorem row25976 : Covered 25976 25977 :=
  one (certified_pair (j:=25976) (d:=1011) p10797287087 p10797289109 (by decide +kernel))
private theorem p22283 : Nat.Prime 22283 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (857, 1)]) (.cons p2 (.cons p13 (.cons p857 .nil))) (by decide +kernel)
private theorem p10798118971 : Nat.Prime 10798118971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (557, 1), (22283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p557 (.cons p22283 .nil)))))) (by decide +kernel)
private theorem p997609 : Nat.Prime 997609 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (197, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p211 .nil)))) (by decide +kernel)
private theorem p10798119817 : Nat.Prime 10798119817 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (41, 1), (997609, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p997609 .nil))))) (by decide +kernel)
private theorem row25977 : Covered 25977 25978 :=
  one (certified_pair (j:=25977) (d:=423) p10798118971 p10798119817 (by decide +kernel))
private theorem p653057 : Nat.Prime 653057 :=
  certified_prime (a:=3) (f:=[(2, 8), (2551, 1)]) (.cons p2 (.cons p2551 .nil)) (by decide +kernel)
private theorem p2699737639 : Nat.Prime 2699737639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (53, 1), (653057, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p653057 .nil))))) (by decide +kernel)
private theorem p10798950557 : Nat.Prime 10798950557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2699737639, 1)]) (.cons p2 (.cons p2699737639 .nil)) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10798950887 : Nat.Prime 10798950887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (83, 1), (881, 1), (1801, 1)]) (.cons p2 (.cons p41 (.cons p83 (.cons p881 (.cons p1801 .nil))))) (by decide +kernel)
private theorem row25978 : Covered 25978 25979 :=
  one (certified_pair (j:=25978) (d:=165) p10798950557 p10798950887 (by decide +kernel))
private theorem p25601 : Nat.Prime 25601 :=
  certified_prime (a:=3) (f:=[(2, 10), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p10799781851 : Nat.Prime 10799781851 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (11, 1), (13, 1), (59, 1), (25601, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p59 (.cons p25601 .nil)))))) (by decide +kernel)
private theorem p966337 : Nat.Prime 966337 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p719 .nil)))) (by decide +kernel)
private theorem p10799782313 : Nat.Prime 10799782313 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (127, 1), (966337, 1)]) (.cons p2 (.cons p11 (.cons p127 (.cons p966337 .nil)))) (by decide +kernel)
private theorem row25979 : Covered 25979 25980 :=
  one (certified_pair (j:=25979) (d:=231) p10799781851 p10799782313 (by decide +kernel))
private theorem p66670453 : Nat.Prime 66670453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (113, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p607 .nil)))) (by decide +kernel)
private theorem p10800613387 : Nat.Prime 10800613387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (66670453, 1)]) (.cons p2 (.cons p3 (.cons p66670453 .nil))) (by decide +kernel)
private theorem p41117 : Nat.Prime 41117 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (541, 1)]) (.cons p2 (.cons p19 (.cons p541 .nil))) (by decide +kernel)
private theorem p10800613561 : Nat.Prime 10800613561 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (199, 1), (41117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p199 (.cons p41117 .nil)))))) (by decide +kernel)
private theorem row25980 : Covered 25980 25981 :=
  one (certified_pair (j:=25980) (d:=87) p10800613387 p10800613561 (by decide +kernel))
private theorem p25603 : Nat.Prime 25603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p251 .nil)))) (by decide +kernel)
private theorem p10801444847 : Nat.Prime 10801444847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (71, 1), (2971, 1), (25603, 1)]) (.cons p2 (.cons p71 (.cons p2971 (.cons p25603 .nil)))) (by decide +kernel)
private theorem p10801444949 : Nat.Prime 10801444949 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 2), (31, 1), (61, 1), (151, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p61 (.cons p151 (.cons p193 .nil)))))) (by decide +kernel)
private theorem row25981 : Covered 25981 25982 :=
  one (certified_pair (j:=25981) (d:=51) p10801444847 p10801444949 (by decide +kernel))
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p135028451 : Nat.Prime 135028451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (67, 1), (2371, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p67 (.cons p2371 .nil))))) (by decide +kernel)
private theorem p10802276081 : Nat.Prime 10802276081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (135028451, 1)]) (.cons p2 (.cons p5 (.cons p135028451 .nil))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p41017 : Nat.Prime 41017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p1709 .nil))) (by decide +kernel)
private theorem p410171 : Nat.Prime 410171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41017, 1)]) (.cons p2 (.cons p5 (.cons p41017 .nil))) (by decide +kernel)
private theorem p820343 : Nat.Prime 820343 :=
  certified_prime (a:=5) (f:=[(2, 1), (410171, 1)]) (.cons p2 (.cons p410171 .nil)) (by decide +kernel)
private theorem p5401138313 : Nat.Prime 5401138313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (823, 1), (820343, 1)]) (.cons p2 (.cons p823 (.cons p820343 .nil))) (by decide +kernel)
private theorem p10802276627 : Nat.Prime 10802276627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5401138313, 1)]) (.cons p2 (.cons p5401138313 .nil)) (by decide +kernel)
private theorem row25982 : Covered 25982 25983 :=
  one (certified_pair (j:=25982) (d:=273) p10802276081 p10802276627 (by decide +kernel))
private theorem p21692987 : Nat.Prime 21692987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (29, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p29 (.cons p449 .nil))))) (by decide +kernel)
private theorem p10803107527 : Nat.Prime 10803107527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (21692987, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p21692987 .nil)))) (by decide +kernel)
private theorem p75773 : Nat.Prime 75773 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (997, 1)]) (.cons p2 (.cons p19 (.cons p997 .nil))) (by decide +kernel)
private theorem p10803108157 : Nat.Prime 10803108157 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (109, 2), (75773, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p75773 .nil)))) (by decide +kernel)
private theorem row25983 : Covered 25983 25984 :=
  one (certified_pair (j:=25983) (d:=315) p10803107527 p10803108157 (by decide +kernel))
private theorem p491088151 : Nat.Prime 491088151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (7, 1), (157, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p157 (.cons p331 .nil)))))) (by decide +kernel)
private theorem p10803939323 : Nat.Prime 10803939323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (491088151, 1)]) (.cons p2 (.cons p11 (.cons p491088151 .nil))) (by decide +kernel)
private theorem p78517 : Nat.Prime 78517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p54019697 : Nat.Prime 54019697 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (78517, 1)]) (.cons p2 (.cons p43 (.cons p78517 .nil))) (by decide +kernel)
private theorem p10803939401 : Nat.Prime 10803939401 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (54019697, 1)]) (.cons p2 (.cons p5 (.cons p54019697 .nil))) (by decide +kernel)
private theorem row25984 : Covered 25984 25985 :=
  one (certified_pair (j:=25984) (d:=39) p10803939323 p10803939401 (by decide +kernel))
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p53359 : Nat.Prime 53359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8893, 1)]) (.cons p2 (.cons p3 (.cons p8893 .nil))) (by decide +kernel)
private theorem p10804770629 : Nat.Prime 10804770629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (31, 1), (71, 1), (53359, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p71 (.cons p53359 .nil))))) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p25189 : Nat.Prime 25189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p2099 .nil))) (by decide +kernel)
private theorem p415568123 : Nat.Prime 415568123 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (113, 1), (25189, 1)]) (.cons p2 (.cons p73 (.cons p113 (.cons p25189 .nil)))) (by decide +kernel)
private theorem p10804771199 : Nat.Prime 10804771199 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (13, 1), (415568123, 1)]) (.cons p2 (.cons p13 (.cons p415568123 .nil))) (by decide +kernel)
private theorem row25985 : Covered 25985 25986 :=
  one (certified_pair (j:=25985) (d:=285) p10804770629 p10804771199 (by decide +kernel))
private theorem p10805602417 : Nat.Prime 10805602417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (67, 1), (677, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p677 (.cons p709 .nil)))))) (by decide +kernel)
private theorem p1603681 : Nat.Prime 1603681 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p257 .nil))))) (by decide +kernel)
private theorem p10805602579 : Nat.Prime 10805602579 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 1), (1123, 1), (1603681, 1)]) (.cons p2 (.cons p3 (.cons p1123 (.cons p1603681 .nil)))) (by decide +kernel)
private theorem row25986 : Covered 25986 25987 :=
  one (certified_pair (j:=25986) (d:=81) p10805602417 p10805602579 (by decide +kernel))
private theorem p6432401 : Nat.Prime 6432401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (13, 1), (1237, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p385944061 : Nat.Prime 385944061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (6432401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6432401 .nil)))) (by decide +kernel)
private theorem p10806433709 : Nat.Prime 10806433709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (385944061, 1)]) (.cons p2 (.cons p7 (.cons p385944061 .nil))) (by decide +kernel)
private theorem p11927 : Nat.Prime 11927 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p67 (.cons p89 .nil))) (by decide +kernel)
private theorem p491201569 : Nat.Prime 491201569 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 2), (11, 1), (13, 1), (11927, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p11927 .nil))))) (by decide +kernel)
private theorem p10806434519 : Nat.Prime 10806434519 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (491201569, 1)]) (.cons p2 (.cons p11 (.cons p491201569 .nil))) (by decide +kernel)
private theorem row25987 : Covered 25987 25988 :=
  one (certified_pair (j:=25987) (d:=405) p10806433709 p10806434519 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p15754031 : Nat.Prime 15754031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1021, 1), (1543, 1)]) (.cons p2 (.cons p5 (.cons p1021 (.cons p1543 .nil)))) (by decide +kernel)
private theorem p10807265267 : Nat.Prime 10807265267 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 3), (15754031, 1)]) (.cons p2 (.cons p7 (.cons p15754031 .nil))) (by decide +kernel)
private theorem p416947 : Nat.Prime 416947 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (69491, 1)]) (.cons p2 (.cons p3 (.cons p69491 .nil))) (by decide +kernel)
private theorem p675454141 : Nat.Prime 675454141 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 4), (5, 1), (416947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p416947 .nil)))) (by decide +kernel)
private theorem p10807266257 : Nat.Prime 10807266257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (675454141, 1)]) (.cons p2 (.cons p675454141 .nil)) (by decide +kernel)
private theorem row25988 : Covered 25988 25989 :=
  one (certified_pair (j:=25988) (d:=495) p10807265267 p10807266257 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p5221303 : Nat.Prime 5221303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (251, 1), (3467, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p3467 .nil)))) (by decide +kernel)
private theorem p10808097211 : Nat.Prime 10808097211 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (5221303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p5221303 .nil))))) (by decide +kernel)
private theorem p14869 : Nat.Prime 14869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10808097673 : Nat.Prime 10808097673 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (977, 1), (14869, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p977 (.cons p14869 .nil))))) (by decide +kernel)
private theorem row25989 : Covered 25989 25990 :=
  one (certified_pair (j:=25989) (d:=231) p10808097211 p10808097673 (by decide +kernel))
private theorem p16699 : Nat.Prime 16699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p34867513 : Nat.Prime 34867513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (29, 1), (16699, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p16699 .nil)))) (by decide +kernel)
private theorem p10808929031 : Nat.Prime 10808929031 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (5, 1), (31, 1), (34867513, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p34867513 .nil)))) (by decide +kernel)
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p8661001 : Nat.Prime 8661001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 3), (2887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2887 .nil)))) (by decide +kernel)
private theorem p450372053 : Nat.Prime 450372053 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (8661001, 1)]) (.cons p2 (.cons p13 (.cons p8661001 .nil))) (by decide +kernel)
private theorem p2702232319 : Nat.Prime 2702232319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (450372053, 1)]) (.cons p2 (.cons p3 (.cons p450372053 .nil))) (by decide +kernel)
private theorem p10808929277 : Nat.Prime 10808929277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2702232319, 1)]) (.cons p2 (.cons p2702232319 .nil)) (by decide +kernel)
private theorem row25990 : Covered 25990 25991 :=
  one (certified_pair (j:=25990) (d:=123) p10808929031 p10808929277 (by decide +kernel))
private theorem p58757 : Nat.Prime 58757 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (397, 1)]) (.cons p2 (.cons p37 (.cons p397 .nil))) (by decide +kernel)
private theorem p10809760319 : Nat.Prime 10809760319 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (7, 1), (17, 1), (773, 1), (58757, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p773 (.cons p58757 .nil))))) (by decide +kernel)
private theorem p6389 : Nat.Prime 6389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1597, 1)]) (.cons p2 (.cons p1597 .nil)) (by decide +kernel)
private theorem p127781 : Nat.Prime 127781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6389, 1)]) (.cons p2 (.cons p5 (.cons p6389 .nil))) (by decide +kernel)
private theorem p10809761477 : Nat.Prime 10809761477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (21149, 1), (127781, 1)]) (.cons p2 (.cons p21149 (.cons p127781 .nil))) (by decide +kernel)
private theorem row25991 : Covered 25991 25992 :=
  one (certified_pair (j:=25991) (d:=579) p10809760319 p10809761477 (by decide +kernel))
private theorem p91081 : Nat.Prime 91081 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1639459 : Nat.Prime 1639459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (91081, 1)]) (.cons p2 (.cons p3 (.cons p91081 .nil))) (by decide +kernel)
private theorem p10810592647 : Nat.Prime 10810592647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (157, 1), (1639459, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p157 (.cons p1639459 .nil))))) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10810592701 : Nat.Prime 10810592701 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (4229, 1), (8521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4229 (.cons p8521 .nil))))) (by decide +kernel)
private theorem row25992 : Covered 25992 25993 :=
  one (certified_pair (j:=25992) (d:=27) p10810592647 p10810592701 (by decide +kernel))
private theorem p31511 : Nat.Prime 31511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p137 .nil)))) (by decide +kernel)
private theorem p10811424101 : Nat.Prime 10811424101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (47, 1), (73, 1), (31511, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p73 (.cons p31511 .nil))))) (by decide +kernel)
private theorem p48193 : Nat.Prime 48193 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p772244633 : Nat.Prime 772244633 :=
  certified_prime (a:=3) (f:=[(2, 3), (2003, 1), (48193, 1)]) (.cons p2 (.cons p2003 (.cons p48193 .nil))) (by decide +kernel)
private theorem p10811424863 : Nat.Prime 10811424863 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (772244633, 1)]) (.cons p2 (.cons p7 (.cons p772244633 .nil))) (by decide +kernel)
private theorem row25993 : Covered 25993 25994 :=
  one (certified_pair (j:=25993) (d:=381) p10811424101 p10811424863 (by decide +kernel))
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p1351531949 : Nat.Prime 1351531949 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (3557, 1), (7307, 1)]) (.cons p2 (.cons p13 (.cons p3557 (.cons p7307 .nil)))) (by decide +kernel)
private theorem p10812255593 : Nat.Prime 10812255593 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1351531949, 1)]) (.cons p2 (.cons p1351531949 .nil)) (by decide +kernel)
private theorem p10812257051 : Nat.Prime 10812257051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (29, 1), (53, 1), (101, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p53 (.cons p101 (.cons p199 .nil))))))) (by decide +kernel)
private theorem row25994 : Covered 25994 25995 :=
  one (certified_pair (j:=25994) (d:=729) p10812255593 p10812257051 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p10813088101 : Nat.Prime 10813088101 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (599, 1), (3167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p599 (.cons p3167 .nil)))))) (by decide +kernel)
private theorem p10813088287 : Nat.Prime 10813088287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (11, 2), (13, 1), (89, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p89 (.cons p613 .nil))))))) (by decide +kernel)
private theorem row25995 : Covered 25995 25996 :=
  one (certified_pair (j:=25995) (d:=93) p10813088101 p10813088287 (by decide +kernel))
private theorem p558109 : Nat.Prime 558109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (37, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p419 .nil)))) (by decide +kernel)
private theorem p1351739999 : Nat.Prime 1351739999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (173, 1), (558109, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p558109 .nil)))) (by decide +kernel)
private theorem p10813919993 : Nat.Prime 10813919993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1351739999, 1)]) (.cons p2 (.cons p1351739999 .nil)) (by decide +kernel)
private theorem p16073 : Nat.Prime 16073 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p1864469 : Nat.Prime 1864469 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (16073, 1)]) (.cons p2 (.cons p29 (.cons p16073 .nil))) (by decide +kernel)
private theorem p5406960101 : Nat.Prime 5406960101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (1864469, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1864469 .nil)))) (by decide +kernel)
private theorem p10813920203 : Nat.Prime 10813920203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5406960101, 1)]) (.cons p2 (.cons p5406960101 .nil)) (by decide +kernel)
private theorem row25996 : Covered 25996 25997 :=
  one (certified_pair (j:=25996) (d:=105) p10813919993 p10813920203 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p6932533 : Nat.Prime 6932533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2), (1999, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1999 .nil)))) (by decide +kernel)
private theorem p1081475149 : Nat.Prime 1081475149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (6932533, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6932533 .nil)))) (by decide +kernel)
private theorem p10814751491 : Nat.Prime 10814751491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1081475149, 1)]) (.cons p2 (.cons p5 (.cons p1081475149 .nil))) (by decide +kernel)
private theorem p15797 : Nat.Prime 15797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (359, 1)]) (.cons p2 (.cons p11 (.cons p359 .nil))) (by decide +kernel)
private theorem p10814752577 : Nat.Prime 10814752577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (19, 1), (563, 1), (15797, 1)]) (.cons p2 (.cons p19 (.cons p563 (.cons p15797 .nil)))) (by decide +kernel)
private theorem row25997 : Covered 25997 25998 :=
  one (certified_pair (j:=25997) (d:=543) p10814751491 p10814752577 (by decide +kernel))
private theorem p14081 : Nat.Prime 14081 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p591403 : Nat.Prime 591403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (14081, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p14081 .nil)))) (by decide +kernel)
private theorem p2365613 : Nat.Prime 2365613 :=
  certified_prime (a:=2) (f:=[(2, 2), (591403, 1)]) (.cons p2 (.cons p591403 .nil)) (by decide +kernel)
private theorem p10815582637 : Nat.Prime 10815582637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (127, 1), (2365613, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p2365613 .nil)))) (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p10815585367 : Nat.Prime 10815585367 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (37, 1), (409, 1), (5179, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p409 (.cons p5179 .nil)))))) (by decide +kernel)
private theorem row25998 : Covered 25998 25999 :=
  one (certified_pair (j:=25998) (d:=1365) p10815582637 p10815585367 (by decide +kernel))
private theorem p33563 : Nat.Prime 33563 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (173, 1)]) (.cons p2 (.cons p97 (.cons p173 .nil))) (by decide +kernel)
private theorem p150227989 : Nat.Prime 150227989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (373, 1), (33563, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p33563 .nil)))) (by decide +kernel)
private theorem p2704103803 : Nat.Prime 2704103803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (150227989, 1)]) (.cons p2 (.cons p3 (.cons p150227989 .nil))) (by decide +kernel)
private theorem p10816415213 : Nat.Prime 10816415213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2704103803, 1)]) (.cons p2 (.cons p2704103803 .nil)) (by decide +kernel)
private theorem p52727 : Nat.Prime 52727 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (643, 1)]) (.cons p2 (.cons p41 (.cons p643 .nil))) (by decide +kernel)
private theorem p1081641679 : Nat.Prime 1081641679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (263, 1), (52727, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p263 (.cons p52727 .nil))))) (by decide +kernel)
private theorem p10816416791 : Nat.Prime 10816416791 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (1081641679, 1)]) (.cons p2 (.cons p5 (.cons p1081641679 .nil))) (by decide +kernel)
private theorem row25999 : Covered 25999 26000 :=
  one (certified_pair (j:=25999) (d:=789) p10816415213 p10816416791 (by decide +kernel))
private theorem p5847161 : Nat.Prime 5847161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (97, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 (.cons p137 .nil))))) (by decide +kernel)
private theorem p10817247851 : Nat.Prime 10817247851 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (37, 1), (5847161, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p5847161 .nil)))) (by decide +kernel)
private theorem p19081 : Nat.Prime 19081 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p31445489 : Nat.Prime 31445489 :=
  certified_prime (a:=3) (f:=[(2, 4), (103, 1), (19081, 1)]) (.cons p2 (.cons p103 (.cons p19081 .nil))) (by decide +kernel)
private theorem p10817248217 : Nat.Prime 10817248217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (43, 1), (31445489, 1)]) (.cons p2 (.cons p43 (.cons p31445489 .nil))) (by decide +kernel)
private theorem row26000 : Covered 26000 26001 :=
  one (certified_pair (j:=26000) (d:=183) p10817247851 p10817248217 (by decide +kernel))
private theorem p17333 : Nat.Prime 17333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (619, 1)]) (.cons p2 (.cons p7 (.cons p619 .nil))) (by decide +kernel)
private theorem p1803013327 : Nat.Prime 1803013327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (5779, 1), (17333, 1)]) (.cons p2 (.cons p3 (.cons p5779 (.cons p17333 .nil)))) (by decide +kernel)
private theorem p10818079963 : Nat.Prime 10818079963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1803013327, 1)]) (.cons p2 (.cons p3 (.cons p1803013327 .nil))) (by decide +kernel)
private theorem p16811 : Nat.Prime 16811 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41, 2)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p10818080233 : Nat.Prime 10818080233 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (16811, 1), (26813, 1)]) (.cons p2 (.cons p3 (.cons p16811 (.cons p26813 .nil)))) (by decide +kernel)
private theorem row26001 : Covered 26001 26002 :=
  one (certified_pair (j:=26001) (d:=135) p10818079963 p10818080233 (by decide +kernel))
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1146071 : Nat.Prime 1146071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (3697, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p3697 .nil)))) (by decide +kernel)
private theorem p10818910241 : Nat.Prime 10818910241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (59, 1), (1146071, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p1146071 .nil)))) (by decide +kernel)
private theorem p10818914147 : Nat.Prime 10818914147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (349, 1), (353, 1), (2311, 1)]) (.cons p2 (.cons p19 (.cons p349 (.cons p353 (.cons p2311 .nil))))) (by decide +kernel)
private theorem row26002 : Covered 26002 26003 :=
  one (certified_pair (j:=26002) (d:=1953) p10818910241 p10818914147 (by decide +kernel))
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p8971 : Nat.Prime 8971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p338116991 : Nat.Prime 338116991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3769, 1), (8971, 1)]) (.cons p2 (.cons p5 (.cons p3769 (.cons p8971 .nil)))) (by decide +kernel)
private theorem p10819743713 : Nat.Prime 10819743713 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (338116991, 1)]) (.cons p2 (.cons p338116991 .nil)) (by decide +kernel)
private theorem p34902403 : Nat.Prime 34902403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1619, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p1619 (.cons p3593 .nil)))) (by decide +kernel)
private theorem p10819744931 : Nat.Prime 10819744931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (34902403, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p34902403 .nil)))) (by decide +kernel)
private theorem row26003 : Covered 26003 26004 :=
  one (certified_pair (j:=26003) (d:=609) p10819743713 p10819744931 (by decide +kernel))
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p26309 : Nat.Prime 26309 :=
  certified_prime (a:=2) (f:=[(2, 2), (6577, 1)]) (.cons p2 (.cons p6577 .nil)) (by decide +kernel)
private theorem p10820575993 : Nat.Prime 10820575993 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (17137, 1), (26309, 1)]) (.cons p2 (.cons p3 (.cons p17137 (.cons p26309 .nil)))) (by decide +kernel)
private theorem p61561 : Nat.Prime 61561 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10820576971 : Nat.Prime 10820576971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (7, 1), (31, 1), (61561, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p61561 .nil)))))) (by decide +kernel)
private theorem row26004 : Covered 26004 26005 :=
  one (certified_pair (j:=26004) (d:=489) p10820575993 p10820576971 (by decide +kernel))
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p10821408317 : Nat.Prime 10821408317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (271, 1), (1867, 1), (5347, 1)]) (.cons p2 (.cons p271 (.cons p1867 (.cons p5347 .nil)))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p31883 : Nat.Prime 31883 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (839, 1)]) (.cons p2 (.cons p19 (.cons p839 .nil))) (by decide +kernel)
private theorem p33941 : Nat.Prime 33941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p1697 .nil))) (by decide +kernel)
private theorem p10821409031 : Nat.Prime 10821409031 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (31883, 1), (33941, 1)]) (.cons p2 (.cons p5 (.cons p31883 (.cons p33941 .nil)))) (by decide +kernel)
private theorem row26005 : Covered 26005 26006 :=
  one (certified_pair (j:=26005) (d:=357) p10821408317 p10821409031 (by decide +kernel))
private theorem p52030001 : Nat.Prime 52030001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 4), (11, 2), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1352780027 : Nat.Prime 1352780027 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (52030001, 1)]) (.cons p2 (.cons p13 (.cons p52030001 .nil))) (by decide +kernel)
private theorem p10822240217 : Nat.Prime 10822240217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1352780027, 1)]) (.cons p2 (.cons p1352780027 .nil)) (by decide +kernel)
private theorem p109159 : Nat.Prime 109159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p113 .nil))))) (by decide +kernel)
private theorem p10822241579 : Nat.Prime 10822241579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (2609, 1), (109159, 1)]) (.cons p2 (.cons p19 (.cons p2609 (.cons p109159 .nil)))) (by decide +kernel)
private theorem row26006 : Covered 26006 26007 :=
  one (certified_pair (j:=26006) (d:=681) p10822240217 p10822241579 (by decide +kernel))
private theorem p159463 : Nat.Prime 159463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (2953, 1)]) (.cons p2 (.cons p3 (.cons p2953 .nil))) (by decide +kernel)
private theorem p10823072737 : Nat.Prime 10823072737 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (101, 1), (159463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p159463 .nil))))) (by decide +kernel)
private theorem p525137 : Nat.Prime 525137 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (1427, 1)]) (.cons p2 (.cons p23 (.cons p1427 .nil))) (by decide +kernel)
private theorem p10823073571 : Nat.Prime 10823073571 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (229, 1), (525137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 (.cons p525137 .nil))))) (by decide +kernel)
private theorem row26007 : Covered 26007 26008 :=
  one (certified_pair (j:=26007) (d:=417) p10823072737 p10823073571 (by decide +kernel))
private theorem p403877 : Nat.Prime 403877 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (67, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p137 .nil)))) (by decide +kernel)
private theorem p8077541 : Nat.Prime 8077541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (403877, 1)]) (.cons p2 (.cons p5 (.cons p403877 .nil))) (by decide +kernel)
private theorem p10823904941 : Nat.Prime 10823904941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (8077541, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p8077541 .nil)))) (by decide +kernel)
private theorem p365179 : Nat.Prime 365179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (503, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p503 .nil)))) (by decide +kernel)
private theorem p28483963 : Nat.Prime 28483963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (365179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p365179 .nil)))) (by decide +kernel)
private theorem p5411952971 : Nat.Prime 5411952971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (28483963, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p28483963 .nil)))) (by decide +kernel)
private theorem p10823905943 : Nat.Prime 10823905943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5411952971, 1)]) (.cons p2 (.cons p5411952971 .nil)) (by decide +kernel)
private theorem row26008 : Covered 26008 26009 :=
  one (certified_pair (j:=26008) (d:=501) p10823904941 p10823905943 (by decide +kernel))
private theorem p305749 : Nat.Prime 305749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (19, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p149 .nil)))) (by decide +kernel)
private theorem p10824737597 : Nat.Prime 10824737597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (53, 1), (167, 1), (305749, 1)]) (.cons p2 (.cons p53 (.cons p167 (.cons p305749 .nil)))) (by decide +kernel)
private theorem p8009 : Nat.Prime 8009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p544613 : Nat.Prime 544613 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (8009, 1)]) (.cons p2 (.cons p17 (.cons p8009 .nil))) (by decide +kernel)
private theorem p1089227 : Nat.Prime 1089227 :=
  certified_prime (a:=2) (f:=[(2, 1), (544613, 1)]) (.cons p2 (.cons p544613 .nil)) (by decide +kernel)
private theorem p10824737927 : Nat.Prime 10824737927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4969, 1), (1089227, 1)]) (.cons p2 (.cons p4969 (.cons p1089227 .nil))) (by decide +kernel)
private theorem row26009 : Covered 26009 26010 :=
  one (certified_pair (j:=26009) (d:=165) p10824737597 p10824737927 (by decide +kernel))
private theorem p10825569817 : Nat.Prime 10825569817 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (37, 1), (83, 1), (191, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p83 (.cons p191 (.cons p769 .nil)))))) (by decide +kernel)
private theorem p45106543 : Nat.Prime 45106543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (17, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p23 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p180426173 : Nat.Prime 180426173 :=
  certified_prime (a:=2) (f:=[(2, 2), (45106543, 1)]) (.cons p2 (.cons p45106543 .nil)) (by decide +kernel)
private theorem p360852347 : Nat.Prime 360852347 :=
  certified_prime (a:=2) (f:=[(2, 1), (180426173, 1)]) (.cons p2 (.cons p180426173 .nil)) (by decide +kernel)
private theorem p10825570411 : Nat.Prime 10825570411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (360852347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p360852347 .nil)))) (by decide +kernel)
private theorem row26010 : Covered 26010 26011 :=
  one (certified_pair (j:=26010) (d:=297) p10825569817 p10825570411 (by decide +kernel))
private theorem p10826402207 : Nat.Prime 10826402207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (239, 1), (457, 1), (1709, 1)]) (.cons p2 (.cons p29 (.cons p239 (.cons p457 (.cons p1709 .nil))))) (by decide +kernel)
private theorem p2706600697 : Nat.Prime 2706600697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (233, 1), (431, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p431 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p10826402789 : Nat.Prime 10826402789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2706600697, 1)]) (.cons p2 (.cons p2706600697 .nil)) (by decide +kernel)
private theorem row26011 : Covered 26011 26012 :=
  one (certified_pair (j:=26011) (d:=291) p10826402207 p10826402789 (by decide +kernel))
private theorem p198301 : Nat.Prime 198301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p661 .nil)))) (by decide +kernel)
private theorem p1082723461 : Nat.Prime 1082723461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (13, 1), (198301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p198301 .nil)))))) (by decide +kernel)
private theorem p10827234611 : Nat.Prime 10827234611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1082723461, 1)]) (.cons p2 (.cons p5 (.cons p1082723461 .nil))) (by decide +kernel)
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p13810249 : Nat.Prime 13810249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (59, 1), (3251, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p3251 .nil)))) (by decide +kernel)
private theorem p10827235217 : Nat.Prime 10827235217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 2), (13810249, 1)]) (.cons p2 (.cons p7 (.cons p13810249 .nil))) (by decide +kernel)
private theorem row26012 : Covered 26012 26013 :=
  one (certified_pair (j:=26012) (d:=303) p10827234611 p10827235217 (by decide +kernel))
private theorem p7907 : Nat.Prime 7907 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p59 (.cons p67 .nil))) (by decide +kernel)
private theorem p10828067197 : Nat.Prime 10828067197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (139, 1), (821, 1), (7907, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p821 (.cons p7907 .nil))))) (by decide +kernel)
private theorem p10828067527 : Nat.Prime 10828067527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (227, 1), (523, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p523 (.cons p563 .nil))))) (by decide +kernel)
private theorem row26013 : Covered 26013 26014 :=
  one (certified_pair (j:=26013) (d:=165) p10828067197 p10828067527 (by decide +kernel))
private theorem p483433 : Nat.Prime 483433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (20143, 1)]) (.cons p2 (.cons p3 (.cons p20143 .nil))) (by decide +kernel)
private theorem p19337321 : Nat.Prime 19337321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (483433, 1)]) (.cons p2 (.cons p5 (.cons p483433 .nil))) (by decide +kernel)
private theorem p10828899761 : Nat.Prime 10828899761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (19337321, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19337321 .nil)))) (by decide +kernel)
private theorem p10828899923 : Nat.Prime 10828899923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (397, 1), (439, 1), (661, 1)]) (.cons p2 (.cons p47 (.cons p397 (.cons p439 (.cons p661 .nil))))) (by decide +kernel)
private theorem row26014 : Covered 26014 26015 :=
  one (certified_pair (j:=26014) (d:=81) p10828899761 p10828899923 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p186719521 : Nat.Prime 186719521 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (13, 1), (23, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 (.cons p1301 .nil)))))) (by decide +kernel)
private theorem p10829732219 : Nat.Prime 10829732219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (186719521, 1)]) (.cons p2 (.cons p29 (.cons p186719521 .nil))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p28723 : Nat.Prime 28723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4787, 1)]) (.cons p2 (.cons p3 (.cons p4787 .nil))) (by decide +kernel)
private theorem p861691 : Nat.Prime 861691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (28723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p28723 .nil)))) (by decide +kernel)
private theorem p10829732489 : Nat.Prime 10829732489 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1571, 1), (861691, 1)]) (.cons p2 (.cons p1571 (.cons p861691 .nil))) (by decide +kernel)
private theorem row26015 : Covered 26015 26016 :=
  one (certified_pair (j:=26015) (d:=135) p10829732219 p10829732489 (by decide +kernel))
private theorem p225636751 : Nat.Prime 225636751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (17, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p347 .nil))))) (by decide +kernel)
private theorem p10830564049 : Nat.Prime 10830564049 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (225636751, 1)]) (.cons p2 (.cons p3 (.cons p225636751 .nil))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p10830565747 : Nat.Prime 10830565747 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (11, 1), (13, 1), (43, 1), (1997, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p43 (.cons p1997 .nil))))))) (by decide +kernel)
private theorem row26016 : Covered 26016 26017 :=
  one (certified_pair (j:=26016) (d:=849) p10830564049 p10830565747 (by decide +kernel))
private theorem p131321 : Nat.Prime 131321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p262643 : Nat.Prime 262643 :=
  certified_prime (a:=2) (f:=[(2, 1), (131321, 1)]) (.cons p2 (.cons p131321 .nil)) (by decide +kernel)
private theorem p10831397321 : Nat.Prime 10831397321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (1031, 1), (262643, 1)]) (.cons p2 (.cons p5 (.cons p1031 (.cons p262643 .nil)))) (by decide +kernel)
private theorem p773671259 : Nat.Prime 773671259 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (37, 1), (257, 1), (2393, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p257 (.cons p2393 .nil))))) (by decide +kernel)
private theorem p10831397627 : Nat.Prime 10831397627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (773671259, 1)]) (.cons p2 (.cons p7 (.cons p773671259 .nil))) (by decide +kernel)
private theorem row26017 : Covered 26017 26018 :=
  one (certified_pair (j:=26017) (d:=153) p10831397321 p10831397627 (by decide +kernel))
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10832229893 : Nat.Prime 10832229893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (241, 1), (349, 1), (2927, 1)]) (.cons p2 (.cons p11 (.cons p241 (.cons p349 (.cons p2927 .nil))))) (by decide +kernel)
private theorem p1221221 : Nat.Prime 1221221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p10832230271 : Nat.Prime 10832230271 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (887, 1), (1221221, 1)]) (.cons p2 (.cons p5 (.cons p887 (.cons p1221221 .nil)))) (by decide +kernel)
private theorem row26018 : Covered 26018 26019 :=
  one (certified_pair (j:=26018) (d:=189) p10832229893 p10832230271 (by decide +kernel))
private theorem p708599 : Nat.Prime 708599 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (31, 1), (1039, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p9920387 : Nat.Prime 9920387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (708599, 1)]) (.cons p2 (.cons p7 (.cons p708599 .nil))) (by decide +kernel)
private theorem p138885419 : Nat.Prime 138885419 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (9920387, 1)]) (.cons p2 (.cons p7 (.cons p9920387 .nil))) (by decide +kernel)
private theorem p10833062683 : Nat.Prime 10833062683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (138885419, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p138885419 .nil)))) (by decide +kernel)
private theorem p10833062761 : Nat.Prime 10833062761 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (37, 1), (73, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p73 (.cons p857 .nil))))))) (by decide +kernel)
private theorem row26019 : Covered 26019 26020 :=
  one (certified_pair (j:=26019) (d:=39) p10833062683 p10833062761 (by decide +kernel))
private theorem p5416947689 : Nat.Prime 5416947689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (31, 1), (269, 1), (81199, 1)]) (.cons p2 (.cons p31 (.cons p269 (.cons p81199 .nil)))) (by decide +kernel)
private theorem p10833895379 : Nat.Prime 10833895379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5416947689, 1)]) (.cons p2 (.cons p5416947689 .nil)) (by decide +kernel)
private theorem p10833895409 : Nat.Prime 10833895409 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (37, 1), (43, 1), (163, 1), (373, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p43 (.cons p163 (.cons p373 .nil)))))) (by decide +kernel)
private theorem row26020 : Covered 26020 26021 :=
  one (certified_pair (j:=26020) (d:=15) p10833895379 p10833895409 (by decide +kernel))
private theorem p6473 : Nat.Prime 6473 :=
  certified_prime (a:=3) (f:=[(2, 3), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p836917 : Nat.Prime 836917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (97, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p719 .nil)))) (by decide +kernel)
private theorem p10834727483 : Nat.Prime 10834727483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6473, 1), (836917, 1)]) (.cons p2 (.cons p6473 (.cons p836917 .nil))) (by decide +kernel)
private theorem p9203 : Nat.Prime 9203 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p43 (.cons p107 .nil))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p12263 : Nat.Prime 12263 :=
  certified_prime (a:=5) (f:=[(2, 1), (6131, 1)]) (.cons p2 (.cons p6131 .nil)) (by decide +kernel)
private theorem p24527 : Nat.Prime 24527 :=
  certified_prime (a:=5) (f:=[(2, 1), (12263, 1)]) (.cons p2 (.cons p12263 .nil)) (by decide +kernel)
private theorem p147163 : Nat.Prime 147163 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (24527, 1)]) (.cons p2 (.cons p3 (.cons p24527 .nil))) (by decide +kernel)
private theorem p10834728713 : Nat.Prime 10834728713 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (9203, 1), (147163, 1)]) (.cons p2 (.cons p9203 (.cons p147163 .nil))) (by decide +kernel)
private theorem row26021 : Covered 26021 26022 :=
  one (certified_pair (j:=26021) (d:=615) p10834727483 p10834728713 (by decide +kernel))
private theorem p105907 : Nat.Prime 105907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p929 .nil)))) (by decide +kernel)
private theorem p2965397 : Nat.Prime 2965397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (105907, 1)]) (.cons p2 (.cons p7 (.cons p105907 .nil))) (by decide +kernel)
private theorem p10835560639 : Nat.Prime 10835560639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (29, 1), (2965397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p2965397 .nil))))) (by decide +kernel)
private theorem p74761 : Nat.Prime 74761 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 .nil))))) (by decide +kernel)
private theorem p14802679 : Nat.Prime 14802679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (74761, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p74761 .nil)))) (by decide +kernel)
private theorem p10835561029 : Nat.Prime 10835561029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (14802679, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p14802679 .nil)))) (by decide +kernel)
private theorem row26022 : Covered 26022 26023 :=
  one (certified_pair (j:=26022) (d:=195) p10835560639 p10835561029 (by decide +kernel))
private theorem p30829 : Nat.Prime 30829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 .nil)))) (by decide +kernel)
private theorem p216727871 : Nat.Prime 216727871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (19, 1), (37, 1), (30829, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p37 (.cons p30829 .nil))))) (by decide +kernel)
private theorem p10836393551 : Nat.Prime 10836393551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (216727871, 1)]) (.cons p2 (.cons p5 (.cons p216727871 .nil))) (by decide +kernel)
private theorem p46399 : Nat.Prime 46399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p10836393653 : Nat.Prime 10836393653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (439, 1), (46399, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p439 (.cons p46399 .nil))))) (by decide +kernel)
private theorem row26023 : Covered 26023 26024 :=
  one (certified_pair (j:=26023) (d:=51) p10836393551 p10836393653 (by decide +kernel))
private theorem p10837226291 : Nat.Prime 10837226291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (71, 1), (383, 1), (3623, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p71 (.cons p383 (.cons p3623 .nil)))))) (by decide +kernel)
private theorem p10837226513 : Nat.Prime 10837226513 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (7, 2), (31, 1), (151, 1), (2953, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p151 (.cons p2953 .nil))))) (by decide +kernel)
private theorem row26024 : Covered 26024 26025 :=
  one (certified_pair (j:=26024) (d:=111) p10837226291 p10837226513 (by decide +kernel))
private theorem p252001 : Nat.Prime 252001 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p10838059009 : Nat.Prime 10838059009 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 11), (3, 1), (7, 1), (252001, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p252001 .nil)))) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p95070697 : Nat.Prime 95070697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (61, 1), (9277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p9277 .nil))))) (by decide +kernel)
private theorem p10838059459 : Nat.Prime 10838059459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (95070697, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p95070697 .nil)))) (by decide +kernel)
private theorem row26025 : Covered 26025 26026 :=
  one (certified_pair (j:=26025) (d:=225) p10838059009 p10838059459 (by decide +kernel))
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p269651 : Nat.Prime 269651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (5393, 1)]) (.cons p2 (.cons p5 (.cons p5393 .nil))) (by decide +kernel)
private theorem p10838891597 : Nat.Prime 10838891597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (773, 1), (269651, 1)]) (.cons p2 (.cons p13 (.cons p773 (.cons p269651 .nil)))) (by decide +kernel)
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p30137 : Nat.Prime 30137 :=
  certified_prime (a:=3) (f:=[(2, 3), (3767, 1)]) (.cons p2 (.cons p3767 .nil)) (by decide +kernel)
private theorem p179827 : Nat.Prime 179827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p43 .nil))))) (by decide +kernel)
private theorem p10838892599 : Nat.Prime 10838892599 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (30137, 1), (179827, 1)]) (.cons p2 (.cons p30137 (.cons p179827 .nil))) (by decide +kernel)
private theorem row26026 : Covered 26026 26027 :=
  one (certified_pair (j:=26026) (d:=501) p10838891597 p10838892599 (by decide +kernel))
private theorem p1083972499 : Nat.Prime 1083972499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (37, 1), (67, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p37 (.cons p67 (.cons p359 .nil))))))) (by decide +kernel)
private theorem p10839724991 : Nat.Prime 10839724991 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (1083972499, 1)]) (.cons p2 (.cons p5 (.cons p1083972499 .nil))) (by decide +kernel)
private theorem p52057 : Nat.Prime 52057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p10839724997 : Nat.Prime 10839724997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (52057, 2)]) (.cons p2 (.cons p52057 .nil)) (by decide +kernel)
private theorem row26027 : Covered 26027 26028 :=
  one (certified_pair (j:=26027) (d:=3) p10839724991 p10839724997 (by decide +kernel))
private theorem p10840557571 : Nat.Prime 10840557571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (29, 1), (43, 2), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 (.cons p43 (.cons p293 .nil))))))) (by decide +kernel)
private theorem p10840558273 : Nat.Prime 10840558273 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (47, 1), (113, 1), (10631, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p113 (.cons p10631 .nil))))) (by decide +kernel)
private theorem row26028 : Covered 26028 26029 :=
  one (certified_pair (j:=26028) (d:=351) p10840557571 p10840558273 (by decide +kernel))
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p26237 : Nat.Prime 26237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (937, 1)]) (.cons p2 (.cons p7 (.cons p937 .nil))) (by decide +kernel)
private theorem p10841390771 : Nat.Prime 10841390771 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (5903, 1), (26237, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5903 (.cons p26237 .nil))))) (by decide +kernel)
private theorem p2171753 : Nat.Prime 2171753 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p677586937 : Nat.Prime 677586937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (2171753, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2171753 .nil)))) (by decide +kernel)
private theorem p10841390993 : Nat.Prime 10841390993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (677586937, 1)]) (.cons p2 (.cons p677586937 .nil)) (by decide +kernel)
private theorem row26029 : Covered 26029 26030 :=
  one (certified_pair (j:=26029) (d:=111) p10841390771 p10841390993 (by decide +kernel))
private theorem p50195477 : Nat.Prime 50195477 :=
  certified_prime (a:=3) (f:=[(2, 2), (23, 1), (337, 1), (1619, 1)]) (.cons p2 (.cons p23 (.cons p337 (.cons p1619 .nil)))) (by decide +kernel)
private theorem p2710555759 : Nat.Prime 2710555759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (50195477, 1)]) (.cons p2 (.cons p3 (.cons p50195477 .nil))) (by decide +kernel)
private theorem p10842223037 : Nat.Prime 10842223037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2710555759, 1)]) (.cons p2 (.cons p2710555759 .nil)) (by decide +kernel)
private theorem p40699 : Nat.Prime 40699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p976777 : Nat.Prime 976777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (40699, 1)]) (.cons p2 (.cons p3 (.cons p40699 .nil))) (by decide +kernel)
private theorem p1084222471 : Nat.Prime 1084222471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (976777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p976777 .nil))))) (by decide +kernel)
private theorem p10842224711 : Nat.Prime 10842224711 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (1084222471, 1)]) (.cons p2 (.cons p5 (.cons p1084222471 .nil))) (by decide +kernel)
private theorem row26030 : Covered 26030 26031 :=
  one (certified_pair (j:=26030) (d:=837) p10842223037 p10842224711 (by decide +kernel))
private theorem p95114527 : Nat.Prime 95114527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (103, 1), (11839, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 (.cons p11839 .nil))))) (by decide +kernel)
private theorem p10843056079 : Nat.Prime 10843056079 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (95114527, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p95114527 .nil)))) (by decide +kernel)
private theorem p183581 : Nat.Prime 183581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p137 .nil)))) (by decide +kernel)
private theorem p367163 : Nat.Prime 367163 :=
  certified_prime (a:=2) (f:=[(2, 1), (183581, 1)]) (.cons p2 (.cons p183581 .nil)) (by decide +kernel)
private theorem p10843057717 : Nat.Prime 10843057717 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (107, 1), (367163, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 (.cons p367163 .nil))))) (by decide +kernel)
private theorem row26031 : Covered 26031 26032 :=
  one (certified_pair (j:=26031) (d:=819) p10843056079 p10843057717 (by decide +kernel))
private theorem p15121 : Nat.Prime 15121 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p695567 : Nat.Prime 695567 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (15121, 1)]) (.cons p2 (.cons p23 (.cons p15121 .nil))) (by decide +kernel)
private theorem p10843889531 : Nat.Prime 10843889531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1559, 1), (695567, 1)]) (.cons p2 (.cons p5 (.cons p1559 (.cons p695567 .nil)))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p123226027 : Nat.Prime 123226027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (109, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p109 (.cons p2447 .nil)))))) (by decide +kernel)
private theorem p10843890377 : Nat.Prime 10843890377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (123226027, 1)]) (.cons p2 (.cons p11 (.cons p123226027 .nil))) (by decide +kernel)
private theorem row26032 : Covered 26032 26033 :=
  one (certified_pair (j:=26032) (d:=423) p10843889531 p10843890377 (by decide +kernel))
private theorem p1790149 : Nat.Prime 1790149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (241, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p619 .nil)))) (by decide +kernel)
private theorem p10844722643 : Nat.Prime 10844722643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (233, 1), (1790149, 1)]) (.cons p2 (.cons p13 (.cons p233 (.cons p1790149 .nil)))) (by decide +kernel)
private theorem p153521 : Nat.Prime 153521 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (19, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p101 .nil)))) (by decide +kernel)
private theorem p10844723441 : Nat.Prime 10844723441 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (883, 1), (153521, 1)]) (.cons p2 (.cons p5 (.cons p883 (.cons p153521 .nil)))) (by decide +kernel)
private theorem row26033 : Covered 26033 26034 :=
  one (certified_pair (j:=26033) (d:=399) p10844722643 p10844723441 (by decide +kernel))
private theorem p3048217 : Nat.Prime 3048217 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (107, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p10845556087 : Nat.Prime 10845556087 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (593, 1), (3048217, 1)]) (.cons p2 (.cons p3 (.cons p593 (.cons p3048217 .nil)))) (by decide +kernel)
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p16736969 : Nat.Prime 16736969 :=
  certified_prime (a:=3) (f:=[(2, 3), (241, 1), (8681, 1)]) (.cons p2 (.cons p241 (.cons p8681 .nil))) (by decide +kernel)
private theorem p33473939 : Nat.Prime 33473939 :=
  certified_prime (a:=2) (f:=[(2, 1), (16736969, 1)]) (.cons p2 (.cons p16736969 .nil)) (by decide +kernel)
private theorem p10845556237 : Nat.Prime 10845556237 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 4), (33473939, 1)]) (.cons p2 (.cons p3 (.cons p33473939 .nil))) (by decide +kernel)
private theorem row26034 : Covered 26034 26035 :=
  one (certified_pair (j:=26034) (d:=75) p10845556087 p10845556237 (by decide +kernel))
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p67789927 : Nat.Prime 67789927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (241, 1), (5209, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p5209 .nil)))) (by decide +kernel)
private theorem p10846388321 : Nat.Prime 10846388321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (67789927, 1)]) (.cons p2 (.cons p5 (.cons p67789927 .nil))) (by decide +kernel)
private theorem p362707 : Nat.Prime 362707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p991 .nil)))) (by decide +kernel)
private theorem p60934777 : Nat.Prime 60934777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (362707, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p362707 .nil)))) (by decide +kernel)
private theorem p10846390307 : Nat.Prime 10846390307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (89, 1), (60934777, 1)]) (.cons p2 (.cons p89 (.cons p60934777 .nil))) (by decide +kernel)
private theorem row26035 : Covered 26035 26036 :=
  one (certified_pair (j:=26035) (d:=993) p10846388321 p10846390307 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p10847221547 : Nat.Prime 10847221547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (109, 1), (1669, 1), (4259, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p1669 (.cons p4259 .nil))))) (by decide +kernel)
private theorem p633599 : Nat.Prime 633599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (167, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p271 .nil)))) (by decide +kernel)
private theorem p1267199 : Nat.Prime 1267199 :=
  certified_prime (a:=13) (f:=[(2, 1), (633599, 1)]) (.cons p2 (.cons p633599 .nil)) (by decide +kernel)
private theorem p1355902931 : Nat.Prime 1355902931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (107, 1), (1267199, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p1267199 .nil)))) (by decide +kernel)
private theorem p10847223449 : Nat.Prime 10847223449 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1355902931, 1)]) (.cons p2 (.cons p1355902931 .nil)) (by decide +kernel)
private theorem row26036 : Covered 26036 26037 :=
  one (certified_pair (j:=26036) (d:=951) p10847221547 p10847223449 (by decide +kernel))
private theorem p1490527 : Nat.Prime 1490527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (4871, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4871 .nil)))) (by decide +kernel)
private theorem p10848055507 : Nat.Prime 10848055507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1213, 1), (1490527, 1)]) (.cons p2 (.cons p3 (.cons p1213 (.cons p1490527 .nil)))) (by decide +kernel)
private theorem p10848055921 : Nat.Prime 10848055921 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 2), (71, 1), (3767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p71 (.cons p3767 .nil)))))) (by decide +kernel)
private theorem row26037 : Covered 26037 26038 :=
  one (certified_pair (j:=26037) (d:=207) p10848055507 p10848055921 (by decide +kernel))
private theorem p77839 : Nat.Prime 77839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12973, 1)]) (.cons p2 (.cons p3 (.cons p12973 .nil))) (by decide +kernel)
private theorem p1356111059 : Nat.Prime 1356111059 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (281, 1), (77839, 1)]) (.cons p2 (.cons p31 (.cons p281 (.cons p77839 .nil)))) (by decide +kernel)
private theorem p10848888473 : Nat.Prime 10848888473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1356111059, 1)]) (.cons p2 (.cons p1356111059 .nil)) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p10848889451 : Nat.Prime 10848889451 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (131, 1), (151, 1), (1567, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p131 (.cons p151 (.cons p1567 .nil)))))) (by decide +kernel)
private theorem row26038 : Covered 26038 26039 :=
  one (certified_pair (j:=26038) (d:=489) p10848888473 p10848889451 (by decide +kernel))
private theorem p10849722101 : Nat.Prime 10849722101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 2), (1063, 1), (2083, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1063 (.cons p2083 .nil))))) (by decide +kernel)
private theorem p10849722383 : Nat.Prime 10849722383 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (73, 1), (79, 1), (163, 1), (199, 1)]) (.cons p2 (.cons p29 (.cons p73 (.cons p79 (.cons p163 (.cons p199 .nil)))))) (by decide +kernel)
private theorem row26039 : Covered 26039 26040 :=
  one (certified_pair (j:=26039) (d:=141) p10849722101 p10849722383 (by decide +kernel))
private theorem p50234053 : Nat.Prime 50234053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (263, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p263 (.cons p1447 .nil))))) (by decide +kernel)
private theorem p602808637 : Nat.Prime 602808637 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (50234053, 1)]) (.cons p2 (.cons p3 (.cons p50234053 .nil))) (by decide +kernel)
private theorem p10850555467 : Nat.Prime 10850555467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (602808637, 1)]) (.cons p2 (.cons p3 (.cons p602808637 .nil))) (by decide +kernel)
private theorem p90421297 : Nat.Prime 90421297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (31, 1), (8681, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p8681 .nil))))) (by decide +kernel)
private theorem p10850555641 : Nat.Prime 10850555641 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (90421297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p90421297 .nil)))) (by decide +kernel)
private theorem row26040 : Covered 26040 26041 :=
  one (certified_pair (j:=26040) (d:=87) p10850555467 p10850555641 (by decide +kernel))
private theorem p387549601 : Nat.Prime 387549601 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 2), (31, 1), (5209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p5209 .nil))))) (by decide +kernel)
private theorem p10851388829 : Nat.Prime 10851388829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (387549601, 1)]) (.cons p2 (.cons p7 (.cons p387549601 .nil))) (by decide +kernel)
private theorem p10851388967 : Nat.Prime 10851388967 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (11, 1), (17, 1), (79, 2), (4649, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p79 (.cons p4649 .nil))))) (by decide +kernel)
private theorem row26041 : Covered 26041 26042 :=
  one (certified_pair (j:=26041) (d:=69) p10851388829 p10851388967 (by decide +kernel))
private theorem p17053 : Nat.Prime 17053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p318191 : Nat.Prime 318191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (677, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p677 .nil)))) (by decide +kernel)
private theorem p10852222247 : Nat.Prime 10852222247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17053, 1), (318191, 1)]) (.cons p2 (.cons p17053 (.cons p318191 .nil))) (by decide +kernel)
private theorem p67447 : Nat.Prime 67447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1249, 1)]) (.cons p2 (.cons p3 (.cons p1249 .nil))) (by decide +kernel)
private theorem p10852222301 : Nat.Prime 10852222301 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 2), (1609, 1), (67447, 1)]) (.cons p2 (.cons p5 (.cons p1609 (.cons p67447 .nil)))) (by decide +kernel)
private theorem row26042 : Covered 26042 26043 :=
  one (certified_pair (j:=26042) (d:=27) p10852222247 p10852222301 (by decide +kernel))
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p8374271 : Nat.Prime 8374271 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (193, 1), (4339, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p4339 .nil)))) (by decide +kernel)
private theorem p1808842537 : Nat.Prime 1808842537 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (8374271, 1)]) (.cons p2 (.cons p3 (.cons p8374271 .nil))) (by decide +kernel)
private theorem p10853055223 : Nat.Prime 10853055223 :=
  certified_prime_with_fuel (fuel:=34) (a:=31) (f:=[(2, 1), (3, 1), (1808842537, 1)]) (.cons p2 (.cons p3 (.cons p1808842537 .nil))) (by decide +kernel)
private theorem p199211 : Nat.Prime 199211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (1811, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p398423 : Nat.Prime 398423 :=
  certified_prime (a:=5) (f:=[(2, 1), (199211, 1)]) (.cons p2 (.cons p199211 .nil)) (by decide +kernel)
private theorem p796847 : Nat.Prime 796847 :=
  certified_prime (a:=5) (f:=[(2, 1), (398423, 1)]) (.cons p2 (.cons p398423 .nil)) (by decide +kernel)
private theorem p10853056141 : Nat.Prime 10853056141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (227, 1), (796847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 (.cons p796847 .nil))))) (by decide +kernel)
private theorem row26043 : Covered 26043 26044 :=
  one (certified_pair (j:=26043) (d:=459) p10853055223 p10853056141 (by decide +kernel))
private theorem p542694431 : Nat.Prime 542694431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (47, 1), (61, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p47 (.cons p61 (.cons p823 .nil)))))) (by decide +kernel)
private theorem p10853888621 : Nat.Prime 10853888621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (542694431, 1)]) (.cons p2 (.cons p5 (.cons p542694431 .nil))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p6468349 : Nat.Prime 6468349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (97, 1), (5557, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p5557 .nil)))) (by decide +kernel)
private theorem p10853889623 : Nat.Prime 10853889623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (839, 1), (6468349, 1)]) (.cons p2 (.cons p839 (.cons p6468349 .nil))) (by decide +kernel)
private theorem row26044 : Covered 26044 26045 :=
  one (certified_pair (j:=26044) (d:=501) p10853888621 p10853889623 (by decide +kernel))
private theorem p10854722117 : Nat.Prime 10854722117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (37, 1), (149, 1), (3701, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p149 (.cons p3701 .nil)))))) (by decide +kernel)
private theorem p50723 : Nat.Prime 50723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3623, 1)]) (.cons p2 (.cons p7 (.cons p3623 .nil))) (by decide +kernel)
private theorem p10144601 : Nat.Prime 10144601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (50723, 1)]) (.cons p2 (.cons p5 (.cons p50723 .nil))) (by decide +kernel)
private theorem p10854723071 : Nat.Prime 10854723071 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (107, 1), (10144601, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p10144601 .nil)))) (by decide +kernel)
private theorem row26045 : Covered 26045 26046 :=
  one (certified_pair (j:=26045) (d:=477) p10854722117 p10854723071 (by decide +kernel))
private theorem p9791 : Nat.Prime 9791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p201028813 : Nat.Prime 201028813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (59, 1), (9791, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 (.cons p9791 .nil))))) (by decide +kernel)
private theorem p10855555903 : Nat.Prime 10855555903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 3), (201028813, 1)]) (.cons p2 (.cons p3 (.cons p201028813 .nil))) (by decide +kernel)
private theorem p56681 : Nat.Prime 56681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1133621 : Nat.Prime 1133621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (56681, 1)]) (.cons p2 (.cons p5 (.cons p56681 .nil))) (by decide +kernel)
private theorem p6801727 : Nat.Prime 6801727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1133621, 1)]) (.cons p2 (.cons p3 (.cons p1133621 .nil))) (by decide +kernel)
private theorem p10855556293 : Nat.Prime 10855556293 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (6801727, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p6801727 .nil))))) (by decide +kernel)
private theorem row26046 : Covered 26046 26047 :=
  one (certified_pair (j:=26046) (d:=195) p10855555903 p10855556293 (by decide +kernel))
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p13249 : Nat.Prime 13249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p10856389589 : Nat.Prime 10856389589 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (1693, 1), (13249, 1)]) (.cons p2 (.cons p11 (.cons p1693 (.cons p13249 .nil)))) (by decide +kernel)
private theorem p27277361 : Nat.Prime 27277361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (139, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p139 (.cons p223 .nil))))) (by decide +kernel)
private theorem p10856389679 : Nat.Prime 10856389679 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (199, 1), (27277361, 1)]) (.cons p2 (.cons p199 (.cons p27277361 .nil))) (by decide +kernel)
private theorem row26047 : Covered 26047 26048 :=
  one (certified_pair (j:=26047) (d:=45) p10856389589 p10856389679 (by decide +kernel))
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p147073 : Nat.Prime 147073 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p10857223007 : Nat.Prime 10857223007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (5273, 1), (147073, 1)]) (.cons p2 (.cons p7 (.cons p5273 (.cons p147073 .nil)))) (by decide +kernel)
private theorem p25969 : Nat.Prime 25969 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p10857223397 : Nat.Prime 10857223397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (127, 1), (823, 1), (25969, 1)]) (.cons p2 (.cons p127 (.cons p823 (.cons p25969 .nil)))) (by decide +kernel)
private theorem row26048 : Covered 26048 26049 :=
  one (certified_pair (j:=26048) (d:=195) p10857223007 p10857223397 (by decide +kernel))
private theorem p43969 : Nat.Prime 43969 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p10858056613 : Nat.Prime 10858056613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (1583, 1), (43969, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1583 (.cons p43969 .nil))))) (by decide +kernel)
private theorem p42787 : Nat.Prime 42787 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (2377, 1)]) (.cons p2 (.cons p3 (.cons p2377 .nil))) (by decide +kernel)
private theorem p10858056991 : Nat.Prime 10858056991 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (769, 1), (42787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p769 (.cons p42787 .nil)))))) (by decide +kernel)
private theorem row26049 : Covered 26049 26050 :=
  one (certified_pair (j:=26049) (d:=189) p10858056613 p10858056991 (by decide +kernel))
private theorem p6563 : Nat.Prime 6563 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p10858890407 : Nat.Prime 10858890407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (6563, 1), (9091, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p6563 (.cons p9091 .nil))))) (by decide +kernel)
private theorem p49358593 : Nat.Prime 49358593 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 3), (37, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p193 .nil)))) (by decide +kernel)
private theorem p10858890461 : Nat.Prime 10858890461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (49358593, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p49358593 .nil)))) (by decide +kernel)
private theorem row26050 : Covered 26050 26051 :=
  one (certified_pair (j:=26050) (d:=27) p10858890407 p10858890461 (by decide +kernel))
private theorem p678732751 : Nat.Prime 678732751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 3), (193, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p521 .nil))))) (by decide +kernel)
private theorem p10859724017 : Nat.Prime 10859724017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (678732751, 1)]) (.cons p2 (.cons p678732751 .nil)) (by decide +kernel)
private theorem p777583 : Nat.Prime 777583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (3323, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3323 .nil)))) (by decide +kernel)
private theorem p10859724179 : Nat.Prime 10859724179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6983, 1), (777583, 1)]) (.cons p2 (.cons p6983 (.cons p777583 .nil))) (by decide +kernel)
private theorem row26051 : Covered 26051 26052 :=
  one (certified_pair (j:=26051) (d:=81) p10859724017 p10859724179 (by decide +kernel))
private theorem p35353 : Nat.Prime 35353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p141413 : Nat.Prime 141413 :=
  certified_prime (a:=2) (f:=[(2, 2), (35353, 1)]) (.cons p2 (.cons p35353 .nil)) (by decide +kernel)
private theorem p282827 : Nat.Prime 282827 :=
  certified_prime (a:=2) (f:=[(2, 1), (141413, 1)]) (.cons p2 (.cons p141413 .nil)) (by decide +kernel)
private theorem p226261601 : Nat.Prime 226261601 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (282827, 1)]) (.cons p2 (.cons p5 (.cons p282827 .nil))) (by decide +kernel)
private theorem p10860556849 : Nat.Prime 10860556849 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (226261601, 1)]) (.cons p2 (.cons p3 (.cons p226261601 .nil))) (by decide +kernel)
private theorem p77081 : Nat.Prime 77081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10860558739 : Nat.Prime 10860558739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (1021, 1), (77081, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1021 (.cons p77081 .nil))))) (by decide +kernel)
private theorem row26052 : Covered 26052 26053 :=
  one (certified_pair (j:=26052) (d:=945) p10860556849 p10860558739 (by decide +kernel))
private theorem p10861391201 : Nat.Prime 10861391201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 2), (11, 1), (23, 1), (103, 1), (521, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p103 (.cons p521 .nil)))))) (by decide +kernel)
private theorem p10861391843 : Nat.Prime 10861391843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (67, 1), (571, 1), (2897, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p571 (.cons p2897 .nil))))) (by decide +kernel)
private theorem row26053 : Covered 26053 26054 :=
  one (certified_pair (j:=26053) (d:=321) p10861391201 p10861391843 (by decide +kernel))
private theorem p14920639 : Nat.Prime 14920639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (131, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p131 (.cons p463 .nil))))) (by decide +kernel)
private theorem p775873229 : Nat.Prime 775873229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (14920639, 1)]) (.cons p2 (.cons p13 (.cons p14920639 .nil))) (by decide +kernel)
private theorem p10862225207 : Nat.Prime 10862225207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (775873229, 1)]) (.cons p2 (.cons p7 (.cons p775873229 .nil))) (by decide +kernel)
private theorem p26053 : Nat.Prime 26053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p63152473 : Nat.Prime 63152473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (101, 1), (26053, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p26053 .nil)))) (by decide +kernel)
private theorem p10862225357 : Nat.Prime 10862225357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 1), (63152473, 1)]) (.cons p2 (.cons p43 (.cons p63152473 .nil))) (by decide +kernel)
private theorem row26054 : Covered 26054 26055 :=
  one (certified_pair (j:=26054) (d:=75) p10862225207 p10862225357 (by decide +kernel))
private theorem p314161 : Nat.Prime 314161 :=
  certified_prime (a:=37) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p10863059059 : Nat.Prime 10863059059 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 2), (17, 1), (113, 1), (314161, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 (.cons p314161 .nil))))) (by decide +kernel)
private theorem p283601 : Nat.Prime 283601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (709, 1)]) (.cons p2 (.cons p5 (.cons p709 .nil))) (by decide +kernel)
private theorem p1701607 : Nat.Prime 1701607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283601, 1)]) (.cons p2 (.cons p3 (.cons p283601 .nil))) (by decide +kernel)
private theorem p10863059089 : Nat.Prime 10863059089 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (1701607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1701607 .nil))))) (by decide +kernel)
private theorem row26055 : Covered 26055 26056 :=
  one (certified_pair (j:=26055) (d:=15) p10863059059 p10863059089 (by decide +kernel))
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p154211 : Nat.Prime 154211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2203, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2203 .nil)))) (by decide +kernel)
private theorem p308423 : Nat.Prime 308423 :=
  certified_prime (a:=5) (f:=[(2, 1), (154211, 1)]) (.cons p2 (.cons p154211 .nil)) (by decide +kernel)
private theorem p22823303 : Nat.Prime 22823303 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (308423, 1)]) (.cons p2 (.cons p37 (.cons p308423 .nil))) (by decide +kernel)
private theorem p10863892229 : Nat.Prime 10863892229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (22823303, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p22823303 .nil)))) (by decide +kernel)
private theorem p2715973391 : Nat.Prime 2715973391 :=
  certified_prime (a:=34) (f:=[(2, 1), (5, 1), (13, 1), (79, 1), (373, 1), (709, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 (.cons p373 (.cons p709 .nil)))))) (by decide +kernel)
private theorem p5431946783 : Nat.Prime 5431946783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2715973391, 1)]) (.cons p2 (.cons p2715973391 .nil)) (by decide +kernel)
private theorem p10863893567 : Nat.Prime 10863893567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5431946783, 1)]) (.cons p2 (.cons p5431946783 .nil)) (by decide +kernel)
private theorem row26056 : Covered 26056 26057 :=
  one (certified_pair (j:=26056) (d:=669) p10863892229 p10863893567 (by decide +kernel))
private theorem p48953 : Nat.Prime 48953 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (211, 1)]) (.cons p2 (.cons p29 (.cons p211 .nil))) (by decide +kernel)
private theorem p10864726727 : Nat.Prime 10864726727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (83, 1), (191, 1), (48953, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p191 (.cons p48953 .nil))))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p145757 : Nat.Prime 145757 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2803, 1)]) (.cons p2 (.cons p13 (.cons p2803 .nil))) (by decide +kernel)
private theorem p10864726781 : Nat.Prime 10864726781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (3727, 1), (145757, 1)]) (.cons p2 (.cons p5 (.cons p3727 (.cons p145757 .nil)))) (by decide +kernel)
private theorem row26057 : Covered 26057 26058 :=
  one (certified_pair (j:=26057) (d:=27) p10864726727 p10864726781 (by decide +kernel))
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10865560141 : Nat.Prime 10865560141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (31, 1), (683, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p683 (.cons p2851 .nil)))))) (by decide +kernel)
private theorem p880801 : Nat.Prime 880801 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p367 .nil)))) (by decide +kernel)
private theorem p1810926857 : Nat.Prime 1810926857 :=
  certified_prime (a:=3) (f:=[(2, 3), (257, 1), (880801, 1)]) (.cons p2 (.cons p257 (.cons p880801 .nil))) (by decide +kernel)
private theorem p10865561143 : Nat.Prime 10865561143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1810926857, 1)]) (.cons p2 (.cons p3 (.cons p1810926857 .nil))) (by decide +kernel)
private theorem row26058 : Covered 26058 26059 :=
  one (certified_pair (j:=26058) (d:=501) p10865560141 p10865561143 (by decide +kernel))
private theorem p10368697 : Nat.Prime 10368697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (167, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 (.cons p199 .nil))))) (by decide +kernel)
private theorem p10866394457 : Nat.Prime 10866394457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (131, 1), (10368697, 1)]) (.cons p2 (.cons p131 (.cons p10368697 .nil))) (by decide +kernel)
private theorem p2338871 : Nat.Prime 2338871 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (23, 1), (10169, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p10169 .nil)))) (by decide +kernel)
private theorem p10866394667 : Nat.Prime 10866394667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (101, 1), (2338871, 1)]) (.cons p2 (.cons p23 (.cons p101 (.cons p2338871 .nil)))) (by decide +kernel)
private theorem row26059 : Covered 26059 26060 :=
  one (certified_pair (j:=26059) (d:=105) p10866394457 p10866394667 (by decide +kernel))
private theorem p2058967 : Nat.Prime 2058967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p419 .nil))))) (by decide +kernel)
private theorem p10867227827 : Nat.Prime 10867227827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (29, 1), (2058967, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p2058967 .nil))))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p137909 : Nat.Prime 137909 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1499, 1)]) (.cons p2 (.cons p23 (.cons p1499 .nil))) (by decide +kernel)
private theorem p10867229201 : Nat.Prime 10867229201 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (5, 2), (197, 1), (137909, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p137909 .nil)))) (by decide +kernel)
private theorem row26060 : Covered 26060 26061 :=
  one (certified_pair (j:=26060) (d:=687) p10867227827 p10867229201 (by decide +kernel))
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p417649 : Nat.Prime 417649 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p113 .nil))))) (by decide +kernel)
private theorem p10868062279 : Nat.Prime 10868062279 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (4337, 1), (417649, 1)]) (.cons p2 (.cons p3 (.cons p4337 (.cons p417649 .nil)))) (by decide +kernel)
private theorem p10868062717 : Nat.Prime 10868062717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (103, 1), (433, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p433 (.cons p967 .nil)))))) (by decide +kernel)
private theorem row26061 : Covered 26061 26062 :=
  one (certified_pair (j:=26061) (d:=219) p10868062279 p10868062717 (by decide +kernel))
private theorem p37181 : Nat.Prime 37181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p74363 : Nat.Prime 74363 :=
  certified_prime (a:=2) (f:=[(2, 1), (37181, 1)]) (.cons p2 (.cons p37181 .nil)) (by decide +kernel)
private theorem p187394761 : Nat.Prime 187394761 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (74363, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p74363 .nil))))) (by decide +kernel)
private theorem p10868896139 : Nat.Prime 10868896139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (187394761, 1)]) (.cons p2 (.cons p29 (.cons p187394761 .nil))) (by decide +kernel)
private theorem p4691 : Nat.Prime 4691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p10868896889 : Nat.Prime 10868896889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (509, 1), (569, 1), (4691, 1)]) (.cons p2 (.cons p509 (.cons p569 (.cons p4691 .nil)))) (by decide +kernel)
private theorem row26062 : Covered 26062 26063 :=
  one (certified_pair (j:=26062) (d:=375) p10868896139 p10868896889 (by decide +kernel))
private theorem p23629849 : Nat.Prime 23629849 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (11, 2), (79, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 (.cons p103 .nil))))) (by decide +kernel)
private theorem p10869730541 : Nat.Prime 10869730541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (23629849, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p23629849 .nil)))) (by decide +kernel)
private theorem p13255769 : Nat.Prime 13255769 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (37, 1), (2357, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p2357 .nil)))) (by decide +kernel)
private theorem p5434865291 : Nat.Prime 5434865291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (13255769, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p13255769 .nil)))) (by decide +kernel)
private theorem p10869730583 : Nat.Prime 10869730583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5434865291, 1)]) (.cons p2 (.cons p5434865291 .nil)) (by decide +kernel)
private theorem row26063 : Covered 26063 26064 :=
  one (certified_pair (j:=26063) (d:=21) p10869730541 p10869730583 (by decide +kernel))
private theorem p10870563751 : Nat.Prime 10870563751 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 4), (863, 1), (3359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p863 (.cons p3359 .nil))))) (by decide +kernel)
private theorem p2072953 : Nat.Prime 2072953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (7, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p457 .nil)))) (by decide +kernel)
private theorem p10870565533 : Nat.Prime 10870565533 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (23, 1), (2072953, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p2072953 .nil))))) (by decide +kernel)
private theorem row26064 : Covered 26064 26065 :=
  one (certified_pair (j:=26064) (d:=891) p10870563751 p10870565533 (by decide +kernel))
private theorem p366287 : Nat.Prime 366287 :=
  certified_prime (a:=5) (f:=[(2, 1), (373, 1), (491, 1)]) (.cons p2 (.cons p373 (.cons p491 .nil))) (by decide +kernel)
private theorem p20512073 : Nat.Prime 20512073 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (366287, 1)]) (.cons p2 (.cons p7 (.cons p366287 .nil))) (by decide +kernel)
private theorem p10871398691 : Nat.Prime 10871398691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (20512073, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p20512073 .nil)))) (by decide +kernel)
private theorem p19984189 : Nat.Prime 19984189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (73, 1), (3259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p3259 .nil))))) (by decide +kernel)
private theorem p10871398817 : Nat.Prime 10871398817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (17, 1), (19984189, 1)]) (.cons p2 (.cons p17 (.cons p19984189 .nil))) (by decide +kernel)
private theorem row26065 : Covered 26065 26066 :=
  one (certified_pair (j:=26065) (d:=63) p10871398691 p10871398817 (by decide +kernel))
private theorem p9803 : Nat.Prime 9803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (29, 1)]) (.cons p2 (.cons p13 (.cons p29 .nil))) (by decide +kernel)
private theorem p69317 : Nat.Prime 69317 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10872232817 : Nat.Prime 10872232817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (9803, 1), (69317, 1)]) (.cons p2 (.cons p9803 (.cons p69317 .nil))) (by decide +kernel)
private theorem p10872232979 : Nat.Prime 10872232979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (67, 1), (107, 1), (613, 1), (1237, 1)]) (.cons p2 (.cons p67 (.cons p107 (.cons p613 (.cons p1237 .nil))))) (by decide +kernel)
private theorem row26066 : Covered 26066 26067 :=
  one (certified_pair (j:=26066) (d:=81) p10872232817 p10872232979 (by decide +kernel))
private theorem p26183 : Nat.Prime 26183 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p10873066777 : Nat.Prime 10873066777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 3), (13, 1), (26183, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p26183 .nil))))) (by decide +kernel)
private theorem p84701 : Nat.Prime 84701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10873067371 : Nat.Prime 10873067371 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (389, 1), (84701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p389 (.cons p84701 .nil)))))) (by decide +kernel)
private theorem row26067 : Covered 26067 26068 :=
  one (certified_pair (j:=26067) (d:=297) p10873066777 p10873067371 (by decide +kernel))
private theorem p48539 : Nat.Prime 48539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3467, 1)]) (.cons p2 (.cons p7 (.cons p3467 .nil))) (by decide +kernel)
private theorem p10873900937 : Nat.Prime 10873900937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (41, 1), (683, 1), (48539, 1)]) (.cons p2 (.cons p41 (.cons p683 (.cons p48539 .nil)))) (by decide +kernel)
private theorem p2793911 : Nat.Prime 2793911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (167, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p167 (.cons p239 .nil))))) (by decide +kernel)
private theorem p776707259 : Nat.Prime 776707259 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (2793911, 1)]) (.cons p2 (.cons p139 (.cons p2793911 .nil))) (by decide +kernel)
private theorem p10873901627 : Nat.Prime 10873901627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (776707259, 1)]) (.cons p2 (.cons p7 (.cons p776707259 .nil))) (by decide +kernel)
private theorem row26068 : Covered 26068 26069 :=
  one (certified_pair (j:=26068) (d:=345) p10873900937 p10873901627 (by decide +kernel))
private theorem p29453 : Nat.Prime 29453 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (199, 1)]) (.cons p2 (.cons p37 (.cons p199 .nil))) (by decide +kernel)
private theorem p58907 : Nat.Prime 58907 :=
  certified_prime (a:=2) (f:=[(2, 1), (29453, 1)]) (.cons p2 (.cons p29453 .nil)) (by decide +kernel)
private theorem p353443 : Nat.Prime 353443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (58907, 1)]) (.cons p2 (.cons p3 (.cons p58907 .nil))) (by decide +kernel)
private theorem p8482633 : Nat.Prime 8482633 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (353443, 1)]) (.cons p2 (.cons p3 (.cons p353443 .nil))) (by decide +kernel)
private theorem p10874735507 : Nat.Prime 10874735507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (641, 1), (8482633, 1)]) (.cons p2 (.cons p641 (.cons p8482633 .nil))) (by decide +kernel)
private theorem p97095853 : Nat.Prime 97095853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (19, 1), (2897, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p2897 .nil))))) (by decide +kernel)
private theorem p10874735537 : Nat.Prime 10874735537 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (7, 1), (97095853, 1)]) (.cons p2 (.cons p7 (.cons p97095853 .nil))) (by decide +kernel)
private theorem row26069 : Covered 26069 26070 :=
  one (certified_pair (j:=26069) (d:=15) p10874735507 p10874735537 (by decide +kernel))
private theorem p2157851 : Nat.Prime 2157851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (103, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p419 .nil)))) (by decide +kernel)
private theorem p17262809 : Nat.Prime 17262809 :=
  certified_prime (a:=3) (f:=[(2, 3), (2157851, 1)]) (.cons p2 (.cons p2157851 .nil)) (by decide +kernel)
private theorem p10875569671 : Nat.Prime 10875569671 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17262809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17262809 .nil))))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p29741 : Nat.Prime 29741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1487, 1)]) (.cons p2 (.cons p5 (.cons p1487 .nil))) (by decide +kernel)
private theorem p10875569917 : Nat.Prime 10875569917 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (31, 1), (983, 1), (29741, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p983 (.cons p29741 .nil))))) (by decide +kernel)
private theorem row26070 : Covered 26070 26071 :=
  one (certified_pair (j:=26070) (d:=123) p10875569671 p10875569917 (by decide +kernel))
private theorem p55291 : Nat.Prime 55291 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p97 .nil))))) (by decide +kernel)
private theorem p14817989 : Nat.Prime 14817989 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (55291, 1)]) (.cons p2 (.cons p67 (.cons p55291 .nil))) (by decide +kernel)
private theorem p10876403927 : Nat.Prime 10876403927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (367, 1), (14817989, 1)]) (.cons p2 (.cons p367 (.cons p14817989 .nil))) (by decide +kernel)
private theorem p19891 : Nat.Prime 19891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1989101 : Nat.Prime 1989101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19891, 1)]) (.cons p2 (.cons p5 (.cons p19891 .nil))) (by decide +kernel)
private theorem p10876404269 : Nat.Prime 10876404269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1367, 1), (1989101, 1)]) (.cons p2 (.cons p1367 (.cons p1989101 .nil))) (by decide +kernel)
private theorem row26071 : Covered 26071 26072 :=
  one (certified_pair (j:=26071) (d:=171) p10876403927 p10876404269 (by decide +kernel))
private theorem p10181 : Nat.Prime 10181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p509 .nil))) (by decide +kernel)
private theorem p24281 : Nat.Prime 24281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p607 .nil))) (by decide +kernel)
private theorem p48563 : Nat.Prime 48563 :=
  certified_prime (a:=2) (f:=[(2, 1), (24281, 1)]) (.cons p2 (.cons p24281 .nil)) (by decide +kernel)
private theorem p10877237867 : Nat.Prime 10877237867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (10181, 1), (48563, 1)]) (.cons p2 (.cons p11 (.cons p10181 (.cons p48563 .nil)))) (by decide +kernel)
private theorem p10877239001 : Nat.Prime 10877239001 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (5, 3), (2939, 1), (3701, 1)]) (.cons p2 (.cons p5 (.cons p2939 (.cons p3701 .nil)))) (by decide +kernel)
private theorem row26072 : Covered 26072 26073 :=
  one (certified_pair (j:=26072) (d:=567) p10877237867 p10877239001 (by decide +kernel))
private theorem p26513 : Nat.Prime 26513 :=
  certified_prime (a:=3) (f:=[(2, 4), (1657, 1)]) (.cons p2 (.cons p1657 .nil)) (by decide +kernel)
private theorem p10878071797 : Nat.Prime 10878071797 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 3), (29, 1), (131, 1), (26513, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p131 (.cons p26513 .nil))))) (by decide +kernel)
private theorem p9492211 : Nat.Prime 9492211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p61 .nil))))))) (by decide +kernel)
private theorem p10878073807 : Nat.Prime 10878073807 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (191, 1), (9492211, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p9492211 .nil)))) (by decide +kernel)
private theorem row26073 : Covered 26073 26074 :=
  one (certified_pair (j:=26073) (d:=1005) p10878071797 p10878073807 (by decide +kernel))
private theorem p49393 : Nat.Prime 49393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10878907037 : Nat.Prime 10878907037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (41, 1), (79, 1), (49393, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p79 (.cons p49393 .nil))))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p64489 : Nat.Prime 64489 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p2687 .nil))) (by decide +kernel)
private theorem p84347 : Nat.Prime 84347 :=
  certified_prime (a:=2) (f:=[(2, 1), (181, 1), (233, 1)]) (.cons p2 (.cons p181 (.cons p233 .nil))) (by decide +kernel)
private theorem p10878907367 : Nat.Prime 10878907367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (64489, 1), (84347, 1)]) (.cons p2 (.cons p64489 (.cons p84347 .nil))) (by decide +kernel)
private theorem row26074 : Covered 26074 26075 :=
  one (certified_pair (j:=26074) (d:=165) p10878907037 p10878907367 (by decide +kernel))
private theorem p10879741517 : Nat.Prime 10879741517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (71, 1), (211, 1), (701, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p71 (.cons p211 (.cons p701 .nil)))))) (by decide +kernel)
private theorem p10879741751 : Nat.Prime 10879741751 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 3), (23, 1), (43, 1), (79, 1), (557, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p43 (.cons p79 (.cons p557 .nil)))))) (by decide +kernel)
private theorem row26075 : Covered 26075 26076 :=
  one (certified_pair (j:=26075) (d:=117) p10879741517 p10879741751 (by decide +kernel))
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p1636669 : Nat.Prime 1636669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4133 .nil)))) (by decide +kernel)
private theorem p10880575513 : Nat.Prime 10880575513 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (277, 1), (1636669, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p1636669 .nil)))) (by decide +kernel)
private theorem p10880576683 : Nat.Prime 10880576683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (233, 1), (263, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p233 (.cons p263 (.cons p293 .nil)))))) (by decide +kernel)
private theorem row26076 : Covered 26076 26077 :=
  one (certified_pair (j:=26076) (d:=585) p10880575513 p10880576683 (by decide +kernel))
private theorem p83703157 : Nat.Prime 83703157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (103, 1), (241, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p241 (.cons p281 .nil))))) (by decide +kernel)
private theorem p10881410411 : Nat.Prime 10881410411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (83703157, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83703157 .nil)))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p15787 : Nat.Prime 15787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (877, 1)]) (.cons p2 (.cons p3 (.cons p877 .nil))) (by decide +kernel)
private theorem p1360176347 : Nat.Prime 1360176347 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1873, 1), (15787, 1)]) (.cons p2 (.cons p23 (.cons p1873 (.cons p15787 .nil)))) (by decide +kernel)
private theorem p10881410777 : Nat.Prime 10881410777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1360176347, 1)]) (.cons p2 (.cons p1360176347 .nil)) (by decide +kernel)
private theorem row26077 : Covered 26077 26078 :=
  one (certified_pair (j:=26077) (d:=183) p10881410411 p10881410777 (by decide +kernel))
private theorem p10882245083 : Nat.Prime 10882245083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (349, 1), (1123, 1), (13883, 1)]) (.cons p2 (.cons p349 (.cons p1123 (.cons p13883 .nil)))) (by decide +kernel)
private theorem p729373 : Nat.Prime 729373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p457 .nil))))) (by decide +kernel)
private theorem p10882245161 : Nat.Prime 10882245161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (373, 1), (729373, 1)]) (.cons p2 (.cons p5 (.cons p373 (.cons p729373 .nil)))) (by decide +kernel)
private theorem row26078 : Covered 26078 26079 :=
  one (certified_pair (j:=26078) (d:=39) p10882245083 p10882245161 (by decide +kernel))
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p10883079391 : Nat.Prime 10883079391 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (263, 1), (307, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 (.cons p307 (.cons p4493 .nil)))))) (by decide +kernel)
private theorem p33589753 : Nat.Prime 33589753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (23, 1), (8693, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p8693 .nil))))) (by decide +kernel)
private theorem p10883079973 : Nat.Prime 10883079973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 4), (33589753, 1)]) (.cons p2 (.cons p3 (.cons p33589753 .nil))) (by decide +kernel)
private theorem row26079 : Covered 26079 26080 :=
  one (certified_pair (j:=26079) (d:=291) p10883079391 p10883079973 (by decide +kernel))
private theorem p43597 : Nat.Prime 43597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p1046329 : Nat.Prime 1046329 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (43597, 1)]) (.cons p2 (.cons p3 (.cons p43597 .nil))) (by decide +kernel)
private theorem p10883914259 : Nat.Prime 10883914259 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (743, 1), (1046329, 1)]) (.cons p2 (.cons p7 (.cons p743 (.cons p1046329 .nil)))) (by decide +kernel)
private theorem p124291 : Nat.Prime 124291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1381 .nil)))) (by decide +kernel)
private theorem p10883914289 : Nat.Prime 10883914289 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (421, 1), (124291, 1)]) (.cons p2 (.cons p13 (.cons p421 (.cons p124291 .nil)))) (by decide +kernel)
private theorem row26080 : Covered 26080 26081 :=
  one (certified_pair (j:=26080) (d:=15) p10883914259 p10883914289 (by decide +kernel))
private theorem p8835023 : Nat.Prime 8835023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (67, 1), (9419, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p9419 .nil)))) (by decide +kernel)
private theorem p10884748337 : Nat.Prime 10884748337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (8835023, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p8835023 .nil)))) (by decide +kernel)
private theorem p138511 : Nat.Prime 138511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 6), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10526837 : Nat.Prime 10526837 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (138511, 1)]) (.cons p2 (.cons p19 (.cons p138511 .nil))) (by decide +kernel)
private theorem p10884749459 : Nat.Prime 10884749459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (47, 1), (10526837, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p10526837 .nil)))) (by decide +kernel)
private theorem row26081 : Covered 26081 26082 :=
  one (certified_pair (j:=26081) (d:=561) p10884748337 p10884749459 (by decide +kernel))
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p396041 : Nat.Prime 396041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (9901, 1)]) (.cons p2 (.cons p5 (.cons p9901 .nil))) (by decide +kernel)
private theorem p10885582927 : Nat.Prime 10885582927 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (509, 1), (396041, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p396041 .nil)))) (by decide +kernel)
private theorem p24359 : Nat.Prime 24359 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (641, 1)]) (.cons p2 (.cons p19 (.cons p641 .nil))) (by decide +kernel)
private theorem p341027 : Nat.Prime 341027 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (24359, 1)]) (.cons p2 (.cons p7 (.cons p24359 .nil))) (by decide +kernel)
private theorem p4774379 : Nat.Prime 4774379 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (341027, 1)]) (.cons p2 (.cons p7 (.cons p341027 .nil))) (by decide +kernel)
private theorem p181426403 : Nat.Prime 181426403 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (4774379, 1)]) (.cons p2 (.cons p19 (.cons p4774379 .nil))) (by decide +kernel)
private theorem p10885584181 : Nat.Prime 10885584181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (181426403, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181426403 .nil)))) (by decide +kernel)
private theorem row26082 : Covered 26082 26083 :=
  one (certified_pair (j:=26082) (d:=627) p10885582927 p10885584181 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p61854649 : Nat.Prime 61854649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1087, 1), (2371, 1)]) (.cons p2 (.cons p3 (.cons p1087 (.cons p2371 .nil)))) (by decide +kernel)
private theorem p1360802279 : Nat.Prime 1360802279 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (61854649, 1)]) (.cons p2 (.cons p11 (.cons p61854649 .nil))) (by decide +kernel)
private theorem p10886418233 : Nat.Prime 10886418233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1360802279, 1)]) (.cons p2 (.cons p1360802279 .nil)) (by decide +kernel)
private theorem p604801 : Nat.Prime 604801 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 3), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p43545673 : Nat.Prime 43545673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (604801, 1)]) (.cons p2 (.cons p3 (.cons p604801 .nil))) (by decide +kernel)
private theorem p10886418251 : Nat.Prime 10886418251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 3), (43545673, 1)]) (.cons p2 (.cons p5 (.cons p43545673 .nil))) (by decide +kernel)
private theorem row26083 : Covered 26083 26084 :=
  one (certified_pair (j:=26083) (d:=9) p10886418233 p10886418251 (by decide +kernel))
private theorem p117037 : Nat.Prime 117037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3251, 1)]) (.cons p2 (.cons p3 (.cons p3251 .nil))) (by decide +kernel)
private theorem p4213333 : Nat.Prime 4213333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (117037, 1)]) (.cons p2 (.cons p3 (.cons p117037 .nil))) (by decide +kernel)
private theorem p10887252473 : Nat.Prime 10887252473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (19, 1), (4213333, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p4213333 .nil)))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p62071 : Nat.Prime 62071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2069 .nil)))) (by decide +kernel)
private theorem p217745069 : Nat.Prime 217745069 :=
  certified_prime (a:=2) (f:=[(2, 2), (877, 1), (62071, 1)]) (.cons p2 (.cons p877 (.cons p62071 .nil))) (by decide +kernel)
private theorem p10887253451 : Nat.Prime 10887253451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (217745069, 1)]) (.cons p2 (.cons p5 (.cons p217745069 .nil))) (by decide +kernel)
private theorem row26084 : Covered 26084 26085 :=
  one (certified_pair (j:=26084) (d:=489) p10887252473 p10887253451 (by decide +kernel))
private theorem p253447 : Nat.Prime 253447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p797 .nil)))) (by decide +kernel)
private theorem p2534471 : Nat.Prime 2534471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (253447, 1)]) (.cons p2 (.cons p5 (.cons p253447 .nil))) (by decide +kernel)
private theorem p10888087417 : Nat.Prime 10888087417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (179, 1), (2534471, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p2534471 .nil)))) (by decide +kernel)
private theorem p3741611 : Nat.Prime 3741611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (293, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p1277 .nil)))) (by decide +kernel)
private theorem p10888088011 : Nat.Prime 10888088011 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (97, 1), (3741611, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p3741611 .nil))))) (by decide +kernel)
private theorem row26085 : Covered 26085 26086 :=
  one (certified_pair (j:=26085) (d:=297) p10888087417 p10888088011 (by decide +kernel))
private theorem p9839 : Nat.Prime 9839 :=
  certified_prime (a:=7) (f:=[(2, 1), (4919, 1)]) (.cons p2 (.cons p4919 .nil)) (by decide +kernel)
private theorem p78713 : Nat.Prime 78713 :=
  certified_prime (a:=3) (f:=[(2, 3), (9839, 1)]) (.cons p2 (.cons p9839 .nil)) (by decide +kernel)
private theorem p157427 : Nat.Prime 157427 :=
  certified_prime (a:=2) (f:=[(2, 1), (78713, 1)]) (.cons p2 (.cons p78713 .nil)) (by decide +kernel)
private theorem p944563 : Nat.Prime 944563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (157427, 1)]) (.cons p2 (.cons p3 (.cons p157427 .nil))) (by decide +kernel)
private theorem p247475507 : Nat.Prime 247475507 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (944563, 1)]) (.cons p2 (.cons p131 (.cons p944563 .nil))) (by decide +kernel)
private theorem p10888922309 : Nat.Prime 10888922309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (247475507, 1)]) (.cons p2 (.cons p11 (.cons p247475507 .nil))) (by decide +kernel)
private theorem p9739 : Nat.Prime 9739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p29423 : Nat.Prime 29423 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (313, 1)]) (.cons p2 (.cons p47 (.cons p313 .nil))) (by decide +kernel)
private theorem p10888922687 : Nat.Prime 10888922687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (9739, 1), (29423, 1)]) (.cons p2 (.cons p19 (.cons p9739 (.cons p29423 .nil)))) (by decide +kernel)
private theorem row26086 : Covered 26086 26087 :=
  one (certified_pair (j:=26086) (d:=189) p10888922309 p10888922687 (by decide +kernel))
private theorem p9433 : Nat.Prime 9433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p5444878529 : Nat.Prime 5444878529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (29, 1), (311, 1), (9433, 1)]) (.cons p2 (.cons p29 (.cons p311 (.cons p9433 .nil)))) (by decide +kernel)
private theorem p10889757059 : Nat.Prime 10889757059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5444878529, 1)]) (.cons p2 (.cons p5444878529 .nil)) (by decide +kernel)
private theorem p10889757569 : Nat.Prime 10889757569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (43, 1), (113, 1), (17509, 1)]) (.cons p2 (.cons p43 (.cons p113 (.cons p17509 .nil)))) (by decide +kernel)
private theorem row26087 : Covered 26087 26088 :=
  one (certified_pair (j:=26087) (d:=255) p10889757059 p10889757569 (by decide +kernel))
private theorem p2771143 : Nat.Prime 2771143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 3), (347, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p347 .nil)))) (by decide +kernel)
private theorem p10890591991 : Nat.Prime 10890591991 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (131, 1), (2771143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p2771143 .nil))))) (by decide +kernel)
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p13163 : Nat.Prime 13163 :=
  certified_prime (a:=2) (f:=[(2, 1), (6581, 1)]) (.cons p2 (.cons p6581 .nil)) (by decide +kernel)
private theorem p11491 : Nat.Prime 11491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p68947 : Nat.Prime 68947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11491, 1)]) (.cons p2 (.cons p3 (.cons p11491 .nil))) (by decide +kernel)
private theorem p10890592333 : Nat.Prime 10890592333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13163, 1), (68947, 1)]) (.cons p2 (.cons p3 (.cons p13163 (.cons p68947 .nil)))) (by decide +kernel)
private theorem row26088 : Covered 26088 26089 :=
  one (certified_pair (j:=26088) (d:=171) p10890591991 p10890592333 (by decide +kernel))
private theorem p3320557 : Nat.Prime 3320557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (53, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 (.cons p227 .nil))))) (by decide +kernel)
private theorem p10891426961 : Nat.Prime 10891426961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (41, 1), (3320557, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p3320557 .nil)))) (by decide +kernel)
private theorem p52177 : Nat.Prime 52177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p1087 .nil))) (by decide +kernel)
private theorem p76700191 : Nat.Prime 76700191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (52177, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p52177 .nil))))) (by decide +kernel)
private theorem p10891427123 : Nat.Prime 10891427123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (71, 1), (76700191, 1)]) (.cons p2 (.cons p71 (.cons p76700191 .nil))) (by decide +kernel)
private theorem row26089 : Covered 26089 26090 :=
  one (certified_pair (j:=26089) (d:=81) p10891426961 p10891427123 (by decide +kernel))
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p31013 : Nat.Prime 31013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7753, 1)]) (.cons p2 (.cons p7753 .nil)) (by decide +kernel)
private theorem p453844243 : Nat.Prime 453844243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (271, 1), (31013, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p31013 .nil)))) (by decide +kernel)
private theorem p2723065459 : Nat.Prime 2723065459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (453844243, 1)]) (.cons p2 (.cons p3 (.cons p453844243 .nil))) (by decide +kernel)
private theorem p10892261837 : Nat.Prime 10892261837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2723065459, 1)]) (.cons p2 (.cons p2723065459 .nil)) (by decide +kernel)
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p10892262071 : Nat.Prime 10892262071 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (149, 1), (1607, 1), (4549, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p1607 (.cons p4549 .nil))))) (by decide +kernel)
private theorem row26090 : Covered 26090 26091 :=
  one (certified_pair (j:=26090) (d:=117) p10892261837 p10892262071 (by decide +kernel))
private theorem p1005269 : Nat.Prime 1005269 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (31, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p67 .nil)))) (by decide +kernel)
private theorem p14073767 : Nat.Prime 14073767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1005269, 1)]) (.cons p2 (.cons p7 (.cons p1005269 .nil))) (by decide +kernel)
private theorem p10893095659 : Nat.Prime 10893095659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (43, 1), (14073767, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p14073767 .nil)))) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p81677 : Nat.Prime 81677 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (2917, 1)]) (.cons p2 (.cons p7 (.cons p2917 .nil))) (by decide +kernel)
private theorem p10893098137 : Nat.Prime 10893098137 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (5557, 1), (81677, 1)]) (.cons p2 (.cons p3 (.cons p5557 (.cons p81677 .nil)))) (by decide +kernel)
private theorem row26091 : Covered 26091 26092 :=
  one (certified_pair (j:=26091) (d:=1239) p10893095659 p10893098137 (by decide +kernel))
private theorem p8191 : Nat.Prime 8191 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p10893931709 : Nat.Prime 10893931709 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 1), (167, 1), (181, 1), (8191, 1)]) (.cons p2 (.cons p11 (.cons p167 (.cons p181 (.cons p8191 .nil))))) (by decide +kernel)
private theorem p1875677 : Nat.Prime 1875677 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1), (907, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p907 .nil)))) (by decide +kernel)
private theorem p495178729 : Nat.Prime 495178729 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (11, 1), (1875677, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1875677 .nil)))) (by decide +kernel)
private theorem p10893932039 : Nat.Prime 10893932039 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (495178729, 1)]) (.cons p2 (.cons p11 (.cons p495178729 .nil))) (by decide +kernel)
private theorem row26092 : Covered 26092 26093 :=
  one (certified_pair (j:=26092) (d:=165) p10893931709 p10893932039 (by decide +kernel))
private theorem p26501 : Nat.Prime 26501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p53003 : Nat.Prime 53003 :=
  certified_prime (a:=2) (f:=[(2, 1), (26501, 1)]) (.cons p2 (.cons p26501 .nil)) (by decide +kernel)
private theorem p10894766651 : Nat.Prime 10894766651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (4111, 1), (53003, 1)]) (.cons p2 (.cons p5 (.cons p4111 (.cons p53003 .nil)))) (by decide +kernel)
private theorem p18269 : Nat.Prime 18269 :=
  certified_prime (a:=2) (f:=[(2, 2), (4567, 1)]) (.cons p2 (.cons p4567 .nil)) (by decide +kernel)
private theorem p876913 : Nat.Prime 876913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (18269, 1)]) (.cons p2 (.cons p3 (.cons p18269 .nil))) (by decide +kernel)
private theorem p10894767113 : Nat.Prime 10894767113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1553, 1), (876913, 1)]) (.cons p2 (.cons p1553 (.cons p876913 .nil))) (by decide +kernel)
private theorem row26093 : Covered 26093 26094 :=
  one (certified_pair (j:=26093) (d:=231) p10894766651 p10894767113 (by decide +kernel))
private theorem p27739 : Nat.Prime 27739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 .nil)))) (by decide +kernel)
private theorem p10895601811 : Nat.Prime 10895601811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13093, 1), (27739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13093 (.cons p27739 .nil))))) (by decide +kernel)
private theorem p34981 : Nat.Prime 34981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p10895602033 : Nat.Prime 10895602033 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 3), (7, 1), (103, 1), (34981, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p34981 .nil))))) (by decide +kernel)
private theorem row26094 : Covered 26094 26095 :=
  one (certified_pair (j:=26094) (d:=111) p10895601811 p10895602033 (by decide +kernel))
private theorem p10896436679 : Nat.Prime 10896436679 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (127, 1), (1021, 1), (42017, 1)]) (.cons p2 (.cons p127 (.cons p1021 (.cons p42017 .nil)))) (by decide +kernel)
private theorem p435997 : Nat.Prime 435997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p367 .nil)))) (by decide +kernel)
private theorem p38367737 : Nat.Prime 38367737 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (435997, 1)]) (.cons p2 (.cons p11 (.cons p435997 .nil))) (by decide +kernel)
private theorem p10896437309 : Nat.Prime 10896437309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (71, 1), (38367737, 1)]) (.cons p2 (.cons p71 (.cons p38367737 .nil))) (by decide +kernel)
private theorem row26095 : Covered 26095 26096 :=
  one (certified_pair (j:=26095) (d:=315) p10896436679 p10896437309 (by decide +kernel))
private theorem p806369 : Nat.Prime 806369 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1), (223, 1)]) (.cons p2 (.cons p113 (.cons p223 .nil))) (by decide +kernel)
private theorem p10897270667 : Nat.Prime 10897270667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (233, 1), (806369, 1)]) (.cons p2 (.cons p29 (.cons p233 (.cons p806369 .nil)))) (by decide +kernel)
private theorem p1629377 : Nat.Prime 1629377 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (3637, 1)]) (.cons p2 (.cons p7 (.cons p3637 .nil))) (by decide +kernel)
private theorem p71692589 : Nat.Prime 71692589 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1629377, 1)]) (.cons p2 (.cons p11 (.cons p1629377 .nil))) (by decide +kernel)
private theorem p10897273529 : Nat.Prime 10897273529 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 1), (71692589, 1)]) (.cons p2 (.cons p19 (.cons p71692589 .nil))) (by decide +kernel)
private theorem row26096 : Covered 26096 26097 :=
  one (certified_pair (j:=26096) (d:=1431) p10897270667 p10897273529 (by decide +kernel))
private theorem p54941 : Nat.Prime 54941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1098821 : Nat.Prime 1098821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (54941, 1)]) (.cons p2 (.cons p5 (.cons p54941 .nil))) (by decide +kernel)
private theorem p10898106679 : Nat.Prime 10898106679 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (29, 1), (1098821, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p1098821 .nil))))) (by decide +kernel)
private theorem p53422097 : Nat.Prime 53422097 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (36691, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p36691 .nil)))) (by decide +kernel)
private theorem p10898107789 : Nat.Prime 10898107789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (53422097, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53422097 .nil)))) (by decide +kernel)
private theorem row26097 : Covered 26097 26098 :=
  one (certified_pair (j:=26097) (d:=555) p10898106679 p10898107789 (by decide +kernel))
private theorem p11933 : Nat.Prime 11933 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (157, 1)]) (.cons p2 (.cons p19 (.cons p157 .nil))) (by decide +kernel)
private theorem p1599023 : Nat.Prime 1599023 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (11933, 1)]) (.cons p2 (.cons p67 (.cons p11933 .nil))) (by decide +kernel)
private theorem p9594139 : Nat.Prime 9594139 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (1599023, 1)]) (.cons p2 (.cons p3 (.cons p1599023 .nil))) (by decide +kernel)
private theorem p1362367739 : Nat.Prime 1362367739 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (9594139, 1)]) (.cons p2 (.cons p71 (.cons p9594139 .nil))) (by decide +kernel)
private theorem p10898941913 : Nat.Prime 10898941913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1362367739, 1)]) (.cons p2 (.cons p1362367739 .nil)) (by decide +kernel)
private theorem p82499 : Nat.Prime 82499 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (19, 1), (167, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p167 .nil)))) (by decide +kernel)
private theorem p10898942891 : Nat.Prime 10898942891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (1201, 1), (82499, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1201 (.cons p82499 .nil))))) (by decide +kernel)
private theorem row26098 : Covered 26098 26099 :=
  one (certified_pair (j:=26098) (d:=489) p10898941913 p10898942891 (by decide +kernel))
private theorem p415673 : Nat.Prime 415673 :=
  certified_prime (a:=3) (f:=[(2, 3), (223, 1), (233, 1)]) (.cons p2 (.cons p223 (.cons p233 .nil))) (by decide +kernel)
private theorem p10899777407 : Nat.Prime 10899777407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (1873, 1), (415673, 1)]) (.cons p2 (.cons p7 (.cons p1873 (.cons p415673 .nil)))) (by decide +kernel)
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p245071 : Nat.Prime 245071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p389 .nil))))) (by decide +kernel)
private theorem p10899777797 : Nat.Prime 10899777797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11119, 1), (245071, 1)]) (.cons p2 (.cons p11119 (.cons p245071 .nil))) (by decide +kernel)
private theorem row26099 : Covered 26099 26100 :=
  one (certified_pair (j:=26099) (d:=195) p10899777407 p10899777797 (by decide +kernel))
private theorem p52967 : Nat.Prime 52967 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (373, 1)]) (.cons p2 (.cons p71 (.cons p373 .nil))) (by decide +kernel)
private theorem p2648351 : Nat.Prime 2648351 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (52967, 1)]) (.cons p2 (.cons p5 (.cons p52967 .nil))) (by decide +kernel)
private theorem p10900612717 : Nat.Prime 10900612717 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 3), (2648351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2648351 .nil)))) (by decide +kernel)
private theorem p72670753 : Nat.Prime 72670753 :=
  certified_prime (a:=34) (f:=[(2, 5), (3, 2), (7, 1), (11, 1), (29, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p10900612951 : Nat.Prime 10900612951 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (72670753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p72670753 .nil)))) (by decide +kernel)
private theorem row26100 : Covered 26100 26101 :=
  one (certified_pair (j:=26100) (d:=117) p10900612717 p10900612951 (by decide +kernel))
private theorem p220169 : Nat.Prime 220169 :=
  certified_prime (a:=6) (f:=[(2, 3), (13, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p10901447867 : Nat.Prime 10901447867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (1303, 1), (220169, 1)]) (.cons p2 (.cons p19 (.cons p1303 (.cons p220169 .nil)))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p10853 : Nat.Prime 10853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1)]) (.cons p2 (.cons p2713 .nil)) (by decide +kernel)
private theorem p20338523 : Nat.Prime 20338523 :=
  certified_prime (a:=2) (f:=[(2, 1), (937, 1), (10853, 1)]) (.cons p2 (.cons p937 (.cons p10853 .nil))) (by decide +kernel)
private theorem p10901448329 : Nat.Prime 10901448329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (67, 1), (20338523, 1)]) (.cons p2 (.cons p67 (.cons p20338523 .nil))) (by decide +kernel)
private theorem row26101 : Covered 26101 26102 :=
  one (certified_pair (j:=26101) (d:=231) p10901447867 p10901448329 (by decide +kernel))
private theorem p167779 : Nat.Prime 167779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p239 .nil)))) (by decide +kernel)
private theorem p3020023 : Nat.Prime 3020023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (167779, 1)]) (.cons p2 (.cons p3 (.cons p167779 .nil))) (by decide +kernel)
private theorem p10902283031 : Nat.Prime 10902283031 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (19, 2), (3020023, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3020023 .nil)))) (by decide +kernel)
private theorem p16883 : Nat.Prime 16883 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (367, 1)]) (.cons p2 (.cons p23 (.cons p367 .nil))) (by decide +kernel)
private theorem p33767 : Nat.Prime 33767 :=
  certified_prime (a:=5) (f:=[(2, 1), (16883, 1)]) (.cons p2 (.cons p16883 .nil)) (by decide +kernel)
private theorem p10902283757 : Nat.Prime 10902283757 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (887, 1), (33767, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p887 (.cons p33767 .nil))))) (by decide +kernel)
private theorem row26102 : Covered 26102 26103 :=
  one (certified_pair (j:=26102) (d:=363) p10902283031 p10902283757 (by decide +kernel))
private theorem p247001 : Nat.Prime 247001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (13, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10903118143 : Nat.Prime 10903118143 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1051, 1), (247001, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1051 (.cons p247001 .nil))))) (by decide +kernel)
private theorem p327421 : Nat.Prime 327421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p107 .nil))))) (by decide +kernel)
private theorem p10903119301 : Nat.Prime 10903119301 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 2), (5, 2), (37, 1), (327421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p327421 .nil))))) (by decide +kernel)
private theorem row26103 : Covered 26103 26104 :=
  one (certified_pair (j:=26103) (d:=579) p10903118143 p10903119301 (by decide +kernel))
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p5659 : Nat.Prime 5659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p56591 : Nat.Prime 56591 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (5659, 1)]) (.cons p2 (.cons p5 (.cons p5659 .nil))) (by decide +kernel)
private theorem p10903953881 : Nat.Prime 10903953881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (4817, 1), (56591, 1)]) (.cons p2 (.cons p5 (.cons p4817 (.cons p56591 .nil)))) (by decide +kernel)
private theorem p399793 : Nat.Prime 399793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (8329, 1)]) (.cons p2 (.cons p3 (.cons p8329 .nil))) (by decide +kernel)
private theorem p10903954283 : Nat.Prime 10903954283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (1049, 1), (399793, 1)]) (.cons p2 (.cons p13 (.cons p1049 (.cons p399793 .nil)))) (by decide +kernel)
private theorem row26104 : Covered 26104 26105 :=
  one (certified_pair (j:=26104) (d:=201) p10903953881 p10903954283 (by decide +kernel))
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p2201209 : Nat.Prime 2201209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (41, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p10904789387 : Nat.Prime 10904789387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2477, 1), (2201209, 1)]) (.cons p2 (.cons p2477 (.cons p2201209 .nil))) (by decide +kernel)
private theorem p38945677 : Nat.Prime 38945677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (113, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p113 (.cons p373 .nil)))))) (by decide +kernel)
private theorem p10904789561 : Nat.Prime 10904789561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (38945677, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p38945677 .nil)))) (by decide +kernel)
private theorem row26105 : Covered 26105 26106 :=
  one (certified_pair (j:=26105) (d:=87) p10904789387 p10904789561 (by decide +kernel))
private theorem p13781 : Nat.Prime 13781 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4795789 : Nat.Prime 4795789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (13781, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p13781 .nil)))) (by decide +kernel)
private theorem p10905624187 : Nat.Prime 10905624187 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (379, 1), (4795789, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p4795789 .nil)))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p7701713 : Nat.Prime 7701713 :=
  certified_prime (a:=3) (f:=[(2, 4), (139, 1), (3463, 1)]) (.cons p2 (.cons p139 (.cons p3463 .nil))) (by decide +kernel)
private theorem p10905625609 : Nat.Prime 10905625609 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (59, 1), (7701713, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p7701713 .nil)))) (by decide +kernel)
private theorem row26106 : Covered 26106 26107 :=
  one (certified_pair (j:=26106) (d:=711) p10905624187 p10905625609 (by decide +kernel))
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p2291273 : Nat.Prime 2291273 :=
  certified_prime (a:=5) (f:=[(2, 3), (31, 1), (9239, 1)]) (.cons p2 (.cons p31 (.cons p9239 .nil))) (by decide +kernel)
private theorem p10906459481 : Nat.Prime 10906459481 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (17, 1), (2291273, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p2291273 .nil))))) (by decide +kernel)
private theorem p7429469 : Nat.Prime 7429469 :=
  certified_prime (a:=2) (f:=[(2, 2), (223, 1), (8329, 1)]) (.cons p2 (.cons p223 (.cons p8329 .nil))) (by decide +kernel)
private theorem p14858939 : Nat.Prime 14858939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7429469, 1)]) (.cons p2 (.cons p7429469 .nil)) (by decide +kernel)
private theorem p10906461227 : Nat.Prime 10906461227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (367, 1), (14858939, 1)]) (.cons p2 (.cons p367 (.cons p14858939 .nil))) (by decide +kernel)
private theorem row26107 : Covered 26107 26108 :=
  one (certified_pair (j:=26107) (d:=873) p10906459481 p10906461227 (by decide +kernel))
private theorem p162611 : Nat.Prime 162611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p101 .nil))))) (by decide +kernel)
private theorem p10907295437 : Nat.Prime 10907295437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (409, 1), (162611, 1)]) (.cons p2 (.cons p41 (.cons p409 (.cons p162611 .nil)))) (by decide +kernel)
private theorem p10907296247 : Nat.Prime 10907296247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (31, 1), (619, 1), (3691, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p31 (.cons p619 (.cons p3691 .nil)))))) (by decide +kernel)
private theorem row26108 : Covered 26108 26109 :=
  one (certified_pair (j:=26108) (d:=405) p10907295437 p10907296247 (by decide +kernel))
private theorem p25679 : Nat.Prime 25679 :=
  certified_prime (a:=11) (f:=[(2, 1), (37, 1), (347, 1)]) (.cons p2 (.cons p37 (.cons p347 .nil))) (by decide +kernel)
private theorem p10908131053 : Nat.Prime 10908131053 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (389, 1), (25679, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p389 (.cons p25679 .nil)))))) (by decide +kernel)
private theorem p10908131671 : Nat.Prime 10908131671 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (317, 1), (433, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 (.cons p433 (.cons p883 .nil)))))) (by decide +kernel)
private theorem row26109 : Covered 26109 26110 :=
  one (certified_pair (j:=26109) (d:=309) p10908131053 p10908131671 (by decide +kernel))
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p956759 : Nat.Prime 956759 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (157, 1), (277, 1)]) (.cons p2 (.cons p11 (.cons p157 (.cons p277 .nil)))) (by decide +kernel)
private theorem p10908966119 : Nat.Prime 10908966119 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5701, 1), (956759, 1)]) (.cons p2 (.cons p5701 (.cons p956759 .nil))) (by decide +kernel)
private theorem p10399 : Nat.Prime 10399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p1733 .nil))) (by decide +kernel)
private theorem p14662591 : Nat.Prime 14662591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (10399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p10399 .nil))))) (by decide +kernel)
private theorem p2727241927 : Nat.Prime 2727241927 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (14662591, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p14662591 .nil)))) (by decide +kernel)
private theorem p10908967709 : Nat.Prime 10908967709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2727241927, 1)]) (.cons p2 (.cons p2727241927 .nil)) (by decide +kernel)
private theorem row26110 : Covered 26110 26111 :=
  one (certified_pair (j:=26110) (d:=795) p10908966119 p10908967709 (by decide +kernel))
private theorem p80251 : Nat.Prime 80251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p10909802447 : Nat.Prime 10909802447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (101, 1), (673, 1), (80251, 1)]) (.cons p2 (.cons p101 (.cons p673 (.cons p80251 .nil)))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p10909802549 : Nat.Prime 10909802549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (151, 1), (2659, 1), (6793, 1)]) (.cons p2 (.cons p151 (.cons p2659 (.cons p6793 .nil)))) (by decide +kernel)
private theorem row26111 : Covered 26111 26112 :=
  one (certified_pair (j:=26111) (d:=51) p10909802447 p10909802549 (by decide +kernel))

theorem block25600 : Covered 25600 26112 :=
  (join (join (join (join (join (join (join (join (join row25600 row25601) (join row25602 row25603)) (join (join row25604 row25605) (join row25606 row25607))) (join (join (join row25608 row25609) (join row25610 row25611)) (join (join row25612 row25613) (join row25614 row25615)))) (join (join (join (join row25616 row25617) (join row25618 row25619)) (join (join row25620 row25621) (join row25622 row25623))) (join (join (join row25624 row25625) (join row25626 row25627)) (join (join row25628 row25629) (join row25630 row25631))))) (join (join (join (join (join row25632 row25633) (join row25634 row25635)) (join (join row25636 row25637) (join row25638 row25639))) (join (join (join row25640 row25641) (join row25642 row25643)) (join (join row25644 row25645) (join row25646 row25647)))) (join (join (join (join row25648 row25649) (join row25650 row25651)) (join (join row25652 row25653) (join row25654 row25655))) (join (join (join row25656 row25657) (join row25658 row25659)) (join (join row25660 row25661) (join row25662 row25663)))))) (join (join (join (join (join (join row25664 row25665) (join row25666 row25667)) (join (join row25668 row25669) (join row25670 row25671))) (join (join (join row25672 row25673) (join row25674 row25675)) (join (join row25676 row25677) (join row25678 row25679)))) (join (join (join (join row25680 row25681) (join row25682 row25683)) (join (join row25684 row25685) (join row25686 row25687))) (join (join (join row25688 row25689) (join row25690 row25691)) (join (join row25692 row25693) (join row25694 row25695))))) (join (join (join (join (join row25696 row25697) (join row25698 row25699)) (join (join row25700 row25701) (join row25702 row25703))) (join (join (join row25704 row25705) (join row25706 row25707)) (join (join row25708 row25709) (join row25710 row25711)))) (join (join (join (join row25712 row25713) (join row25714 row25715)) (join (join row25716 row25717) (join row25718 row25719))) (join (join (join row25720 row25721) (join row25722 row25723)) (join (join row25724 row25725) (join row25726 row25727))))))) (join (join (join (join (join (join (join row25728 row25729) (join row25730 row25731)) (join (join row25732 row25733) (join row25734 row25735))) (join (join (join row25736 row25737) (join row25738 row25739)) (join (join row25740 row25741) (join row25742 row25743)))) (join (join (join (join row25744 row25745) (join row25746 row25747)) (join (join row25748 row25749) (join row25750 row25751))) (join (join (join row25752 row25753) (join row25754 row25755)) (join (join row25756 row25757) (join row25758 row25759))))) (join (join (join (join (join row25760 row25761) (join row25762 row25763)) (join (join row25764 row25765) (join row25766 row25767))) (join (join (join row25768 row25769) (join row25770 row25771)) (join (join row25772 row25773) (join row25774 row25775)))) (join (join (join (join row25776 row25777) (join row25778 row25779)) (join (join row25780 row25781) (join row25782 row25783))) (join (join (join row25784 row25785) (join row25786 row25787)) (join (join row25788 row25789) (join row25790 row25791)))))) (join (join (join (join (join (join row25792 row25793) (join row25794 row25795)) (join (join row25796 row25797) (join row25798 row25799))) (join (join (join row25800 row25801) (join row25802 row25803)) (join (join row25804 row25805) (join row25806 row25807)))) (join (join (join (join row25808 row25809) (join row25810 row25811)) (join (join row25812 row25813) (join row25814 row25815))) (join (join (join row25816 row25817) (join row25818 row25819)) (join (join row25820 row25821) (join row25822 row25823))))) (join (join (join (join (join row25824 row25825) (join row25826 row25827)) (join (join row25828 row25829) (join row25830 row25831))) (join (join (join row25832 row25833) (join row25834 row25835)) (join (join row25836 row25837) (join row25838 row25839)))) (join (join (join (join row25840 row25841) (join row25842 row25843)) (join (join row25844 row25845) (join row25846 row25847))) (join (join (join row25848 row25849) (join row25850 row25851)) (join (join row25852 row25853) (join row25854 row25855)))))))) (join (join (join (join (join (join (join (join row25856 row25857) (join row25858 row25859)) (join (join row25860 row25861) (join row25862 row25863))) (join (join (join row25864 row25865) (join row25866 row25867)) (join (join row25868 row25869) (join row25870 row25871)))) (join (join (join (join row25872 row25873) (join row25874 row25875)) (join (join row25876 row25877) (join row25878 row25879))) (join (join (join row25880 row25881) (join row25882 row25883)) (join (join row25884 row25885) (join row25886 row25887))))) (join (join (join (join (join row25888 row25889) (join row25890 row25891)) (join (join row25892 row25893) (join row25894 row25895))) (join (join (join row25896 row25897) (join row25898 row25899)) (join (join row25900 row25901) (join row25902 row25903)))) (join (join (join (join row25904 row25905) (join row25906 row25907)) (join (join row25908 row25909) (join row25910 row25911))) (join (join (join row25912 row25913) (join row25914 row25915)) (join (join row25916 row25917) (join row25918 row25919)))))) (join (join (join (join (join (join row25920 row25921) (join row25922 row25923)) (join (join row25924 row25925) (join row25926 row25927))) (join (join (join row25928 row25929) (join row25930 row25931)) (join (join row25932 row25933) (join row25934 row25935)))) (join (join (join (join row25936 row25937) (join row25938 row25939)) (join (join row25940 row25941) (join row25942 row25943))) (join (join (join row25944 row25945) (join row25946 row25947)) (join (join row25948 row25949) (join row25950 row25951))))) (join (join (join (join (join row25952 row25953) (join row25954 row25955)) (join (join row25956 row25957) (join row25958 row25959))) (join (join (join row25960 row25961) (join row25962 row25963)) (join (join row25964 row25965) (join row25966 row25967)))) (join (join (join (join row25968 row25969) (join row25970 row25971)) (join (join row25972 row25973) (join row25974 row25975))) (join (join (join row25976 row25977) (join row25978 row25979)) (join (join row25980 row25981) (join row25982 row25983))))))) (join (join (join (join (join (join (join row25984 row25985) (join row25986 row25987)) (join (join row25988 row25989) (join row25990 row25991))) (join (join (join row25992 row25993) (join row25994 row25995)) (join (join row25996 row25997) (join row25998 row25999)))) (join (join (join (join row26000 row26001) (join row26002 row26003)) (join (join row26004 row26005) (join row26006 row26007))) (join (join (join row26008 row26009) (join row26010 row26011)) (join (join row26012 row26013) (join row26014 row26015))))) (join (join (join (join (join row26016 row26017) (join row26018 row26019)) (join (join row26020 row26021) (join row26022 row26023))) (join (join (join row26024 row26025) (join row26026 row26027)) (join (join row26028 row26029) (join row26030 row26031)))) (join (join (join (join row26032 row26033) (join row26034 row26035)) (join (join row26036 row26037) (join row26038 row26039))) (join (join (join row26040 row26041) (join row26042 row26043)) (join (join row26044 row26045) (join row26046 row26047)))))) (join (join (join (join (join (join row26048 row26049) (join row26050 row26051)) (join (join row26052 row26053) (join row26054 row26055))) (join (join (join row26056 row26057) (join row26058 row26059)) (join (join row26060 row26061) (join row26062 row26063)))) (join (join (join (join row26064 row26065) (join row26066 row26067)) (join (join row26068 row26069) (join row26070 row26071))) (join (join (join row26072 row26073) (join row26074 row26075)) (join (join row26076 row26077) (join row26078 row26079))))) (join (join (join (join (join row26080 row26081) (join row26082 row26083)) (join (join row26084 row26085) (join row26086 row26087))) (join (join (join row26088 row26089) (join row26090 row26091)) (join (join row26092 row26093) (join row26094 row26095)))) (join (join (join (join row26096 row26097) (join row26098 row26099)) (join (join row26100 row26101) (join row26102 row26103))) (join (join (join row26104 row26105) (join row26106 row26107)) (join (join row26108 row26109) (join row26110 row26111)))))))))

end Erdos470PrimePairs.Finite
