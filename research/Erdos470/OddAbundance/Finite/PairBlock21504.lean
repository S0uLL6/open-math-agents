module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p7399784437 : Nat.Prime 7399784437 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (71, 1), (193, 1), (4091, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 (.cons p193 (.cons p4091 .nil)))))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p272191 : Nat.Prime 272191 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p211 .nil))))) (by decide +kernel)
private theorem p7399784527 : Nat.Prime 7399784527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (197, 1), (272191, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p197 (.cons p272191 .nil))))) (by decide +kernel)
private theorem row21504 : Covered 21504 21505 :=
  one (certified_pair (j:=21504) (d:=45) p7399784437 p7399784527 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p4405043 : Nat.Prime 4405043 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (53, 1), (1433, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p61670603 : Nat.Prime 61670603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4405043, 1)]) (.cons p2 (.cons p7 (.cons p4405043 .nil))) (by decide +kernel)
private theorem p740047237 : Nat.Prime 740047237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61670603, 1)]) (.cons p2 (.cons p3 (.cons p61670603 .nil))) (by decide +kernel)
private theorem p7400472371 : Nat.Prime 7400472371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (740047237, 1)]) (.cons p2 (.cons p5 (.cons p740047237 .nil))) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p10627 : Nat.Prime 10627 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p35579197 : Nat.Prime 35579197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (31, 1), (10627, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p10627 .nil)))) (by decide +kernel)
private theorem p7400472977 : Nat.Prime 7400472977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (35579197, 1)]) (.cons p2 (.cons p13 (.cons p35579197 .nil))) (by decide +kernel)
private theorem row21505 : Covered 21505 21506 :=
  one (certified_pair (j:=21505) (d:=303) p7400472371 p7400472977 (by decide +kernel))
private theorem p18217 : Nat.Prime 18217 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p72869 : Nat.Prime 72869 :=
  certified_prime (a:=2) (f:=[(2, 2), (18217, 1)]) (.cons p2 (.cons p18217 .nil)) (by decide +kernel)
private theorem p3497713 : Nat.Prime 3497713 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (72869, 1)]) (.cons p2 (.cons p3 (.cons p72869 .nil))) (by decide +kernel)
private theorem p7401160709 : Nat.Prime 7401160709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 2), (3497713, 1)]) (.cons p2 (.cons p23 (.cons p3497713 .nil))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p50159 : Nat.Prime 50159 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (809, 1)]) (.cons p2 (.cons p31 (.cons p809 .nil))) (by decide +kernel)
private theorem p7401161087 : Nat.Prime 7401161087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (353, 1), (50159, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p353 (.cons p50159 .nil))))) (by decide +kernel)
private theorem row21506 : Covered 21506 21507 :=
  one (certified_pair (j:=21506) (d:=189) p7401160709 p7401161087 (by decide +kernel))
private theorem p27691 : Nat.Prime 27691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p71 .nil))))) (by decide +kernel)
private theorem p166147 : Nat.Prime 166147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (27691, 1)]) (.cons p2 (.cons p3 (.cons p27691 .nil))) (by decide +kernel)
private theorem p7401848851 : Nat.Prime 7401848851 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (5, 2), (11, 1), (166147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p166147 .nil))))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10651 : Nat.Prime 10651 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p8116063 : Nat.Prime 8116063 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (127, 1), (10651, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p10651 .nil)))) (by decide +kernel)
private theorem p7401849457 : Nat.Prime 7401849457 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (8116063, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p8116063 .nil)))) (by decide +kernel)
private theorem row21507 : Covered 21507 21508 :=
  one (certified_pair (j:=21507) (d:=303) p7401848851 p7401849457 (by decide +kernel))
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p48247 : Nat.Prime 48247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p7402537211 : Nat.Prime 7402537211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (229, 1), (48247, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p229 (.cons p48247 .nil))))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p65099 : Nat.Prime 65099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (269, 1)]) (.cons p2 (.cons p11 (.cons p269 .nil))) (by decide +kernel)
private theorem p40231183 : Nat.Prime 40231183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (65099, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p65099 .nil)))) (by decide +kernel)
private theorem p7402537673 : Nat.Prime 7402537673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (40231183, 1)]) (.cons p2 (.cons p23 (.cons p40231183 .nil))) (by decide +kernel)
private theorem row21508 : Covered 21508 21509 :=
  one (certified_pair (j:=21508) (d:=231) p7402537211 p7402537673 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7369 : Nat.Prime 7369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p221071 : Nat.Prime 221071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7369 .nil)))) (by decide +kernel)
private theorem p925403207 : Nat.Prime 925403207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (23, 1), (221071, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p221071 .nil))))) (by decide +kernel)
private theorem p7403225657 : Nat.Prime 7403225657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (925403207, 1)]) (.cons p2 (.cons p925403207 .nil)) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p36649633 : Nat.Prime 36649633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19, 1), (71, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p283 .nil))))) (by decide +kernel)
private theorem p7403225867 : Nat.Prime 7403225867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (36649633, 1)]) (.cons p2 (.cons p101 (.cons p36649633 .nil))) (by decide +kernel)
private theorem row21509 : Covered 21509 21510 :=
  one (certified_pair (j:=21509) (d:=105) p7403225657 p7403225867 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p110651 : Nat.Prime 110651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (2213, 1)]) (.cons p2 (.cons p5 (.cons p2213 .nil))) (by decide +kernel)
private theorem p221303 : Nat.Prime 221303 :=
  certified_prime (a:=5) (f:=[(2, 1), (110651, 1)]) (.cons p2 (.cons p110651 .nil)) (by decide +kernel)
private theorem p7403913169 : Nat.Prime 7403913169 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 4), (3, 1), (17, 1), (41, 1), (221303, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p221303 .nil))))) (by decide +kernel)
private theorem p242243 : Nat.Prime 242243 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 3), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1233985843 : Nat.Prime 1233985843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (283, 1), (242243, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p242243 .nil)))) (by decide +kernel)
private theorem p7403915059 : Nat.Prime 7403915059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1233985843, 1)]) (.cons p2 (.cons p3 (.cons p1233985843 .nil))) (by decide +kernel)
private theorem row21510 : Covered 21510 21511 :=
  one (certified_pair (j:=21510) (d:=945) p7403913169 p7403915059 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p8083627 : Nat.Prime 8083627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (23, 1), (3083, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p3083 .nil))))) (by decide +kernel)
private theorem p7404602333 : Nat.Prime 7404602333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (229, 1), (8083627, 1)]) (.cons p2 (.cons p229 (.cons p8083627 .nil))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p3702301331 : Nat.Prime 3702301331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (13, 1), (59, 1), (9851, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p59 (.cons p9851 .nil)))))) (by decide +kernel)
private theorem p7404602663 : Nat.Prime 7404602663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3702301331, 1)]) (.cons p2 (.cons p3702301331 .nil)) (by decide +kernel)
private theorem row21511 : Covered 21511 21512 :=
  one (certified_pair (j:=21511) (d:=165) p7404602333 p7404602663 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p8807 : Nat.Prime 8807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p581263 : Nat.Prime 581263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (8807, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8807 .nil)))) (by decide +kernel)
private theorem p284818871 : Nat.Prime 284818871 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (7, 2), (581263, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p581263 .nil)))) (by decide +kernel)
private theorem p7405290647 : Nat.Prime 7405290647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (284818871, 1)]) (.cons p2 (.cons p13 (.cons p284818871 .nil))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p166861 : Nat.Prime 166861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7405291181 : Nat.Prime 7405291181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (317, 1), (166861, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p317 (.cons p166861 .nil))))) (by decide +kernel)
private theorem row21512 : Covered 21512 21513 :=
  one (certified_pair (j:=21512) (d:=267) p7405290647 p7405291181 (by decide +kernel))
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p607147 : Nat.Prime 607147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2153 .nil)))) (by decide +kernel)
private theorem p7405979107 : Nat.Prime 7405979107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (107, 1), (607147, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107 (.cons p607147 .nil))))) (by decide +kernel)
private theorem p3673601 : Nat.Prime 3673601 :=
  certified_prime (a:=3) (f:=[(2, 9), (5, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p7405979617 : Nat.Prime 7405979617 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (3673601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3673601 .nil)))) (by decide +kernel)
private theorem row21513 : Covered 21513 21514 :=
  one (certified_pair (j:=21513) (d:=255) p7405979107 p7405979617 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p324143 : Nat.Prime 324143 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 2), (137, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p7406667551 : Nat.Prime 7406667551 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (5, 2), (457, 1), (324143, 1)]) (.cons p2 (.cons p5 (.cons p457 (.cons p324143 .nil)))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p48809 : Nat.Prime 48809 :=
  certified_prime (a:=3) (f:=[(2, 3), (6101, 1)]) (.cons p2 (.cons p6101 .nil)) (by decide +kernel)
private theorem p7406668133 : Nat.Prime 7406668133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (643, 1), (48809, 1)]) (.cons p2 (.cons p59 (.cons p643 (.cons p48809 .nil)))) (by decide +kernel)
private theorem row21514 : Covered 21514 21515 :=
  one (certified_pair (j:=21514) (d:=291) p7406667551 p7406668133 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p7407356027 : Nat.Prime 7407356027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (61, 1), (127, 1), (163, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p127 (.cons p163 (.cons p419 .nil)))))) (by decide +kernel)
private theorem p15431993 : Nat.Prime 15431993 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (101, 1), (269, 1)]) (.cons p2 (.cons p71 (.cons p101 (.cons p269 .nil)))) (by decide +kernel)
private theorem p185183917 : Nat.Prime 185183917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (15431993, 1)]) (.cons p2 (.cons p3 (.cons p15431993 .nil))) (by decide +kernel)
private theorem p7407356681 : Nat.Prime 7407356681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (185183917, 1)]) (.cons p2 (.cons p5 (.cons p185183917 .nil))) (by decide +kernel)
private theorem row21515 : Covered 21515 21516 :=
  one (certified_pair (j:=21515) (d:=327) p7407356027 p7407356681 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p41155801 : Nat.Prime 41155801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (41, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p239 .nil)))))) (by decide +kernel)
private theorem p1234674031 : Nat.Prime 1234674031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (41155801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41155801 .nil)))) (by decide +kernel)
private theorem p7408044187 : Nat.Prime 7408044187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1234674031, 1)]) (.cons p2 (.cons p3 (.cons p1234674031 .nil))) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1599319 : Nat.Prime 1599319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (4231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4231 .nil)))) (by decide +kernel)
private theorem p7408045609 : Nat.Prime 7408045609 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (193, 1), (1599319, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p1599319 .nil)))) (by decide +kernel)
private theorem row21516 : Covered 21516 21517 :=
  one (certified_pair (j:=21516) (d:=711) p7408044187 p7408045609 (by decide +kernel))
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p432349 : Nat.Prime 432349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (5147, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5147 .nil)))) (by decide +kernel)
private theorem p7782283 : Nat.Prime 7782283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (432349, 1)]) (.cons p2 (.cons p3 (.cons p432349 .nil))) (by decide +kernel)
private theorem p7408733417 : Nat.Prime 7408733417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (7782283, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p7782283 .nil)))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2322487 : Nat.Prime 2322487 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 3), (41, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1049 .nil)))) (by decide +kernel)
private theorem p7408733531 : Nat.Prime 7408733531 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (29, 1), (2322487, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p2322487 .nil))))) (by decide +kernel)
private theorem row21517 : Covered 21517 21518 :=
  one (certified_pair (j:=21517) (d:=57) p7408733417 p7408733531 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p39239 : Nat.Prime 39239 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (853, 1)]) (.cons p2 (.cons p23 (.cons p853 .nil))) (by decide +kernel)
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p23603 : Nat.Prime 23603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11801, 1)]) (.cons p2 (.cons p11801 .nil)) (by decide +kernel)
private theorem p47207 : Nat.Prime 47207 :=
  certified_prime (a:=5) (f:=[(2, 1), (23603, 1)]) (.cons p2 (.cons p23603 .nil)) (by decide +kernel)
private theorem p7409421893 : Nat.Prime 7409421893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (39239, 1), (47207, 1)]) (.cons p2 (.cons p39239 (.cons p47207 .nil))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p10939 : Nat.Prime 10939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p1823 .nil))) (by decide +kernel)
private theorem p740942227 : Nat.Prime 740942227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (53, 1), (71, 1), (10939, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p71 (.cons p10939 .nil))))) (by decide +kernel)
private theorem p7409422271 : Nat.Prime 7409422271 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (740942227, 1)]) (.cons p2 (.cons p5 (.cons p740942227 .nil))) (by decide +kernel)
private theorem row21518 : Covered 21518 21519 :=
  one (certified_pair (j:=21518) (d:=189) p7409421893 p7409422271 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p428677 : Nat.Prime 428677 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (139, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p257 .nil)))) (by decide +kernel)
private theorem p7410110623 : Nat.Prime 7410110623 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (67, 1), (428677, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p67 (.cons p428677 .nil))))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p38861 : Nat.Prime 38861 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p67 .nil)))) (by decide +kernel)
private theorem p77723 : Nat.Prime 77723 :=
  certified_prime (a:=2) (f:=[(2, 1), (38861, 1)]) (.cons p2 (.cons p38861 .nil)) (by decide +kernel)
private theorem p7410110821 : Nat.Prime 7410110821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (227, 1), (77723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p227 (.cons p77723 .nil)))))) (by decide +kernel)
private theorem row21519 : Covered 21519 21520 :=
  one (certified_pair (j:=21519) (d:=99) p7410110623 p7410110821 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p63377 : Nat.Prime 63377 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (233, 1)]) (.cons p2 (.cons p17 (.cons p233 .nil))) (by decide +kernel)
private theorem p3705399683 : Nat.Prime 3705399683 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1), (41, 1), (63377, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p41 (.cons p63377 .nil))))) (by decide +kernel)
private theorem p7410799367 : Nat.Prime 7410799367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3705399683, 1)]) (.cons p2 (.cons p3705399683 .nil)) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5471 : Nat.Prime 5471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p4464337 : Nat.Prime 4464337 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (5471, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5471 .nil)))) (by decide +kernel)
private theorem p7410799421 : Nat.Prime 7410799421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (83, 1), (4464337, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p4464337 .nil)))) (by decide +kernel)
private theorem row21520 : Covered 21520 21521 :=
  one (certified_pair (j:=21520) (d:=27) p7410799367 p7410799421 (by decide +kernel))
private theorem p54469 : Nat.Prime 54469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p161119303 : Nat.Prime 161119303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (29, 1), (54469, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p54469 .nil))))) (by decide +kernel)
private theorem p7411487939 : Nat.Prime 7411487939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (161119303, 1)]) (.cons p2 (.cons p23 (.cons p161119303 .nil))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7411488257 : Nat.Prime 7411488257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 9), (43, 1), (227, 1), (1483, 1)]) (.cons p2 (.cons p43 (.cons p227 (.cons p1483 .nil)))) (by decide +kernel)
private theorem row21521 : Covered 21521 21522 :=
  one (certified_pair (j:=21521) (d:=159) p7411487939 p7411488257 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1945453 : Nat.Prime 1945453 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (223, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p727 .nil)))) (by decide +kernel)
private theorem p7412175931 : Nat.Prime 7412175931 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (127, 1), (1945453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p1945453 .nil))))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p2782349 : Nat.Prime 2782349 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (97, 1), (101, 1)]) (.cons p2 (.cons p71 (.cons p97 (.cons p101 .nil)))) (by decide +kernel)
private theorem p7412177737 : Nat.Prime 7412177737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (37, 1), (2782349, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p2782349 .nil)))) (by decide +kernel)
private theorem row21522 : Covered 21522 21523 :=
  one (certified_pair (j:=21522) (d:=903) p7412175931 p7412177737 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p265961 : Nat.Prime 265961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (61, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p109 .nil)))) (by decide +kernel)
private theorem p7412864993 : Nat.Prime 7412864993 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (13, 1), (67, 1), (265961, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p265961 .nil)))) (by decide +kernel)
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p80953 : Nat.Prime 80953 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (3373, 1)]) (.cons p2 (.cons p3 (.cons p3373 .nil))) (by decide +kernel)
private theorem p7412866211 : Nat.Prime 7412866211 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (9157, 1), (80953, 1)]) (.cons p2 (.cons p5 (.cons p9157 (.cons p80953 .nil)))) (by decide +kernel)
private theorem row21523 : Covered 21523 21524 :=
  one (certified_pair (j:=21523) (d:=609) p7412864993 p7412866211 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p67369 : Nat.Prime 67369 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 .nil)))) (by decide +kernel)
private theorem p7413554237 : Nat.Prime 7413554237 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (41, 1), (61, 1), (67369, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p61 (.cons p67369 .nil))))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p419651 : Nat.Prime 419651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p109 .nil))))) (by decide +kernel)
private theorem p7413554567 : Nat.Prime 7413554567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 2), (73, 1), (419651, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p419651 .nil)))) (by decide +kernel)
private theorem row21524 : Covered 21524 21525 :=
  one (certified_pair (j:=21524) (d:=165) p7413554237 p7413554567 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p7414242991 : Nat.Prime 7414242991 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (1009, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p1009 (.cons p3181 .nil))))))) (by decide +kernel)
private theorem p26863201 : Nat.Prime 26863201 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 2), (5, 2), (7, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p7414243477 : Nat.Prime 7414243477 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 2), (3, 1), (23, 1), (26863201, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p26863201 .nil)))) (by decide +kernel)
private theorem row21525 : Covered 21525 21526 :=
  one (certified_pair (j:=21525) (d:=243) p7414242991 p7414243477 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p136711 : Nat.Prime 136711 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p7414931219 : Nat.Prime 7414931219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (577, 1), (136711, 1)]) (.cons p2 (.cons p47 (.cons p577 (.cons p136711 .nil)))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p7414932977 : Nat.Prime 7414932977 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (11, 1), (17, 1), (29, 1), (97, 1), (881, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p29 (.cons p97 (.cons p881 .nil)))))) (by decide +kernel)
private theorem row21526 : Covered 21526 21527 :=
  one (certified_pair (j:=21526) (d:=879) p7414931219 p7414932977 (by decide +kernel))
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p410383 : Nat.Prime 410383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3257 .nil)))) (by decide +kernel)
private theorem p7415620811 : Nat.Prime 7415620811 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (139, 1), (410383, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p139 (.cons p410383 .nil))))) (by decide +kernel)
private theorem p21529 : Nat.Prime 21529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p40302289 : Nat.Prime 40302289 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (13, 1), (21529, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p21529 .nil)))) (by decide +kernel)
private theorem p7415621177 : Nat.Prime 7415621177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (40302289, 1)]) (.cons p2 (.cons p23 (.cons p40302289 .nil))) (by decide +kernel)
private theorem row21527 : Covered 21527 21528 :=
  one (certified_pair (j:=21527) (d:=183) p7415620811 p7415621177 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p4789 : Nat.Prime 4789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1120627 : Nat.Prime 1120627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (4789, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4789 .nil)))) (by decide +kernel)
private theorem p7416309487 : Nat.Prime 7416309487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1103, 1), (1120627, 1)]) (.cons p2 (.cons p3 (.cons p1103 (.cons p1120627 .nil)))) (by decide +kernel)
private theorem p6271 : Nat.Prime 6271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p7416310357 : Nat.Prime 7416310357 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (13, 1), (19, 2), (6271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p6271 .nil)))))) (by decide +kernel)
private theorem row21528 : Covered 21528 21529 :=
  one (certified_pair (j:=21528) (d:=435) p7416309487 p7416310357 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p39043 : Nat.Prime 39043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p7416998711 : Nat.Prime 7416998711 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 2), (157, 1), (39043, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p157 (.cons p39043 .nil))))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p119737 : Nat.Prime 119737 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (1663, 1)]) (.cons p2 (.cons p3 (.cons p1663 .nil))) (by decide +kernel)
private theorem p718423 : Nat.Prime 718423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (119737, 1)]) (.cons p2 (.cons p3 (.cons p119737 .nil))) (by decide +kernel)
private theorem p7416999053 : Nat.Prime 7416999053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (89, 1), (718423, 1)]) (.cons p2 (.cons p29 (.cons p89 (.cons p718423 .nil)))) (by decide +kernel)
private theorem row21529 : Covered 21529 21530 :=
  one (certified_pair (j:=21529) (d:=171) p7416998711 p7416999053 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p2068513 : Nat.Prime 2068513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (29, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p743 .nil)))) (by decide +kernel)
private theorem p7417687619 : Nat.Prime 7417687619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (163, 1), (2068513, 1)]) (.cons p2 (.cons p11 (.cons p163 (.cons p2068513 .nil)))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p7417688129 : Nat.Prime 7417688129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (239, 1), (337, 1), (1439, 1)]) (.cons p2 (.cons p239 (.cons p337 (.cons p1439 .nil)))) (by decide +kernel)
private theorem row21530 : Covered 21530 21531 :=
  one (certified_pair (j:=21530) (d:=255) p7417687619 p7417688129 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p68279 : Nat.Prime 68279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (4877, 1)]) (.cons p2 (.cons p7 (.cons p4877 .nil))) (by decide +kernel)
private theorem p7418376793 : Nat.Prime 7418376793 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 3), (503, 1), (68279, 1)]) (.cons p2 (.cons p3 (.cons p503 (.cons p68279 .nil)))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p10941559 : Nat.Prime 10941559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (83, 1), (127, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p127 (.cons p173 .nil))))) (by decide +kernel)
private theorem p7418377003 : Nat.Prime 7418377003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (10941559, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p10941559 .nil)))) (by decide +kernel)
private theorem row21531 : Covered 21531 21532 :=
  one (certified_pair (j:=21531) (d:=105) p7418376793 p7418377003 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p12347 : Nat.Prime 12347 :=
  certified_prime (a:=2) (f:=[(2, 1), (6173, 1)]) (.cons p2 (.cons p6173 .nil)) (by decide +kernel)
private theorem p14322521 : Nat.Prime 14322521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (12347, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p12347 .nil)))) (by decide +kernel)
private theorem p7419065879 : Nat.Prime 7419065879 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (14322521, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p14322521 .nil)))) (by decide +kernel)
private theorem p29437 : Nat.Prime 29437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p223 .nil)))) (by decide +kernel)
private theorem p168615137 : Nat.Prime 168615137 :=
  certified_prime (a:=3) (f:=[(2, 5), (179, 1), (29437, 1)]) (.cons p2 (.cons p179 (.cons p29437 .nil))) (by decide +kernel)
private theorem p7419066029 : Nat.Prime 7419066029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (168615137, 1)]) (.cons p2 (.cons p11 (.cons p168615137 .nil))) (by decide +kernel)
private theorem row21532 : Covered 21532 21533 :=
  one (certified_pair (j:=21532) (d:=75) p7419065879 p7419066029 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7419754931 : Nat.Prime 7419754931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (2239, 1), (6763, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2239 (.cons p6763 .nil))))) (by decide +kernel)
private theorem p6301 : Nat.Prime 6301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6133 : Nat.Prime 6133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p73597 : Nat.Prime 73597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6133, 1)]) (.cons p2 (.cons p3 (.cons p6133 .nil))) (by decide +kernel)
private theorem p7419755153 : Nat.Prime 7419755153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (6301, 1), (73597, 1)]) (.cons p2 (.cons p6301 (.cons p73597 .nil))) (by decide +kernel)
private theorem row21533 : Covered 21533 21534 :=
  one (certified_pair (j:=21533) (d:=111) p7419754931 p7419755153 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p1873849 : Nat.Prime 1873849 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (163, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p479 .nil)))) (by decide +kernel)
private theorem p7420442041 : Nat.Prime 7420442041 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (1873849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1873849 .nil))))) (by decide +kernel)
private theorem p5659 : Nat.Prime 5659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3553853 : Nat.Prime 3553853 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (5659, 1)]) (.cons p2 (.cons p157 (.cons p5659 .nil))) (by decide +kernel)
private theorem p7107707 : Nat.Prime 7107707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3553853, 1)]) (.cons p2 (.cons p3553853 .nil)) (by decide +kernel)
private theorem p42646243 : Nat.Prime 42646243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7107707, 1)]) (.cons p2 (.cons p3 (.cons p7107707 .nil))) (by decide +kernel)
private theorem p7420446283 : Nat.Prime 7420446283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (42646243, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p42646243 .nil)))) (by decide +kernel)
private theorem row21534 : Covered 21534 21535 :=
  one (certified_pair (j:=21534) (d:=2121) p7420442041 p7420446283 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p7421132801 : Nat.Prime 7421132801 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 15), (5, 2), (9059, 1)]) (.cons p2 (.cons p5 (.cons p9059 .nil))) (by decide +kernel)
private theorem p10511521 : Nat.Prime 10511521 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (61, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p359 .nil))))) (by decide +kernel)
private theorem p7421133827 : Nat.Prime 7421133827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (353, 1), (10511521, 1)]) (.cons p2 (.cons p353 (.cons p10511521 .nil))) (by decide +kernel)
private theorem row21535 : Covered 21535 21536 :=
  one (certified_pair (j:=21535) (d:=513) p7421132801 p7421133827 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p18190741 : Nat.Prime 18190741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (113, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p2683 .nil))))) (by decide +kernel)
private theorem p218288893 : Nat.Prime 218288893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (18190741, 1)]) (.cons p2 (.cons p3 (.cons p18190741 .nil))) (by decide +kernel)
private theorem p7421822363 : Nat.Prime 7421822363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (218288893, 1)]) (.cons p2 (.cons p17 (.cons p218288893 .nil))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p946661 : Nat.Prime 946661 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p331 .nil))))) (by decide +kernel)
private theorem p18933221 : Nat.Prime 18933221 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (946661, 1)]) (.cons p2 (.cons p5 (.cons p946661 .nil))) (by decide +kernel)
private theorem p7421822633 : Nat.Prime 7421822633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (18933221, 1)]) (.cons p2 (.cons p7 (.cons p18933221 .nil))) (by decide +kernel)
private theorem row21536 : Covered 21536 21537 :=
  one (certified_pair (j:=21536) (d:=135) p7421822363 p7421822633 (by decide +kernel))
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p1237085281 : Nat.Prime 1237085281 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 2), (5, 1), (359, 1), (2393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 (.cons p2393 .nil))))) (by decide +kernel)
private theorem p7422511687 : Nat.Prime 7422511687 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1237085281, 1)]) (.cons p2 (.cons p3 (.cons p1237085281 .nil))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p38671 : Nat.Prime 38671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p7422511741 : Nat.Prime 7422511741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (457, 1), (38671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p457 (.cons p38671 .nil)))))) (by decide +kernel)
private theorem row21537 : Covered 21537 21538 :=
  one (certified_pair (j:=21537) (d:=27) p7422511687 p7422511741 (by decide +kernel))
private theorem p39709 : Nat.Prime 39709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p7423200461 : Nat.Prime 7423200461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (719, 1), (39709, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p719 (.cons p39709 .nil))))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p23311 : Nat.Prime 23311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p7423201463 : Nat.Prime 7423201463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (89, 1), (1789, 1), (23311, 1)]) (.cons p2 (.cons p89 (.cons p1789 (.cons p23311 .nil)))) (by decide +kernel)
private theorem row21538 : Covered 21538 21539 :=
  one (certified_pair (j:=21538) (d:=501) p7423200461 p7423201463 (by decide +kernel))
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p1153853 : Nat.Prime 1153853 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 3), (29, 2)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p7423890203 : Nat.Prime 7423890203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3217, 1), (1153853, 1)]) (.cons p2 (.cons p3217 (.cons p1153853 .nil))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p160969 : Nat.Prime 160969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p353 .nil)))) (by decide +kernel)
private theorem p7423890281 : Nat.Prime 7423890281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (1153, 1), (160969, 1)]) (.cons p2 (.cons p5 (.cons p1153 (.cons p160969 .nil)))) (by decide +kernel)
private theorem row21539 : Covered 21539 21540 :=
  one (certified_pair (j:=21539) (d:=39) p7423890203 p7423890281 (by decide +kernel))
private theorem p240371 : Nat.Prime 240371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (43, 2)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p412476637 : Nat.Prime 412476637 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (240371, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p240371 .nil))))) (by decide +kernel)
private theorem p7424579467 : Nat.Prime 7424579467 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (412476637, 1)]) (.cons p2 (.cons p3 (.cons p412476637 .nil))) (by decide +kernel)
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p14033 : Nat.Prime 14033 :=
  certified_prime (a:=3) (f:=[(2, 4), (877, 1)]) (.cons p2 (.cons p877 .nil)) (by decide +kernel)
private theorem p7424579641 : Nat.Prime 7424579641 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (4409, 1), (14033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4409 (.cons p14033 .nil))))) (by decide +kernel)
private theorem row21540 : Covered 21540 21541 :=
  one (certified_pair (j:=21540) (d:=87) p7424579467 p7424579641 (by decide +kernel))
private theorem p220021 : Nat.Prime 220021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p193 .nil))))) (by decide +kernel)
private theorem p7425268709 : Nat.Prime 7425268709 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (13, 1), (59, 1), (220021, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p59 (.cons p220021 .nil))))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3712634543 : Nat.Prime 3712634543 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (41, 1), (709, 1), (3361, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p709 (.cons p3361 .nil))))) (by decide +kernel)
private theorem p7425269087 : Nat.Prime 7425269087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3712634543, 1)]) (.cons p2 (.cons p3712634543 .nil)) (by decide +kernel)
private theorem row21541 : Covered 21541 21542 :=
  one (certified_pair (j:=21541) (d:=189) p7425268709 p7425269087 (by decide +kernel))
private theorem p218410537 : Nat.Prime 218410537 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (127, 1), (131, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p131 (.cons p547 .nil))))) (by decide +kernel)
private theorem p7425958259 : Nat.Prime 7425958259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (218410537, 1)]) (.cons p2 (.cons p17 (.cons p218410537 .nil))) (by decide +kernel)
private theorem p11497 : Nat.Prime 11497 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p7425958289 : Nat.Prime 7425958289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (73, 1), (79, 1), (11497, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p79 (.cons p11497 .nil))))) (by decide +kernel)
private theorem row21542 : Covered 21542 21543 :=
  one (certified_pair (j:=21542) (d:=15) p7425958259 p7425958289 (by decide +kernel))
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p112524961 : Nat.Prime 112524961 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (359, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 (.cons p653 .nil))))) (by decide +kernel)
private theorem p7426647427 : Nat.Prime 7426647427 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (112524961, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p112524961 .nil)))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p7426647937 : Nat.Prime 7426647937 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 7), (3, 2), (2087, 1), (3089, 1)]) (.cons p2 (.cons p3 (.cons p2087 (.cons p3089 .nil)))) (by decide +kernel)
private theorem row21543 : Covered 21543 21544 :=
  one (certified_pair (j:=21543) (d:=255) p7426647427 p7426647937 (by decide +kernel))
private theorem p122701 : Nat.Prime 122701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p409 .nil)))) (by decide +kernel)
private theorem p7427336933 : Nat.Prime 7427336933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (409, 1), (122701, 1)]) (.cons p2 (.cons p37 (.cons p409 (.cons p122701 .nil)))) (by decide +kernel)
private theorem p39091249 : Nat.Prime 39091249 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 4), (7, 1), (31, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p139 .nil))))) (by decide +kernel)
private theorem p7427337311 : Nat.Prime 7427337311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (39091249, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p39091249 .nil)))) (by decide +kernel)
private theorem row21544 : Covered 21544 21545 :=
  one (certified_pair (j:=21544) (d:=189) p7427336933 p7427337311 (by decide +kernel))
private theorem p9311 : Nat.Prime 9311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p111733 : Nat.Prime 111733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (9311, 1)]) (.cons p2 (.cons p3 (.cons p9311 .nil))) (by decide +kernel)
private theorem p446933 : Nat.Prime 446933 :=
  certified_prime (a:=2) (f:=[(2, 2), (111733, 1)]) (.cons p2 (.cons p111733 .nil)) (by decide +kernel)
private theorem p742802647 : Nat.Prime 742802647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1), (446933, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p446933 .nil)))) (by decide +kernel)
private theorem p7428026471 : Nat.Prime 7428026471 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (742802647, 1)]) (.cons p2 (.cons p5 (.cons p742802647 .nil))) (by decide +kernel)
private theorem p48679 : Nat.Prime 48679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p61 .nil))))) (by decide +kernel)
private theorem p9930517 : Nat.Prime 9930517 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 1), (17, 1), (48679, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p48679 .nil)))) (by decide +kernel)
private theorem p7428026717 : Nat.Prime 7428026717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (9930517, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p9930517 .nil)))) (by decide +kernel)
private theorem row21545 : Covered 21545 21546 :=
  one (certified_pair (j:=21545) (d:=123) p7428026471 p7428026717 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p253661 : Nat.Prime 253661 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (1153, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p7428716047 : Nat.Prime 7428716047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (1627, 1), (253661, 1)]) (.cons p2 (.cons p3 (.cons p1627 (.cons p253661 .nil)))) (by decide +kernel)
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p7428716149 : Nat.Prime 7428716149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (1753, 1), (7207, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1753 (.cons p7207 .nil))))) (by decide +kernel)
private theorem row21546 : Covered 21546 21547 :=
  one (certified_pair (j:=21546) (d:=51) p7428716047 p7428716149 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p7429404809 : Nat.Prime 7429404809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (43, 1), (853, 1), (3617, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p853 (.cons p3617 .nil))))) (by decide +kernel)
private theorem p149113 : Nat.Prime 149113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (19, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p109 .nil)))) (by decide +kernel)
private theorem p21472273 : Nat.Prime 21472273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (149113, 1)]) (.cons p2 (.cons p3 (.cons p149113 .nil))) (by decide +kernel)
private theorem p7429406459 : Nat.Prime 7429406459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (173, 1), (21472273, 1)]) (.cons p2 (.cons p173 (.cons p21472273 .nil))) (by decide +kernel)
private theorem row21547 : Covered 21547 21548 :=
  one (certified_pair (j:=21547) (d:=825) p7429404809 p7429406459 (by decide +kernel))
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p20412349 : Nat.Prime 20412349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p2621 .nil))))) (by decide +kernel)
private theorem p7430095037 : Nat.Prime 7430095037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (20412349, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p20412349 .nil)))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11549 : Nat.Prime 11549 :=
  certified_prime (a:=2) (f:=[(2, 2), (2887, 1)]) (.cons p2 (.cons p2887 .nil)) (by decide +kernel)
private theorem p23099 : Nat.Prime 23099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11549, 1)]) (.cons p2 (.cons p11549 .nil)) (by decide +kernel)
private theorem p46199 : Nat.Prime 46199 :=
  certified_prime (a:=17) (f:=[(2, 1), (23099, 1)]) (.cons p2 (.cons p23099 .nil)) (by decide +kernel)
private theorem p2864339 : Nat.Prime 2864339 :=
  certified_prime (a:=6) (f:=[(2, 1), (31, 1), (46199, 1)]) (.cons p2 (.cons p31 (.cons p46199 .nil))) (by decide +kernel)
private theorem p7430095367 : Nat.Prime 7430095367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1297, 1), (2864339, 1)]) (.cons p2 (.cons p1297 (.cons p2864339 .nil))) (by decide +kernel)
private theorem row21548 : Covered 21548 21549 :=
  one (certified_pair (j:=21548) (d:=165) p7430095037 p7430095367 (by decide +kernel))
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p12641 : Nat.Prime 12641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p88461719 : Nat.Prime 88461719 :=
  certified_prime (a:=11) (f:=[(2, 1), (3499, 1), (12641, 1)]) (.cons p2 (.cons p3499 (.cons p12641 .nil))) (by decide +kernel)
private theorem p7430784397 : Nat.Prime 7430784397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (88461719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p88461719 .nil)))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p102217 : Nat.Prime 102217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4259, 1)]) (.cons p2 (.cons p3 (.cons p4259 .nil))) (by decide +kernel)
private theorem p408869 : Nat.Prime 408869 :=
  certified_prime (a:=2) (f:=[(2, 2), (102217, 1)]) (.cons p2 (.cons p102217 .nil)) (by decide +kernel)
private theorem p7430785207 : Nat.Prime 7430785207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (233, 1), (408869, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p233 (.cons p408869 .nil))))) (by decide +kernel)
private theorem row21549 : Covered 21549 21550 :=
  one (certified_pair (j:=21549) (d:=405) p7430784397 p7430785207 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p626917 : Nat.Prime 626917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p587 .nil)))) (by decide +kernel)
private theorem p7431474119 : Nat.Prime 7431474119 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5927, 1), (626917, 1)]) (.cons p2 (.cons p5927 (.cons p626917 .nil))) (by decide +kernel)
private theorem p13003 : Nat.Prime 13003 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p197 .nil)))) (by decide +kernel)
private theorem p39529121 : Nat.Prime 39529121 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1), (13003, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p13003 .nil)))) (by decide +kernel)
private theorem p7431474749 : Nat.Prime 7431474749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (39529121, 1)]) (.cons p2 (.cons p47 (.cons p39529121 .nil))) (by decide +kernel)
private theorem row21550 : Covered 21550 21551 :=
  one (certified_pair (j:=21550) (d:=315) p7431474119 p7431474749 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p22133 : Nat.Prime 22133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (503, 1)]) (.cons p2 (.cons p11 (.cons p503 .nil))) (by decide +kernel)
private theorem p44267 : Nat.Prime 44267 :=
  certified_prime (a:=2) (f:=[(2, 1), (22133, 1)]) (.cons p2 (.cons p22133 .nil)) (by decide +kernel)
private theorem p7432163699 : Nat.Prime 7432163699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (127, 1), (661, 1), (44267, 1)]) (.cons p2 (.cons p127 (.cons p661 (.cons p44267 .nil)))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p9463 : Nat.Prime 9463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p7432164497 : Nat.Prime 7432164497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (191, 1), (257, 1), (9463, 1)]) (.cons p2 (.cons p191 (.cons p257 (.cons p9463 .nil)))) (by decide +kernel)
private theorem row21551 : Covered 21551 21552 :=
  one (certified_pair (j:=21551) (d:=399) p7432163699 p7432164497 (by decide +kernel))
private theorem p256801 : Nat.Prime 256801 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1540807 : Nat.Prime 1540807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (256801, 1)]) (.cons p2 (.cons p3 (.cons p256801 .nil))) (by decide +kernel)
private theorem p7432852969 : Nat.Prime 7432852969 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (67, 1), (1540807, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1540807 .nil)))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p408713 : Nat.Prime 408713 :=
  certified_prime (a:=5) (f:=[(2, 3), (47, 1), (1087, 1)]) (.cons p2 (.cons p47 (.cons p1087 .nil))) (by decide +kernel)
private theorem p7432854619 : Nat.Prime 7432854619 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (433, 1), (408713, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p433 (.cons p408713 .nil))))) (by decide +kernel)
private theorem row21552 : Covered 21552 21553 :=
  one (certified_pair (j:=21552) (d:=825) p7432852969 p7432854619 (by decide +kernel))
private theorem p21118021 : Nat.Prime 21118021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (11, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p653 .nil)))))) (by decide +kernel)
private theorem p7433543393 : Nat.Prime 7433543393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (21118021, 1)]) (.cons p2 (.cons p11 (.cons p21118021 .nil))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7433543651 : Nat.Prime 7433543651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (23, 1), (487, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p487 (.cons p1021 .nil)))))) (by decide +kernel)
private theorem row21553 : Covered 21553 21554 :=
  one (certified_pair (j:=21553) (d:=129) p7433543393 p7433543651 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p580981 : Nat.Prime 580981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p421 .nil))))) (by decide +kernel)
private theorem p7434232877 : Nat.Prime 7434232877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (457, 1), (580981, 1)]) (.cons p2 (.cons p7 (.cons p457 (.cons p580981 .nil)))) (by decide +kernel)
private theorem p7717 : Nat.Prime 7717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p643 .nil))) (by decide +kernel)
private theorem p43789 : Nat.Prime 43789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p89 .nil)))) (by decide +kernel)
private theorem p7434233687 : Nat.Prime 7434233687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (7717, 1), (43789, 1)]) (.cons p2 (.cons p11 (.cons p7717 (.cons p43789 .nil)))) (by decide +kernel)
private theorem row21554 : Covered 21554 21555 :=
  one (certified_pair (j:=21554) (d:=405) p7434232877 p7434233687 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p39397 : Nat.Prime 39397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7434923047 : Nat.Prime 7434923047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (443, 1), (39397, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p443 (.cons p39397 .nil))))) (by decide +kernel)
private theorem p22307 : Nat.Prime 22307 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (587, 1)]) (.cons p2 (.cons p19 (.cons p587 .nil))) (by decide +kernel)
private theorem p7434923101 : Nat.Prime 7434923101 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (101, 1), (22307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p101 (.cons p22307 .nil)))))) (by decide +kernel)
private theorem row21555 : Covered 21555 21556 :=
  one (certified_pair (j:=21555) (d:=27) p7434923047 p7434923101 (by decide +kernel))
private theorem p32119 : Nat.Prime 32119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p101 .nil)))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p115751 : Nat.Prime 115751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (463, 1)]) (.cons p2 (.cons p5 (.cons p463 .nil))) (by decide +kernel)
private theorem p7435612739 : Nat.Prime 7435612739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (32119, 1), (115751, 1)]) (.cons p2 (.cons p32119 (.cons p115751 .nil))) (by decide +kernel)
private theorem p23227 : Nat.Prime 23227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p7435613057 : Nat.Prime 7435613057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (41, 1), (61, 1), (23227, 1)]) (.cons p2 (.cons p41 (.cons p61 (.cons p23227 .nil)))) (by decide +kernel)
private theorem row21556 : Covered 21556 21557 :=
  one (certified_pair (j:=21556) (d:=159) p7435612739 p7435613057 (by decide +kernel))
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p161658751 : Nat.Prime 161658751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 4), (11, 1), (3919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3919 .nil))))) (by decide +kernel)
private theorem p7436302547 : Nat.Prime 7436302547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (161658751, 1)]) (.cons p2 (.cons p23 (.cons p161658751 .nil))) (by decide +kernel)
private theorem p139361 : Nat.Prime 139361 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7436302961 : Nat.Prime 7436302961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (29, 1), (139361, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p29 (.cons p139361 .nil))))) (by decide +kernel)
private theorem row21557 : Covered 21557 21558 :=
  one (certified_pair (j:=21557) (d:=207) p7436302547 p7436302961 (by decide +kernel))
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p186671 : Nat.Prime 186671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1697 .nil)))) (by decide +kernel)
private theorem p373343 : Nat.Prime 373343 :=
  certified_prime (a:=5) (f:=[(2, 1), (186671, 1)]) (.cons p2 (.cons p186671 .nil)) (by decide +kernel)
private theorem p7436992561 : Nat.Prime 7436992561 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (83, 1), (373343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p373343 .nil))))) (by decide +kernel)
private theorem p7757 : Nat.Prime 7757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p277 .nil))) (by decide +kernel)
private theorem p159791 : Nat.Prime 159791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (29, 2)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p7436992723 : Nat.Prime 7436992723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7757, 1), (159791, 1)]) (.cons p2 (.cons p3 (.cons p7757 (.cons p159791 .nil)))) (by decide +kernel)
private theorem row21558 : Covered 21558 21559 :=
  one (certified_pair (j:=21558) (d:=81) p7436992561 p7436992723 (by decide +kernel))
private theorem p280879 : Nat.Prime 280879 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p277 .nil)))) (by decide +kernel)
private theorem p1123517 : Nat.Prime 1123517 :=
  certified_prime (a:=2) (f:=[(2, 2), (280879, 1)]) (.cons p2 (.cons p280879 .nil)) (by decide +kernel)
private theorem p7437682541 : Nat.Prime 7437682541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (331, 1), (1123517, 1)]) (.cons p2 (.cons p5 (.cons p331 (.cons p1123517 .nil)))) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p17793499 : Nat.Prime 17793499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1307, 1), (2269, 1)]) (.cons p2 (.cons p3 (.cons p1307 (.cons p2269 .nil)))) (by decide +kernel)
private theorem p7437682583 : Nat.Prime 7437682583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (17793499, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p17793499 .nil)))) (by decide +kernel)
private theorem row21559 : Covered 21559 21560 :=
  one (certified_pair (j:=21559) (d:=21) p7437682541 p7437682583 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p3719186129 : Nat.Prime 3719186129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (37, 1), (137, 1), (6551, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p137 (.cons p6551 .nil))))) (by decide +kernel)
private theorem p7438372259 : Nat.Prime 7438372259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3719186129, 1)]) (.cons p2 (.cons p3719186129 .nil)) (by decide +kernel)
private theorem p40237 : Nat.Prime 40237 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p479 .nil)))) (by decide +kernel)
private theorem p7438372769 : Nat.Prime 7438372769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (53, 1), (109, 1), (40237, 1)]) (.cons p2 (.cons p53 (.cons p109 (.cons p40237 .nil)))) (by decide +kernel)
private theorem row21560 : Covered 21560 21561 :=
  one (certified_pair (j:=21560) (d:=255) p7438372259 p7438372769 (by decide +kernel))
private theorem p30529 : Nat.Prime 30529 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p7439062489 : Nat.Prime 7439062489 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (71, 1), (30529, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p71 (.cons p30529 .nil)))))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p21391 : Nat.Prime 21391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p7439062507 : Nat.Prime 7439062507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (389, 1), (21391, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p389 (.cons p21391 .nil))))) (by decide +kernel)
private theorem row21561 : Covered 21561 21562 :=
  one (certified_pair (j:=21561) (d:=9) p7439062489 p7439062507 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p42061 : Nat.Prime 42061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p701 .nil)))) (by decide +kernel)
private theorem p2776027 : Nat.Prime 2776027 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (42061, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p42061 .nil)))) (by decide +kernel)
private theorem p7439752361 : Nat.Prime 7439752361 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (67, 1), (2776027, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p2776027 .nil)))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p41233 : Nat.Prime 41233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p859 .nil))) (by decide +kernel)
private theorem p929969083 : Nat.Prime 929969083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (179, 1), (41233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p179 (.cons p41233 .nil))))) (by decide +kernel)
private theorem p3719876333 : Nat.Prime 3719876333 :=
  certified_prime (a:=2) (f:=[(2, 2), (929969083, 1)]) (.cons p2 (.cons p929969083 .nil)) (by decide +kernel)
private theorem p7439752667 : Nat.Prime 7439752667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3719876333, 1)]) (.cons p2 (.cons p3719876333 .nil)) (by decide +kernel)
private theorem row21562 : Covered 21562 21563 :=
  one (certified_pair (j:=21562) (d:=153) p7439752361 p7439752667 (by decide +kernel))
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p99559 : Nat.Prime 99559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5531, 1)]) (.cons p2 (.cons p3 (.cons p5531 .nil))) (by decide +kernel)
private theorem p7440442307 : Nat.Prime 7440442307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (43, 1), (79, 1), (99559, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p79 (.cons p99559 .nil))))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p18757 : Nat.Prime 18757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p112543 : Nat.Prime 112543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (18757, 1)]) (.cons p2 (.cons p3 (.cons p18757 .nil))) (by decide +kernel)
private theorem p7440442817 : Nat.Prime 7440442817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (1033, 1), (112543, 1)]) (.cons p2 (.cons p1033 (.cons p112543 .nil))) (by decide +kernel)
private theorem row21563 : Covered 21563 21564 :=
  one (certified_pair (j:=21563) (d:=255) p7440442307 p7440442817 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p608831 : Nat.Prime 608831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (107, 1), (569, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p569 .nil)))) (by decide +kernel)
private theorem p7441132483 : Nat.Prime 7441132483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (97, 1), (608831, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p608831 .nil))))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9013 : Nat.Prime 9013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p7441132801 : Nat.Prime 7441132801 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 8), (3, 1), (5, 2), (43, 1), (9013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p9013 .nil))))) (by decide +kernel)
private theorem row21564 : Covered 21564 21565 :=
  one (certified_pair (j:=21564) (d:=159) p7441132483 p7441132801 (by decide +kernel))
private theorem p10301 : Nat.Prime 10301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p803479 : Nat.Prime 803479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (10301, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p10301 .nil)))) (by decide +kernel)
private theorem p7441822499 : Nat.Prime 7441822499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (421, 1), (803479, 1)]) (.cons p2 (.cons p11 (.cons p421 (.cons p803479 .nil)))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p7441823009 : Nat.Prime 7441823009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (359, 1), (557, 1), (1163, 1)]) (.cons p2 (.cons p359 (.cons p557 (.cons p1163 .nil)))) (by decide +kernel)
private theorem row21565 : Covered 21565 21566 :=
  one (certified_pair (j:=21565) (d:=255) p7441822499 p7441823009 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1234657 : Nat.Prime 1234657 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (1429, 1)]) (.cons p2 (.cons p3 (.cons p1429 .nil))) (by decide +kernel)
private theorem p7442512397 : Nat.Prime 7442512397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (137, 1), (1234657, 1)]) (.cons p2 (.cons p11 (.cons p137 (.cons p1234657 .nil)))) (by decide +kernel)
private theorem p8861 : Nat.Prime 8861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p443 .nil))) (by decide +kernel)
private theorem p419959 : Nat.Prime 419959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p101 .nil))))) (by decide +kernel)
private theorem p7442513399 : Nat.Prime 7442513399 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (8861, 1), (419959, 1)]) (.cons p2 (.cons p8861 (.cons p419959 .nil))) (by decide +kernel)
private theorem row21566 : Covered 21566 21567 :=
  one (certified_pair (j:=21566) (d:=501) p7442512397 p7442513399 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p7443201979 : Nat.Prime 7443201979 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (439, 1), (467, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p467 (.cons p2017 .nil))))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p63761 : Nat.Prime 63761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p797 .nil))) (by decide +kernel)
private theorem p155066753 : Nat.Prime 155066753 :=
  certified_prime (a:=3) (f:=[(2, 7), (19, 1), (63761, 1)]) (.cons p2 (.cons p19 (.cons p63761 .nil))) (by decide +kernel)
private theorem p310133507 : Nat.Prime 310133507 :=
  certified_prime (a:=2) (f:=[(2, 1), (155066753, 1)]) (.cons p2 (.cons p155066753 .nil)) (by decide +kernel)
private theorem p7443204169 : Nat.Prime 7443204169 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 3), (3, 1), (310133507, 1)]) (.cons p2 (.cons p3 (.cons p310133507 .nil))) (by decide +kernel)
private theorem row21567 : Covered 21567 21568 :=
  one (certified_pair (j:=21567) (d:=1095) p7443201979 p7443204169 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p84463 : Nat.Prime 84463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2011 .nil)))) (by decide +kernel)
private theorem p7443893117 : Nat.Prime 7443893117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (2003, 1), (84463, 1)]) (.cons p2 (.cons p11 (.cons p2003 (.cons p84463 .nil)))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p7443893447 : Nat.Prime 7443893447 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (251, 1), (601, 1), (2243, 1)]) (.cons p2 (.cons p11 (.cons p251 (.cons p601 (.cons p2243 .nil))))) (by decide +kernel)
private theorem row21568 : Covered 21568 21569 :=
  one (certified_pair (j:=21568) (d:=165) p7443893117 p7443893447 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p799633 : Nat.Prime 799633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (617, 1)]) (.cons p2 (.cons p3 (.cons p617 .nil))) (by decide +kernel)
private theorem p7444583231 : Nat.Prime 7444583231 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (7, 2), (19, 1), (799633, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p799633 .nil))))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p450859 : Nat.Prime 450859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (163, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p461 .nil)))) (by decide +kernel)
private theorem p1861145953 : Nat.Prime 1861145953 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (43, 1), (450859, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p450859 .nil)))) (by decide +kernel)
private theorem p7444583813 : Nat.Prime 7444583813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1861145953, 1)]) (.cons p2 (.cons p1861145953 .nil)) (by decide +kernel)
private theorem row21569 : Covered 21569 21570 :=
  one (certified_pair (j:=21569) (d:=291) p7444583231 p7444583813 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p7445273767 : Nat.Prime 7445273767 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (2753, 1), (3389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p2753 (.cons p3389 .nil)))))) (by decide +kernel)
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p18443 : Nat.Prime 18443 :=
  certified_prime (a:=2) (f:=[(2, 1), (9221, 1)]) (.cons p2 (.cons p9221 .nil)) (by decide +kernel)
private theorem p36887 : Nat.Prime 36887 :=
  certified_prime (a:=5) (f:=[(2, 1), (18443, 1)]) (.cons p2 (.cons p18443 .nil)) (by decide +kernel)
private theorem p4278893 : Nat.Prime 4278893 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (36887, 1)]) (.cons p2 (.cons p29 (.cons p36887 .nil))) (by decide +kernel)
private theorem p7445273821 : Nat.Prime 7445273821 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (4278893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p4278893 .nil))))) (by decide +kernel)
private theorem row21570 : Covered 21570 21571 :=
  one (certified_pair (j:=21570) (d:=27) p7445273767 p7445273821 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p21379 : Nat.Prime 21379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p509 .nil)))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p8707 : Nat.Prime 8707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p87071 : Nat.Prime 87071 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (8707, 1)]) (.cons p2 (.cons p5 (.cons p8707 .nil))) (by decide +kernel)
private theorem p3722981819 : Nat.Prime 3722981819 :=
  certified_prime (a:=2) (f:=[(2, 1), (21379, 1), (87071, 1)]) (.cons p2 (.cons p21379 (.cons p87071 .nil))) (by decide +kernel)
private theorem p7445963639 : Nat.Prime 7445963639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3722981819, 1)]) (.cons p2 (.cons p3722981819 .nil)) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p2824721 : Nat.Prime 2824721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (31, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 (.cons p67 .nil))))) (by decide +kernel)
private theorem p7445964557 : Nat.Prime 7445964557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (659, 1), (2824721, 1)]) (.cons p2 (.cons p659 (.cons p2824721 .nil))) (by decide +kernel)
private theorem row21571 : Covered 21571 21572 :=
  one (certified_pair (j:=21571) (d:=459) p7445963639 p7445964557 (by decide +kernel))
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p164291 : Nat.Prime 164291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2347, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p7446653867 : Nat.Prime 7446653867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (131, 1), (173, 1), (164291, 1)]) (.cons p2 (.cons p131 (.cons p173 (.cons p164291 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9137 : Nat.Prime 9137 :=
  certified_prime (a:=3) (f:=[(2, 4), (571, 1)]) (.cons p2 (.cons p571 .nil)) (by decide +kernel)
private theorem p7446655001 : Nat.Prime 7446655001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 4), (163, 1), (9137, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p9137 .nil)))) (by decide +kernel)
private theorem row21572 : Covered 21572 21573 :=
  one (certified_pair (j:=21572) (d:=567) p7446653867 p7446655001 (by decide +kernel))
private theorem p48491 : Nat.Prime 48491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p373 .nil)))) (by decide +kernel)
private theorem p7447344763 : Nat.Prime 7447344763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (179, 1), (48491, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p179 (.cons p48491 .nil)))))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p1591313 : Nat.Prime 1591313 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1), (367, 1)]) (.cons p2 (.cons p271 (.cons p367 .nil))) (by decide +kernel)
private theorem p7447344841 : Nat.Prime 7447344841 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (1591313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1591313 .nil))))) (by decide +kernel)
private theorem row21573 : Covered 21573 21574 :=
  one (certified_pair (j:=21573) (d:=39) p7447344763 p7447344841 (by decide +kernel))
private theorem p9227 : Nat.Prime 9227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (659, 1)]) (.cons p2 (.cons p7 (.cons p659 .nil))) (by decide +kernel)
private theorem p7448034401 : Nat.Prime 7448034401 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (5, 2), (1009, 1), (9227, 1)]) (.cons p2 (.cons p5 (.cons p1009 (.cons p9227 .nil)))) (by decide +kernel)
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p338547091 : Nat.Prime 338547091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (193, 1), (8353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p193 (.cons p8353 .nil)))))) (by decide +kernel)
private theorem p7448036003 : Nat.Prime 7448036003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (338547091, 1)]) (.cons p2 (.cons p11 (.cons p338547091 .nil))) (by decide +kernel)
private theorem row21574 : Covered 21574 21575 :=
  one (certified_pair (j:=21574) (d:=801) p7448034401 p7448036003 (by decide +kernel))
private theorem p232772669 : Nat.Prime 232772669 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1), (211, 1), (1429, 1)]) (.cons p2 (.cons p193 (.cons p211 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p7448725409 : Nat.Prime 7448725409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (232772669, 1)]) (.cons p2 (.cons p232772669 .nil)) (by decide +kernel)
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p23132689 : Nat.Prime 23132689 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (67, 1), (7193, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p7193 .nil)))) (by decide +kernel)
private theorem p7448725859 : Nat.Prime 7448725859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (23132689, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p23132689 .nil)))) (by decide +kernel)
private theorem row21575 : Covered 21575 21576 :=
  one (certified_pair (j:=21575) (d:=225) p7448725409 p7448725859 (by decide +kernel))
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p329591 : Nat.Prime 329591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (1433, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p7449415783 : Nat.Prime 7449415783 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (3767, 1), (329591, 1)]) (.cons p2 (.cons p3 (.cons p3767 (.cons p329591 .nil)))) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p12659 : Nat.Prime 12659 :=
  certified_prime (a:=2) (f:=[(2, 1), (6329, 1)]) (.cons p2 (.cons p6329 .nil)) (by decide +kernel)
private theorem p7449416413 : Nat.Prime 7449416413 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (29, 1), (89, 1), (12659, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p89 (.cons p12659 .nil)))))) (by decide +kernel)
private theorem row21576 : Covered 21576 21577 :=
  one (certified_pair (j:=21576) (d:=315) p7449415783 p7449416413 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p41854531 : Nat.Prime 41854531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (97, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p97 (.cons p757 .nil)))))) (by decide +kernel)
private theorem p7450106519 : Nat.Prime 7450106519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (89, 1), (41854531, 1)]) (.cons p2 (.cons p89 (.cons p41854531 .nil))) (by decide +kernel)
private theorem p10337 : Nat.Prime 10337 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p310111 : Nat.Prime 310111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (10337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10337 .nil)))) (by decide +kernel)
private theorem p1862526667 : Nat.Prime 1862526667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (310111, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p310111 .nil)))))) (by decide +kernel)
private theorem p7450106669 : Nat.Prime 7450106669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1862526667, 1)]) (.cons p2 (.cons p1862526667 .nil)) (by decide +kernel)
private theorem row21577 : Covered 21577 21578 :=
  one (certified_pair (j:=21577) (d:=75) p7450106519 p7450106669 (by decide +kernel))
private theorem p7411 : Nat.Prime 7411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p100537 : Nat.Prime 100537 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (59, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7450797071 : Nat.Prime 7450797071 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7411, 1), (100537, 1)]) (.cons p2 (.cons p5 (.cons p7411 (.cons p100537 .nil)))) (by decide +kernel)
private theorem p50047 : Nat.Prime 50047 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p439 .nil)))) (by decide +kernel)
private theorem p7450797173 : Nat.Prime 7450797173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (409, 1), (50047, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p409 (.cons p50047 .nil))))) (by decide +kernel)
private theorem row21578 : Covered 21578 21579 :=
  one (certified_pair (j:=21578) (d:=51) p7450797071 p7450797173 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p13463 : Nat.Prime 13463 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (127, 1)]) (.cons p2 (.cons p53 (.cons p127 .nil))) (by decide +kernel)
private theorem p188483 : Nat.Prime 188483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13463, 1)]) (.cons p2 (.cons p7 (.cons p13463 .nil))) (by decide +kernel)
private theorem p7451486923 : Nat.Prime 7451486923 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (599, 1), (188483, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p599 (.cons p188483 .nil))))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p7451488441 : Nat.Prime 7451488441 :=
  certified_prime_with_fuel (fuel:=33) (a:=21) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (947, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p947 (.cons p1987 .nil)))))) (by decide +kernel)
private theorem row21579 : Covered 21579 21580 :=
  one (certified_pair (j:=21579) (d:=759) p7451486923 p7451488441 (by decide +kernel))
private theorem p9049 : Nat.Prime 9049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p14007853 : Nat.Prime 14007853 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (43, 1), (9049, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p9049 .nil)))) (by decide +kernel)
private theorem p7452177797 : Nat.Prime 7452177797 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (14007853, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p14007853 .nil)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p57881 : Nat.Prime 57881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1447, 1)]) (.cons p2 (.cons p5 (.cons p1447 .nil))) (by decide +kernel)
private theorem p7452178751 : Nat.Prime 7452178751 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 4), (103, 1), (57881, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p57881 .nil)))) (by decide +kernel)
private theorem row21580 : Covered 21580 21581 :=
  one (certified_pair (j:=21580) (d:=477) p7452177797 p7452178751 (by decide +kernel))
private theorem p734707 : Nat.Prime 734707 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (7, 4), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7452867809 : Nat.Prime 7452867809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (317, 1), (734707, 1)]) (.cons p2 (.cons p317 (.cons p734707 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p13903 : Nat.Prime 13903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p7452869987 : Nat.Prime 7452869987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (109, 1), (2459, 1), (13903, 1)]) (.cons p2 (.cons p109 (.cons p2459 (.cons p13903 .nil)))) (by decide +kernel)
private theorem row21581 : Covered 21581 21582 :=
  one (certified_pair (j:=21581) (d:=1089) p7452867809 p7452869987 (by decide +kernel))
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p86629 : Nat.Prime 86629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7219, 1)]) (.cons p2 (.cons p3 (.cons p7219 .nil))) (by decide +kernel)
private theorem p41408663 : Nat.Prime 41408663 :=
  certified_prime (a:=5) (f:=[(2, 1), (239, 1), (86629, 1)]) (.cons p2 (.cons p239 (.cons p86629 .nil))) (by decide +kernel)
private theorem p7453559341 : Nat.Prime 7453559341 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (41408663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41408663 .nil)))) (by decide +kernel)
private theorem p95419 : Nat.Prime 95419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7453559767 : Nat.Prime 7453559767 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (277, 1), (95419, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p277 (.cons p95419 .nil))))) (by decide +kernel)
private theorem row21582 : Covered 21582 21583 :=
  one (certified_pair (j:=21582) (d:=213) p7453559341 p7453559767 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p7454250143 : Nat.Prime 7454250143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (61, 1), (797, 1), (2473, 1)]) (.cons p2 (.cons p31 (.cons p61 (.cons p797 (.cons p2473 .nil))))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p237851 : Nat.Prime 237851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (67, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7454250341 : Nat.Prime 7454250341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (1567, 1), (237851, 1)]) (.cons p2 (.cons p5 (.cons p1567 (.cons p237851 .nil)))) (by decide +kernel)
private theorem row21583 : Covered 21583 21584 :=
  one (certified_pair (j:=21583) (d:=99) p7454250143 p7454250341 (by decide +kernel))
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p20148487 : Nat.Prime 20148487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1567, 1), (2143, 1)]) (.cons p2 (.cons p3 (.cons p1567 (.cons p2143 .nil)))) (by decide +kernel)
private theorem p7454940191 : Nat.Prime 7454940191 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (37, 1), (20148487, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p20148487 .nil)))) (by decide +kernel)
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p776233 : Nat.Prime 776233 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (10781, 1)]) (.cons p2 (.cons p3 (.cons p10781 .nil))) (by decide +kernel)
private theorem p7454941733 : Nat.Prime 7454941733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 4), (776233, 1)]) (.cons p2 (.cons p7 (.cons p776233 .nil))) (by decide +kernel)
private theorem row21584 : Covered 21584 21585 :=
  one (certified_pair (j:=21584) (d:=771) p7454940191 p7454941733 (by decide +kernel))
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p17929 : Nat.Prime 17929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p7455631219 : Nat.Prime 7455631219 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (9901, 1), (17929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9901 (.cons p17929 .nil))))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p3788431 : Nat.Prime 3788431 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (3413, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p3413 .nil))))) (by decide +kernel)
private theorem p7455632209 : Nat.Prime 7455632209 :=
  certified_prime_with_fuel (fuel:=33) (a:=37) (f:=[(2, 4), (3, 1), (41, 1), (3788431, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3788431 .nil)))) (by decide +kernel)
private theorem row21585 : Covered 21585 21586 :=
  one (certified_pair (j:=21585) (d:=495) p7455631219 p7455632209 (by decide +kernel))
private theorem p7456321997 : Nat.Prime 7456321997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (67, 1), (137, 1), (6551, 1)]) (.cons p2 (.cons p31 (.cons p67 (.cons p137 (.cons p6551 .nil))))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p85297 : Nat.Prime 85297 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p16718213 : Nat.Prime 16718213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (85297, 1)]) (.cons p2 (.cons p7 (.cons p85297 .nil))) (by decide +kernel)
private theorem p7456322999 : Nat.Prime 7456322999 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (223, 1), (16718213, 1)]) (.cons p2 (.cons p223 (.cons p16718213 .nil))) (by decide +kernel)
private theorem row21586 : Covered 21586 21587 :=
  one (certified_pair (j:=21586) (d:=501) p7456321997 p7456322999 (by decide +kernel))
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p7457012711 : Nat.Prime 7457012711 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1), (239, 1), (7307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p239 (.cons p7307 .nil)))))) (by decide +kernel)
private theorem p15271 : Nat.Prime 15271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 .nil)))) (by decide +kernel)
private theorem p5467019 : Nat.Prime 5467019 :=
  certified_prime (a:=2) (f:=[(2, 1), (179, 1), (15271, 1)]) (.cons p2 (.cons p179 (.cons p15271 .nil))) (by decide +kernel)
private theorem p7457013917 : Nat.Prime 7457013917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (5467019, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p5467019 .nil)))) (by decide +kernel)
private theorem row21587 : Covered 21587 21588 :=
  one (certified_pair (j:=21587) (d:=603) p7457012711 p7457013917 (by decide +kernel))
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p13829 : Nat.Prime 13829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3457, 1)]) (.cons p2 (.cons p3457 .nil)) (by decide +kernel)
private theorem p11616361 : Nat.Prime 11616361 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13829 .nil))))) (by decide +kernel)
private theorem p7457703763 : Nat.Prime 7457703763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (11616361, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p11616361 .nil)))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p7457704561 : Nat.Prime 7457704561 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (1523, 1), (2267, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1523 (.cons p2267 .nil))))) (by decide +kernel)
private theorem row21588 : Covered 21588 21589 :=
  one (certified_pair (j:=21588) (d:=399) p7457703763 p7457704561 (by decide +kernel))
private theorem p489653 : Nat.Prime 489653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1), (751, 1)]) (.cons p2 (.cons p163 (.cons p751 .nil))) (by decide +kernel)
private theorem p15668897 : Nat.Prime 15668897 :=
  certified_prime (a:=3) (f:=[(2, 5), (489653, 1)]) (.cons p2 (.cons p489653 .nil)) (by decide +kernel)
private theorem p7458394973 : Nat.Prime 7458394973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (15668897, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p15668897 .nil)))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p9043 : Nat.Prime 9043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p7458395111 : Nat.Prime 7458395111 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (67, 1), (1231, 1), (9043, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1231 (.cons p9043 .nil))))) (by decide +kernel)
private theorem row21589 : Covered 21589 21590 :=
  one (certified_pair (j:=21589) (d:=69) p7458394973 p7458395111 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p72313 : Nat.Prime 72313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p131 .nil)))) (by decide +kernel)
private theorem p7459085951 : Nat.Prime 7459085951 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (2063, 1), (72313, 1)]) (.cons p2 (.cons p5 (.cons p2063 (.cons p72313 .nil)))) (by decide +kernel)
private theorem p7459085957 : Nat.Prime 7459085957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (31, 2), (199, 2)]) (.cons p2 (.cons p7 (.cons p31 (.cons p199 .nil)))) (by decide +kernel)
private theorem row21590 : Covered 21590 21591 :=
  one (certified_pair (j:=21590) (d:=3) p7459085951 p7459085957 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p1243296143 : Nat.Prime 1243296143 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (73, 1), (97, 1), (347, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p73 (.cons p97 (.cons p347 .nil)))))) (by decide +kernel)
private theorem p7459776859 : Nat.Prime 7459776859 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (1243296143, 1)]) (.cons p2 (.cons p3 (.cons p1243296143 .nil))) (by decide +kernel)
private theorem p30937 : Nat.Prime 30937 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p7459776937 : Nat.Prime 7459776937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (197, 1), (30937, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p197 (.cons p30937 .nil))))) (by decide +kernel)
private theorem row21591 : Covered 21591 21592 :=
  one (certified_pair (j:=21591) (d:=39) p7459776859 p7459776937 (by decide +kernel))
private theorem p21587 : Nat.Prime 21587 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (251, 1)]) (.cons p2 (.cons p43 (.cons p251 .nil))) (by decide +kernel)
private theorem p186511681 : Nat.Prime 186511681 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 3), (5, 1), (21587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21587 .nil)))) (by decide +kernel)
private theorem p7460467241 : Nat.Prime 7460467241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (186511681, 1)]) (.cons p2 (.cons p5 (.cons p186511681 .nil))) (by decide +kernel)
private theorem p42073 : Nat.Prime 42073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p1753 .nil))) (by decide +kernel)
private theorem p88661 : Nat.Prime 88661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p7460468507 : Nat.Prime 7460468507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (42073, 1), (88661, 1)]) (.cons p2 (.cons p42073 (.cons p88661 .nil))) (by decide +kernel)
private theorem row21592 : Covered 21592 21593 :=
  one (certified_pair (j:=21592) (d:=633) p7460467241 p7460468507 (by decide +kernel))
private theorem p117877 : Nat.Prime 117877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p47 .nil))))) (by decide +kernel)
private theorem p471509 : Nat.Prime 471509 :=
  certified_prime (a:=2) (f:=[(2, 2), (117877, 1)]) (.cons p2 (.cons p117877 .nil)) (by decide +kernel)
private theorem p7461158417 : Nat.Prime 7461158417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (23, 1), (43, 1), (471509, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p471509 .nil)))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p7461159347 : Nat.Prime 7461159347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (719, 1), (1373, 1), (3779, 1)]) (.cons p2 (.cons p719 (.cons p1373 (.cons p3779 .nil)))) (by decide +kernel)
private theorem row21593 : Covered 21593 21594 :=
  one (certified_pair (j:=21593) (d:=465) p7461158417 p7461159347 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p9497 : Nat.Prime 9497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p7461849883 : Nat.Prime 7461849883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (7703, 1), (9497, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7703 (.cons p9497 .nil))))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p20727361 : Nat.Prime 20727361 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 3), (5, 1), (2399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2399 .nil)))) (by decide +kernel)
private theorem p7461849961 : Nat.Prime 7461849961 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (20727361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20727361 .nil)))) (by decide +kernel)
private theorem row21594 : Covered 21594 21595 :=
  one (certified_pair (j:=21594) (d:=39) p7461849883 p7461849961 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p7462540961 : Nat.Prime 7462540961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (617, 1), (10799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p617 (.cons p10799 .nil))))) (by decide +kernel)
private theorem p48859 : Nat.Prime 48859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p479 .nil)))) (by decide +kernel)
private theorem p586309 : Nat.Prime 586309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (48859, 1)]) (.cons p2 (.cons p3 (.cons p48859 .nil))) (by decide +kernel)
private theorem p100845149 : Nat.Prime 100845149 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (586309, 1)]) (.cons p2 (.cons p43 (.cons p586309 .nil))) (by decide +kernel)
private theorem p7462541027 : Nat.Prime 7462541027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (100845149, 1)]) (.cons p2 (.cons p37 (.cons p100845149 .nil))) (by decide +kernel)
private theorem row21595 : Covered 21595 21596 :=
  one (certified_pair (j:=21595) (d:=33) p7462540961 p7462541027 (by decide +kernel))
private theorem p15733 : Nat.Prime 15733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p109753409 : Nat.Prime 109753409 :=
  certified_prime (a:=3) (f:=[(2, 6), (109, 1), (15733, 1)]) (.cons p2 (.cons p109 (.cons p15733 .nil))) (by decide +kernel)
private theorem p7463231813 : Nat.Prime 7463231813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (109753409, 1)]) (.cons p2 (.cons p17 (.cons p109753409 .nil))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p1409753 : Nat.Prime 1409753 :=
  certified_prime (a:=3) (f:=[(2, 3), (313, 1), (563, 1)]) (.cons p2 (.cons p313 (.cons p563 .nil))) (by decide +kernel)
private theorem p7463232383 : Nat.Prime 7463232383 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2647, 1), (1409753, 1)]) (.cons p2 (.cons p2647 (.cons p1409753 .nil))) (by decide +kernel)
private theorem row21596 : Covered 21596 21597 :=
  one (certified_pair (j:=21596) (d:=285) p7463231813 p7463232383 (by decide +kernel))
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p28643 : Nat.Prime 28643 :=
  certified_prime (a:=2) (f:=[(2, 1), (14321, 1)]) (.cons p2 (.cons p14321 .nil)) (by decide +kernel)
private theorem p57287 : Nat.Prime 57287 :=
  certified_prime (a:=5) (f:=[(2, 1), (28643, 1)]) (.cons p2 (.cons p28643 .nil)) (by decide +kernel)
private theorem p7463923231 : Nat.Prime 7463923231 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (101, 1), (57287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p101 (.cons p57287 .nil)))))) (by decide +kernel)
private theorem p7463923237 : Nat.Prime 7463923237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (11, 4), (17, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem row21597 : Covered 21597 21598 :=
  one (certified_pair (j:=21597) (d:=3) p7463923231 p7463923237 (by decide +kernel))
private theorem p61871 : Nat.Prime 61871 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (23, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p269 .nil)))) (by decide +kernel)
private theorem p4083487 : Nat.Prime 4083487 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (61871, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61871 .nil)))) (by decide +kernel)
private theorem p7464614237 : Nat.Prime 7464614237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (457, 1), (4083487, 1)]) (.cons p2 (.cons p457 (.cons p4083487 .nil))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p24113 : Nat.Prime 24113 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p5401313 : Nat.Prime 5401313 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (24113, 1)]) (.cons p2 (.cons p7 (.cons p24113 .nil))) (by decide +kernel)
private theorem p7464614567 : Nat.Prime 7464614567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (691, 1), (5401313, 1)]) (.cons p2 (.cons p691 (.cons p5401313 .nil))) (by decide +kernel)
private theorem row21598 : Covered 21598 21599 :=
  one (certified_pair (j:=21598) (d:=165) p7464614237 p7464614567 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p118897 : Nat.Prime 118897 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (2477, 1)]) (.cons p2 (.cons p3 (.cons p2477 .nil))) (by decide +kernel)
private theorem p7465304837 : Nat.Prime 7465304837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (1427, 1), (118897, 1)]) (.cons p2 (.cons p11 (.cons p1427 (.cons p118897 .nil)))) (by decide +kernel)
private theorem p66654521 : Nat.Prime 66654521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (97, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p97 (.cons p419 .nil))))) (by decide +kernel)
private theorem p533236169 : Nat.Prime 533236169 :=
  certified_prime (a:=3) (f:=[(2, 3), (66654521, 1)]) (.cons p2 (.cons p66654521 .nil)) (by decide +kernel)
private theorem p7465306367 : Nat.Prime 7465306367 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (533236169, 1)]) (.cons p2 (.cons p7 (.cons p533236169 .nil))) (by decide +kernel)
private theorem row21599 : Covered 21599 21600 :=
  one (certified_pair (j:=21599) (d:=765) p7465304837 p7465306367 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p82955519 : Nat.Prime 82955519 :=
  certified_prime (a:=11) (f:=[(2, 1), (197, 1), (311, 1), (677, 1)]) (.cons p2 (.cons p197 (.cons p311 (.cons p677 .nil)))) (by decide +kernel)
private theorem p7465996711 : Nat.Prime 7465996711 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (82955519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p82955519 .nil)))) (by decide +kernel)
private theorem p167339 : Nat.Prime 167339 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (2699, 1)]) (.cons p2 (.cons p31 (.cons p2699 .nil))) (by decide +kernel)
private theorem p56560583 : Nat.Prime 56560583 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (167339, 1)]) (.cons p2 (.cons p13 (.cons p167339 .nil))) (by decide +kernel)
private theorem p7465996957 : Nat.Prime 7465996957 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (56560583, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p56560583 .nil)))) (by decide +kernel)
private theorem row21600 : Covered 21600 21601 :=
  one (certified_pair (j:=21600) (d:=123) p7465996711 p7465996957 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1126537 : Nat.Prime 1126537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (73, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p643 .nil)))) (by decide +kernel)
private theorem p7466687237 : Nat.Prime 7466687237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1657, 1), (1126537, 1)]) (.cons p2 (.cons p1657 (.cons p1126537 .nil))) (by decide +kernel)
private theorem p1297201 : Nat.Prime 1297201 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p47 .nil))))) (by decide +kernel)
private theorem p3733344479 : Nat.Prime 3733344479 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1), (1297201, 1)]) (.cons p2 (.cons p1439 (.cons p1297201 .nil))) (by decide +kernel)
private theorem p7466688959 : Nat.Prime 7466688959 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3733344479, 1)]) (.cons p2 (.cons p3733344479 .nil)) (by decide +kernel)
private theorem row21601 : Covered 21601 21602 :=
  one (certified_pair (j:=21601) (d:=861) p7466687237 p7466688959 (by decide +kernel))
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p93342229 : Nat.Prime 93342229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (617, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p617 (.cons p1801 .nil))))) (by decide +kernel)
private theorem p373368917 : Nat.Prime 373368917 :=
  certified_prime (a:=2) (f:=[(2, 2), (93342229, 1)]) (.cons p2 (.cons p93342229 .nil)) (by decide +kernel)
private theorem p7467378341 : Nat.Prime 7467378341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (373368917, 1)]) (.cons p2 (.cons p5 (.cons p373368917 .nil))) (by decide +kernel)
private theorem p26111 : Nat.Prime 26111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p142993 : Nat.Prime 142993 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p7467380447 : Nat.Prime 7467380447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (26111, 1), (142993, 1)]) (.cons p2 (.cons p26111 (.cons p142993 .nil))) (by decide +kernel)
private theorem row21602 : Covered 21602 21603 :=
  one (certified_pair (j:=21602) (d:=1053) p7467378341 p7467380447 (by decide +kernel))
private theorem p2519591 : Nat.Prime 2519591 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (89, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p89 (.cons p149 .nil))))) (by decide +kernel)
private theorem p5039183 : Nat.Prime 5039183 :=
  certified_prime (a:=5) (f:=[(2, 1), (2519591, 1)]) (.cons p2 (.cons p2519591 .nil)) (by decide +kernel)
private theorem p7468069207 : Nat.Prime 7468069207 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (5039183, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p5039183 .nil))))) (by decide +kernel)
private theorem p7468072237 : Nat.Prime 7468072237 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 3), (31, 1), (71, 1), (89, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p71 (.cons p89 (.cons p353 .nil)))))) (by decide +kernel)
private theorem row21603 : Covered 21603 21604 :=
  one (certified_pair (j:=21603) (d:=1515) p7468069207 p7468072237 (by decide +kernel))
private theorem p176383 : Nat.Prime 176383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p239 .nil)))) (by decide +kernel)
private theorem p55737029 : Nat.Prime 55737029 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (176383, 1)]) (.cons p2 (.cons p79 (.cons p176383 .nil))) (by decide +kernel)
private theorem p7468761887 : Nat.Prime 7468761887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (67, 1), (55737029, 1)]) (.cons p2 (.cons p67 (.cons p55737029 .nil))) (by decide +kernel)
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p7468762277 : Nat.Prime 7468762277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (3889, 1), (6577, 1)]) (.cons p2 (.cons p73 (.cons p3889 (.cons p6577 .nil)))) (by decide +kernel)
private theorem row21604 : Covered 21604 21605 :=
  one (certified_pair (j:=21604) (d:=195) p7468761887 p7468762277 (by decide +kernel))
private theorem p231841 : Nat.Prime 231841 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p7469453339 : Nat.Prime 7469453339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (89, 1), (181, 1), (231841, 1)]) (.cons p2 (.cons p89 (.cons p181 (.cons p231841 .nil)))) (by decide +kernel)
private theorem p54922453 : Nat.Prime 54922453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (31, 1), (41, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p41 (.cons p277 .nil)))))) (by decide +kernel)
private theorem p7469453609 : Nat.Prime 7469453609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (54922453, 1)]) (.cons p2 (.cons p17 (.cons p54922453 .nil))) (by decide +kernel)
private theorem row21605 : Covered 21605 21606 :=
  one (certified_pair (j:=21605) (d:=135) p7469453339 p7469453609 (by decide +kernel))
private theorem p190633 : Nat.Prime 190633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p7470144739 : Nat.Prime 7470144739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (311, 1), (190633, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 (.cons p190633 .nil))))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p7470145057 : Nat.Prime 7470145057 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 1), (11, 2), (227, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p227 (.cons p2833 .nil))))) (by decide +kernel)
private theorem row21606 : Covered 21606 21607 :=
  one (certified_pair (j:=21606) (d:=159) p7470144739 p7470145057 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p2090329 : Nat.Prime 2090329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (251, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p347 .nil)))) (by decide +kernel)
private theorem p7470835847 : Nat.Prime 7470835847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1787, 1), (2090329, 1)]) (.cons p2 (.cons p1787 (.cons p2090329 .nil))) (by decide +kernel)
private theorem p307189 : Nat.Prime 307189 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p19660097 : Nat.Prime 19660097 :=
  certified_prime (a:=3) (f:=[(2, 6), (307189, 1)]) (.cons p2 (.cons p307189 .nil)) (by decide +kernel)
private theorem p7470836861 : Nat.Prime 7470836861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (19660097, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p19660097 .nil)))) (by decide +kernel)
private theorem row21607 : Covered 21607 21608 :=
  one (certified_pair (j:=21607) (d:=507) p7470835847 p7470836861 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p16193 : Nat.Prime 16193 :=
  certified_prime (a:=5) (f:=[(2, 6), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p97159 : Nat.Prime 97159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (16193, 1)]) (.cons p2 (.cons p3 (.cons p16193 .nil))) (by decide +kernel)
private theorem p7471527101 : Nat.Prime 7471527101 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (769, 1), (97159, 1)]) (.cons p2 (.cons p5 (.cons p769 (.cons p97159 .nil)))) (by decide +kernel)
private theorem p9521 : Nat.Prime 9521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p56053 : Nat.Prime 56053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p7471528583 : Nat.Prime 7471528583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (9521, 1), (56053, 1)]) (.cons p2 (.cons p7 (.cons p9521 (.cons p56053 .nil)))) (by decide +kernel)
private theorem row21608 : Covered 21608 21609 :=
  one (certified_pair (j:=21608) (d:=741) p7471527101 p7471528583 (by decide +kernel))
private theorem p419599 : Nat.Prime 419599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23311, 1)]) (.cons p2 (.cons p3 (.cons p23311 .nil))) (by decide +kernel)
private theorem p7472218993 : Nat.Prime 7472218993 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (53, 1), (419599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p419599 .nil))))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p7472219731 : Nat.Prime 7472219731 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (311, 1), (883, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 (.cons p883 (.cons p907 .nil)))))) (by decide +kernel)
private theorem row21609 : Covered 21609 21610 :=
  one (certified_pair (j:=21609) (d:=369) p7472218993 p7472219731 (by decide +kernel))
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1228693 : Nat.Prime 1228693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p317 .nil))))) (by decide +kernel)
private theorem p7472910827 : Nat.Prime 7472910827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3041, 1), (1228693, 1)]) (.cons p2 (.cons p3041 (.cons p1228693 .nil))) (by decide +kernel)
private theorem p439583 : Nat.Prime 439583 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p29 (.cons p53 .nil))))) (by decide +kernel)
private theorem p7472911001 : Nat.Prime 7472911001 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 3), (17, 1), (439583, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p439583 .nil)))) (by decide +kernel)
private theorem row21610 : Covered 21610 21611 :=
  one (certified_pair (j:=21610) (d:=87) p7472910827 p7472911001 (by decide +kernel))
private theorem p19501 : Nat.Prime 19501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p191621 : Nat.Prime 191621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p67 .nil))))) (by decide +kernel)
private theorem p7473602243 : Nat.Prime 7473602243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19501, 1), (191621, 1)]) (.cons p2 (.cons p19501 (.cons p191621 .nil))) (by decide +kernel)
private theorem p11489 : Nat.Prime 11489 :=
  certified_prime (a:=3) (f:=[(2, 5), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p137869 : Nat.Prime 137869 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (11489, 1)]) (.cons p2 (.cons p3 (.cons p11489 .nil))) (by decide +kernel)
private theorem p7473602753 : Nat.Prime 7473602753 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (7, 1), (11, 2), (137869, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p137869 .nil)))) (by decide +kernel)
private theorem row21611 : Covered 21611 21612 :=
  one (certified_pair (j:=21611) (d:=255) p7473602243 p7473602753 (by decide +kernel))
private theorem p10177 : Nat.Prime 10177 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p24481 : Nat.Prime 24481 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7474294111 : Nat.Prime 7474294111 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (10177, 1), (24481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10177 (.cons p24481 .nil))))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p7474294117 : Nat.Prime 7474294117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 6), (1601, 2)]) (.cons p2 (.cons p3 (.cons p1601 .nil))) (by decide +kernel)
private theorem row21612 : Covered 21612 21613 :=
  one (certified_pair (j:=21612) (d:=3) p7474294111 p7474294117 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p9758467 : Nat.Prime 9758467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (53, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p193 .nil)))) (by decide +kernel)
private theorem p7474985723 : Nat.Prime 7474985723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (383, 1), (9758467, 1)]) (.cons p2 (.cons p383 (.cons p9758467 .nil))) (by decide +kernel)
private theorem p2335933 : Nat.Prime 2335933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (43, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p503 .nil)))) (by decide +kernel)
private theorem p37374929 : Nat.Prime 37374929 :=
  certified_prime (a:=3) (f:=[(2, 4), (2335933, 1)]) (.cons p2 (.cons p2335933 .nil)) (by decide +kernel)
private theorem p7474985801 : Nat.Prime 7474985801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (37374929, 1)]) (.cons p2 (.cons p5 (.cons p37374929 .nil))) (by decide +kernel)
private theorem row21613 : Covered 21613 21614 :=
  one (certified_pair (j:=21613) (d:=39) p7474985723 p7474985801 (by decide +kernel))
private theorem p185519 : Nat.Prime 185519 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (37, 1), (109, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p109 .nil)))) (by decide +kernel)
private theorem p2226229 : Nat.Prime 2226229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (185519, 1)]) (.cons p2 (.cons p3 (.cons p185519 .nil))) (by decide +kernel)
private theorem p7475676983 : Nat.Prime 7475676983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (73, 1), (2226229, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p2226229 .nil)))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p7475677901 : Nat.Prime 7475677901 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (5, 2), (31, 1), (1031, 1), (2339, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1031 (.cons p2339 .nil))))) (by decide +kernel)
private theorem row21614 : Covered 21614 21615 :=
  one (certified_pair (j:=21614) (d:=459) p7475676983 p7475677901 (by decide +kernel))
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p22973 : Nat.Prime 22973 :=
  certified_prime (a:=2) (f:=[(2, 2), (5743, 1)]) (.cons p2 (.cons p5743 .nil)) (by decide +kernel)
private theorem p275677 : Nat.Prime 275677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (22973, 1)]) (.cons p2 (.cons p3 (.cons p22973 .nil))) (by decide +kernel)
private theorem p1102709 : Nat.Prime 1102709 :=
  certified_prime (a:=2) (f:=[(2, 2), (275677, 1)]) (.cons p2 (.cons p275677 .nil)) (by decide +kernel)
private theorem p1246061171 : Nat.Prime 1246061171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (113, 1), (1102709, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p1102709 .nil)))) (by decide +kernel)
private theorem p7476367027 : Nat.Prime 7476367027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1246061171, 1)]) (.cons p2 (.cons p3 (.cons p1246061171 .nil))) (by decide +kernel)
private theorem p54941 : Nat.Prime 54941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7476371281 : Nat.Prime 7476371281 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 5), (5, 1), (7, 1), (54941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p54941 .nil))))) (by decide +kernel)
private theorem row21615 : Covered 21615 21616 :=
  one (certified_pair (j:=21615) (d:=2127) p7476367027 p7476371281 (by decide +kernel))
private theorem p100769 : Nat.Prime 100769 :=
  certified_prime (a:=3) (f:=[(2, 5), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p35269151 : Nat.Prime 35269151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (7, 1), (100769, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p100769 .nil)))) (by decide +kernel)
private theorem p7477060013 : Nat.Prime 7477060013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (53, 1), (35269151, 1)]) (.cons p2 (.cons p53 (.cons p35269151 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p7247 : Nat.Prime 7247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3623, 1)]) (.cons p2 (.cons p3623 .nil)) (by decide +kernel)
private theorem p57977 : Nat.Prime 57977 :=
  certified_prime (a:=3) (f:=[(2, 3), (7247, 1)]) (.cons p2 (.cons p7247 .nil)) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p64483 : Nat.Prime 64483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p977 .nil)))) (by decide +kernel)
private theorem p7477061783 : Nat.Prime 7477061783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (57977, 1), (64483, 1)]) (.cons p2 (.cons p57977 (.cons p64483 .nil))) (by decide +kernel)
private theorem row21616 : Covered 21616 21617 :=
  one (certified_pair (j:=21616) (d:=885) p7477060013 p7477061783 (by decide +kernel))
private theorem p21617 : Nat.Prime 21617 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p193 .nil))) (by decide +kernel)
private theorem p7477752641 : Nat.Prime 7477752641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (23, 1), (47, 1), (21617, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p47 (.cons p21617 .nil))))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p25747 : Nat.Prime 25747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p613 .nil)))) (by decide +kernel)
private theorem p3738876353 : Nat.Prime 3738876353 :=
  certified_prime (a:=3) (f:=[(2, 6), (2269, 1), (25747, 1)]) (.cons p2 (.cons p2269 (.cons p25747 .nil))) (by decide +kernel)
private theorem p7477752707 : Nat.Prime 7477752707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3738876353, 1)]) (.cons p2 (.cons p3738876353 .nil)) (by decide +kernel)
private theorem row21617 : Covered 21617 21618 :=
  one (certified_pair (j:=21617) (d:=33) p7477752641 p7477752707 (by decide +kernel))
private theorem p12340667 : Nat.Prime 12340667 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (31, 1), (61, 1), (251, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p61 (.cons p251 .nil))))) (by decide +kernel)
private theorem p7478444203 : Nat.Prime 7478444203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (12340667, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p12340667 .nil)))) (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p144931 : Nat.Prime 144931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (4831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4831 .nil)))) (by decide +kernel)
private theorem p1449311 : Nat.Prime 1449311 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (144931, 1)]) (.cons p2 (.cons p5 (.cons p144931 .nil))) (by decide +kernel)
private theorem p7478444761 : Nat.Prime 7478444761 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (43, 1), (1449311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p1449311 .nil))))) (by decide +kernel)
private theorem row21618 : Covered 21618 21619 :=
  one (certified_pair (j:=21618) (d:=279) p7478444203 p7478444761 (by decide +kernel))
private theorem p17609 : Nat.Prime 17609 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (71, 1)]) (.cons p2 (.cons p31 (.cons p71 .nil))) (by decide +kernel)
private theorem p246527 : Nat.Prime 246527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17609, 1)]) (.cons p2 (.cons p7 (.cons p17609 .nil))) (by decide +kernel)
private theorem p7479136127 : Nat.Prime 7479136127 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (197, 1), (246527, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p197 (.cons p246527 .nil))))) (by decide +kernel)
private theorem p8419 : Nat.Prime 8419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p11689 : Nat.Prime 11689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p7479136517 : Nat.Prime 7479136517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (8419, 1), (11689, 1)]) (.cons p2 (.cons p19 (.cons p8419 (.cons p11689 .nil)))) (by decide +kernel)
private theorem row21619 : Covered 21619 21620 :=
  one (certified_pair (j:=21619) (d:=195) p7479136127 p7479136517 (by decide +kernel))
private theorem p93497851 : Nat.Prime 93497851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (173, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p1201 .nil))))) (by decide +kernel)
private theorem p934978511 : Nat.Prime 934978511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (93497851, 1)]) (.cons p2 (.cons p5 (.cons p93497851 .nil))) (by decide +kernel)
private theorem p7479828089 : Nat.Prime 7479828089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (934978511, 1)]) (.cons p2 (.cons p934978511 .nil)) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p22093 : Nat.Prime 22093 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p353489 : Nat.Prime 353489 :=
  certified_prime (a:=3) (f:=[(2, 4), (22093, 1)]) (.cons p2 (.cons p22093 .nil)) (by decide +kernel)
private theorem p7069781 : Nat.Prime 7069781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (353489, 1)]) (.cons p2 (.cons p5 (.cons p353489 .nil))) (by decide +kernel)
private theorem p7479828299 : Nat.Prime 7479828299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 2), (7069781, 1)]) (.cons p2 (.cons p23 (.cons p7069781 .nil))) (by decide +kernel)
private theorem row21620 : Covered 21620 21621 :=
  one (certified_pair (j:=21620) (d:=105) p7479828089 p7479828299 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p16007 : Nat.Prime 16007 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (151, 1)]) (.cons p2 (.cons p53 (.cons p151 .nil))) (by decide +kernel)
private theorem p7480519297 : Nat.Prime 7480519297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 7), (3, 1), (1217, 1), (16007, 1)]) (.cons p2 (.cons p3 (.cons p1217 (.cons p16007 .nil)))) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p15427 : Nat.Prime 15427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p246833 : Nat.Prime 246833 :=
  certified_prime (a:=3) (f:=[(2, 4), (15427, 1)]) (.cons p2 (.cons p15427 .nil)) (by decide +kernel)
private theorem p7480520899 : Nat.Prime 7480520899 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5051, 1), (246833, 1)]) (.cons p2 (.cons p3 (.cons p5051 (.cons p246833 .nil)))) (by decide +kernel)
private theorem row21621 : Covered 21621 21622 :=
  one (certified_pair (j:=21621) (d:=801) p7480519297 p7480520899 (by decide +kernel))
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p37691 : Nat.Prime 37691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (3769, 1)]) (.cons p2 (.cons p5 (.cons p3769 .nil))) (by decide +kernel)
private theorem p7481211209 : Nat.Prime 7481211209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (577, 1), (37691, 1)]) (.cons p2 (.cons p43 (.cons p577 (.cons p37691 .nil)))) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p267186173 : Nat.Prime 267186173 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1823, 1), (3331, 1)]) (.cons p2 (.cons p11 (.cons p1823 (.cons p3331 .nil)))) (by decide +kernel)
private theorem p534372347 : Nat.Prime 534372347 :=
  certified_prime (a:=2) (f:=[(2, 1), (267186173, 1)]) (.cons p2 (.cons p267186173 .nil)) (by decide +kernel)
private theorem p7481212859 : Nat.Prime 7481212859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (534372347, 1)]) (.cons p2 (.cons p7 (.cons p534372347 .nil))) (by decide +kernel)
private theorem row21622 : Covered 21622 21623 :=
  one (certified_pair (j:=21622) (d:=825) p7481211209 p7481212859 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p43397 : Nat.Prime 43397 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (571, 1)]) (.cons p2 (.cons p19 (.cons p571 .nil))) (by decide +kernel)
private theorem p7481903183 : Nat.Prime 7481903183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (349, 1), (43397, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p349 (.cons p43397 .nil))))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p28776557 : Nat.Prime 28776557 :=
  certified_prime (a:=3) (f:=[(2, 2), (31, 1), (239, 1), (971, 1)]) (.cons p2 (.cons p31 (.cons p239 (.cons p971 .nil)))) (by decide +kernel)
private theorem p7481904821 : Nat.Prime 7481904821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (28776557, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p28776557 .nil)))) (by decide +kernel)
private theorem row21623 : Covered 21623 21624 :=
  one (certified_pair (j:=21623) (d:=819) p7481903183 p7481904821 (by decide +kernel))
private theorem p8237 : Nat.Prime 8237 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p29 (.cons p71 .nil))) (by decide +kernel)
private theorem p1202603 : Nat.Prime 1202603 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (8237, 1)]) (.cons p2 (.cons p73 (.cons p8237 .nil))) (by decide +kernel)
private theorem p7482595867 : Nat.Prime 7482595867 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (17, 1), (61, 1), (1202603, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p1202603 .nil))))) (by decide +kernel)
private theorem p7482596137 : Nat.Prime 7482596137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (157, 1), (191, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p157 (.cons p191 (.cons p281 .nil)))))) (by decide +kernel)
private theorem row21624 : Covered 21624 21625 :=
  one (certified_pair (j:=21624) (d:=135) p7482595867 p7482596137 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p748328803 : Nat.Prime 748328803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (41, 1), (211, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p211 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem p7483288031 : Nat.Prime 7483288031 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (748328803, 1)]) (.cons p2 (.cons p5 (.cons p748328803 .nil))) (by decide +kernel)
private theorem p7483288037 : Nat.Prime 7483288037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (37, 2), (167, 2)]) (.cons p2 (.cons p7 (.cons p37 (.cons p167 .nil)))) (by decide +kernel)
private theorem row21625 : Covered 21625 21626 :=
  one (certified_pair (j:=21625) (d:=3) p7483288031 p7483288037 (by decide +kernel))
private theorem p649651 : Nat.Prime 649651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (61, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p71 .nil))))) (by decide +kernel)
private theorem p23387437 : Nat.Prime 23387437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (649651, 1)]) (.cons p2 (.cons p3 (.cons p649651 .nil))) (by decide +kernel)
private theorem p3741989921 : Nat.Prime 3741989921 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (23387437, 1)]) (.cons p2 (.cons p5 (.cons p23387437 .nil))) (by decide +kernel)
private theorem p7483979843 : Nat.Prime 7483979843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3741989921, 1)]) (.cons p2 (.cons p3741989921 .nil)) (by decide +kernel)
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p4032317 : Nat.Prime 4032317 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (3833, 1)]) (.cons p2 (.cons p263 (.cons p3833 .nil))) (by decide +kernel)
private theorem p7483980353 : Nat.Prime 7483980353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (29, 1), (4032317, 1)]) (.cons p2 (.cons p29 (.cons p4032317 .nil))) (by decide +kernel)
private theorem row21626 : Covered 21626 21627 :=
  one (certified_pair (j:=21626) (d:=255) p7483979843 p7483980353 (by decide +kernel))
private theorem p204667 : Nat.Prime 204667 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p443 .nil))))) (by decide +kernel)
private theorem p7484672191 : Nat.Prime 7484672191 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (53, 1), (204667, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p53 (.cons p204667 .nil)))))) (by decide +kernel)
private theorem p14419 : Nat.Prime 14419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p7484672197 : Nat.Prime 7484672197 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 2), (14419, 2)]) (.cons p2 (.cons p3 (.cons p14419 .nil))) (by decide +kernel)
private theorem row21627 : Covered 21627 21628 :=
  one (certified_pair (j:=21627) (d:=3) p7484672191 p7484672197 (by decide +kernel))
private theorem p43633 : Nat.Prime 43633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p261799 : Nat.Prime 261799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43633, 1)]) (.cons p2 (.cons p3 (.cons p43633 .nil))) (by decide +kernel)
private theorem p1047197 : Nat.Prime 1047197 :=
  certified_prime (a:=2) (f:=[(2, 2), (261799, 1)]) (.cons p2 (.cons p261799 .nil)) (by decide +kernel)
private theorem p7485364157 : Nat.Prime 7485364157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1787, 1), (1047197, 1)]) (.cons p2 (.cons p1787 (.cons p1047197 .nil))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p7485364487 : Nat.Prime 7485364487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (67, 1), (769, 1), (4273, 1)]) (.cons p2 (.cons p17 (.cons p67 (.cons p769 (.cons p4273 .nil))))) (by decide +kernel)
private theorem row21628 : Covered 21628 21629 :=
  one (certified_pair (j:=21628) (d:=165) p7485364157 p7485364487 (by decide +kernel))
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p7486056371 : Nat.Prime 7486056371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (101, 1), (281, 1), (2029, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p101 (.cons p281 (.cons p2029 .nil)))))) (by decide +kernel)
private theorem p66839791 : Nat.Prime 66839791 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (97, 1), (103, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p103 (.cons p223 .nil)))))) (by decide +kernel)
private theorem p7486056593 : Nat.Prime 7486056593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (66839791, 1)]) (.cons p2 (.cons p7 (.cons p66839791 .nil))) (by decide +kernel)
private theorem row21629 : Covered 21629 21630 :=
  one (certified_pair (j:=21629) (d:=111) p7486056371 p7486056593 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p7486748587 : Nat.Prime 7486748587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (283, 1), (853, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p853 (.cons p1723 .nil))))) (by decide +kernel)
private theorem p8837 : Nat.Prime 8837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2)]) (.cons p2 (.cons p47 .nil)) (by decide +kernel)
private theorem p176741 : Nat.Prime 176741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (8837, 1)]) (.cons p2 (.cons p5 (.cons p8837 .nil))) (by decide +kernel)
private theorem p7486748761 : Nat.Prime 7486748761 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (353, 1), (176741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 (.cons p176741 .nil))))) (by decide +kernel)
private theorem row21630 : Covered 21630 21631 :=
  one (certified_pair (j:=21630) (d:=87) p7486748587 p7486748761 (by decide +kernel))
private theorem p11503 : Nat.Prime 11503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p20341 : Nat.Prime 20341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p3743720369 : Nat.Prime 3743720369 :=
  certified_prime (a:=3) (f:=[(2, 4), (11503, 1), (20341, 1)]) (.cons p2 (.cons p11503 (.cons p20341 .nil))) (by decide +kernel)
private theorem p7487440739 : Nat.Prime 7487440739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3743720369, 1)]) (.cons p2 (.cons p3743720369 .nil)) (by decide +kernel)
private theorem p15277 : Nat.Prime 15277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p233982533 : Nat.Prime 233982533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (547, 1), (15277, 1)]) (.cons p2 (.cons p7 (.cons p547 (.cons p15277 .nil)))) (by decide +kernel)
private theorem p7487441057 : Nat.Prime 7487441057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (233982533, 1)]) (.cons p2 (.cons p233982533 .nil)) (by decide +kernel)
private theorem row21631 : Covered 21631 21632 :=
  one (certified_pair (j:=21631) (d:=159) p7487440739 p7487441057 (by decide +kernel))
private theorem p202087 : Nat.Prime 202087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (103, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p109 .nil)))) (by decide +kernel)
private theorem p7488131699 : Nat.Prime 7488131699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (97, 1), (191, 1), (202087, 1)]) (.cons p2 (.cons p97 (.cons p191 (.cons p202087 .nil)))) (by decide +kernel)
private theorem p7488134609 : Nat.Prime 7488134609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (97, 1), (103, 1), (139, 1), (337, 1)]) (.cons p2 (.cons p97 (.cons p103 (.cons p139 (.cons p337 .nil))))) (by decide +kernel)
private theorem row21632 : Covered 21632 21633 :=
  one (certified_pair (j:=21632) (d:=1455) p7488131699 p7488134609 (by decide +kernel))
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p34739 : Nat.Prime 34739 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (1579, 1)]) (.cons p2 (.cons p11 (.cons p1579 .nil))) (by decide +kernel)
private theorem p7488825187 : Nat.Prime 7488825187 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (31, 1), (61, 1), (34739, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p61 (.cons p34739 .nil)))))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p7488825697 : Nat.Prime 7488825697 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 5), (3, 2), (11, 1), (1471, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1471 (.cons p1607 .nil))))) (by decide +kernel)
private theorem row21633 : Covered 21633 21634 :=
  one (certified_pair (j:=21633) (d:=255) p7488825187 p7488825697 (by decide +kernel))
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1078559 : Nat.Prime 1078559 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 2), (3191, 1)]) (.cons p2 (.cons p13 (.cons p3191 .nil))) (by decide +kernel)
private theorem p2157119 : Nat.Prime 2157119 :=
  certified_prime (a:=17) (f:=[(2, 1), (1078559, 1)]) (.cons p2 (.cons p1078559 .nil)) (by decide +kernel)
private theorem p534965513 : Nat.Prime 534965513 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (2157119, 1)]) (.cons p2 (.cons p31 (.cons p2157119 .nil))) (by decide +kernel)
private theorem p7489517183 : Nat.Prime 7489517183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (534965513, 1)]) (.cons p2 (.cons p7 (.cons p534965513 .nil))) (by decide +kernel)
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p15603163 : Nat.Prime 15603163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (601, 1), (4327, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p4327 .nil)))) (by decide +kernel)
private theorem p93618979 : Nat.Prime 93618979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (15603163, 1)]) (.cons p2 (.cons p3 (.cons p15603163 .nil))) (by decide +kernel)
private theorem p374475917 : Nat.Prime 374475917 :=
  certified_prime (a:=2) (f:=[(2, 2), (93618979, 1)]) (.cons p2 (.cons p93618979 .nil)) (by decide +kernel)
private theorem p7489518341 : Nat.Prime 7489518341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (374475917, 1)]) (.cons p2 (.cons p5 (.cons p374475917 .nil))) (by decide +kernel)
private theorem row21634 : Covered 21634 21635 :=
  one (certified_pair (j:=21634) (d:=579) p7489517183 p7489518341 (by decide +kernel))
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p7490210099 : Nat.Prime 7490210099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 2), (439, 1), (4217, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p439 (.cons p4217 .nil))))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17509 : Nat.Prime 17509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p1459 .nil))) (by decide +kernel)
private theorem p26737 : Nat.Prime 26737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p7490210129 : Nat.Prime 7490210129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17509, 1), (26737, 1)]) (.cons p2 (.cons p17509 (.cons p26737 .nil))) (by decide +kernel)
private theorem row21635 : Covered 21635 21636 :=
  one (certified_pair (j:=21635) (d:=15) p7490210099 p7490210129 (by decide +kernel))
private theorem p98213 : Nat.Prime 98213 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (571, 1)]) (.cons p2 (.cons p43 (.cons p571 .nil))) (by decide +kernel)
private theorem p7490901937 : Nat.Prime 7490901937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (227, 1), (98213, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 (.cons p98213 .nil))))) (by decide +kernel)
private theorem p7490903059 : Nat.Prime 7490903059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (29, 2), (281, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p281 (.cons p587 .nil))))) (by decide +kernel)
private theorem row21636 : Covered 21636 21637 :=
  one (certified_pair (j:=21636) (d:=561) p7490901937 p7490903059 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p7491594659 : Nat.Prime 7491594659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (811, 1), (1129, 1), (4091, 1)]) (.cons p2 (.cons p811 (.cons p1129 (.cons p4091 .nil)))) (by decide +kernel)
private theorem p162691 : Nat.Prime 162691 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p7491595169 : Nat.Prime 7491595169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (1439, 1), (162691, 1)]) (.cons p2 (.cons p1439 (.cons p162691 .nil))) (by decide +kernel)
private theorem row21637 : Covered 21637 21638 :=
  one (certified_pair (j:=21637) (d:=255) p7491594659 p7491595169 (by decide +kernel))
private theorem p6299 : Nat.Prime 6299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p1587349 : Nat.Prime 1587349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (6299, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6299 .nil)))) (by decide +kernel)
private theorem p7492287281 : Nat.Prime 7492287281 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (59, 1), (1587349, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p1587349 .nil)))) (by decide +kernel)
private theorem p3720103 : Nat.Prime 3720103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (43, 1), (14419, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p14419 .nil)))) (by decide +kernel)
private theorem p7492287443 : Nat.Prime 7492287443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (53, 1), (3720103, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p3720103 .nil)))) (by decide +kernel)
private theorem row21638 : Covered 21638 21639 :=
  one (certified_pair (j:=21638) (d:=81) p7492287281 p7492287443 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p7492979401 : Nat.Prime 7492979401 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (29, 1), (331, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p331 (.cons p1301 .nil)))))) (by decide +kernel)
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p16001 : Nat.Prime 16001 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p7492980283 : Nat.Prime 7492980283 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (4591, 1), (16001, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4591 (.cons p16001 .nil))))) (by decide +kernel)
private theorem row21639 : Covered 21639 21640 :=
  one (certified_pair (j:=21639) (d:=441) p7492979401 p7492980283 (by decide +kernel))
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p14653 : Nat.Prime 14653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p58613 : Nat.Prime 58613 :=
  certified_prime (a:=2) (f:=[(2, 2), (14653, 1)]) (.cons p2 (.cons p14653 .nil)) (by decide +kernel)
private theorem p7493672051 : Nat.Prime 7493672051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (2557, 1), (58613, 1)]) (.cons p2 (.cons p5 (.cons p2557 (.cons p58613 .nil)))) (by decide +kernel)
private theorem p41851 : Nat.Prime 41851 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 3), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7493672657 : Nat.Prime 7493672657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 2), (31, 1), (41851, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p41851 .nil)))) (by decide +kernel)
private theorem row21640 : Covered 21640 21641 :=
  one (certified_pair (j:=21640) (d:=303) p7493672051 p7493672657 (by decide +kernel))
private theorem p5322701 : Nat.Prime 5322701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 (.cons p101 .nil))))) (by decide +kernel)
private theorem p10645403 : Nat.Prime 10645403 :=
  certified_prime (a:=2) (f:=[(2, 1), (5322701, 1)]) (.cons p2 (.cons p5322701 .nil)) (by decide +kernel)
private theorem p7494363713 : Nat.Prime 7494363713 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (11, 1), (10645403, 1)]) (.cons p2 (.cons p11 (.cons p10645403 .nil))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p7494366083 : Nat.Prime 7494366083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (97, 1), (2237, 1), (2467, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p2237 (.cons p2467 .nil))))) (by decide +kernel)
private theorem row21641 : Covered 21641 21642 :=
  one (certified_pair (j:=21641) (d:=1185) p7494363713 p7494366083 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p92717 : Nat.Prime 92717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1783, 1)]) (.cons p2 (.cons p13 (.cons p1783 .nil))) (by decide +kernel)
private theorem p7495056847 : Nat.Prime 7495056847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (499, 1), (92717, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p92717 .nil)))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p7495058101 : Nat.Prime 7495058101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (4517, 1), (5531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4517 (.cons p5531 .nil))))) (by decide +kernel)
private theorem row21642 : Covered 21642 21643 :=
  one (certified_pair (j:=21642) (d:=627) p7495056847 p7495058101 (by decide +kernel))
private theorem p5591 : Nat.Prime 5591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p33547 : Nat.Prime 33547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5591, 1)]) (.cons p2 (.cons p3 (.cons p5591 .nil))) (by decide +kernel)
private theorem p939317 : Nat.Prime 939317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (33547, 1)]) (.cons p2 (.cons p7 (.cons p33547 .nil))) (by decide +kernel)
private theorem p107082139 : Nat.Prime 107082139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (939317, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p939317 .nil)))) (by decide +kernel)
private theorem p7495749731 : Nat.Prime 7495749731 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (107082139, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107082139 .nil)))) (by decide +kernel)
private theorem p21101 : Nat.Prime 21101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p7495750433 : Nat.Prime 7495750433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (17, 1), (653, 1), (21101, 1)]) (.cons p2 (.cons p17 (.cons p653 (.cons p21101 .nil)))) (by decide +kernel)
private theorem row21643 : Covered 21643 21644 :=
  one (certified_pair (j:=21643) (d:=351) p7495749731 p7495750433 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p7496442137 : Nat.Prime 7496442137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (277, 1), (1583, 1), (2137, 1)]) (.cons p2 (.cons p277 (.cons p1583 (.cons p2137 .nil)))) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p83537 : Nat.Prime 83537 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (227, 1)]) (.cons p2 (.cons p23 (.cons p227 .nil))) (by decide +kernel)
private theorem p7496443307 : Nat.Prime 7496443307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (4079, 1), (83537, 1)]) (.cons p2 (.cons p11 (.cons p4079 (.cons p83537 .nil)))) (by decide +kernel)
private theorem row21644 : Covered 21644 21645 :=
  one (certified_pair (j:=21644) (d:=585) p7496442137 p7496443307 (by decide +kernel))
private theorem p69499 : Nat.Prime 69499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7497135127 : Nat.Prime 7497135127 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (461, 1), (69499, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p461 (.cons p69499 .nil))))) (by decide +kernel)
private theorem p7497135661 : Nat.Prime 7497135661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (23, 1), (71, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p23 (.cons p71 (.cons p643 .nil)))))))) (by decide +kernel)
private theorem row21645 : Covered 21645 21646 :=
  one (certified_pair (j:=21645) (d:=267) p7497135127 p7497135661 (by decide +kernel))
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p676211 : Nat.Prime 676211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (3559, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3559 .nil)))) (by decide +kernel)
private theorem p48687193 : Nat.Prime 48687193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (676211, 1)]) (.cons p2 (.cons p3 (.cons p676211 .nil))) (by decide +kernel)
private theorem p7497827723 : Nat.Prime 7497827723 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (48687193, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p48687193 .nil)))) (by decide +kernel)
private theorem p21796013 : Nat.Prime 21796013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 2), (421, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p421 .nil)))) (by decide +kernel)
private theorem p7497828473 : Nat.Prime 7497828473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (21796013, 1)]) (.cons p2 (.cons p43 (.cons p21796013 .nil))) (by decide +kernel)
private theorem row21646 : Covered 21646 21647 :=
  one (certified_pair (j:=21646) (d:=375) p7497827723 p7497828473 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p22721 : Nat.Prime 22721 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p71 .nil))) (by decide +kernel)
private theorem p7498520747 : Nat.Prime 7498520747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (5323, 1), (22721, 1)]) (.cons p2 (.cons p31 (.cons p5323 (.cons p22721 .nil)))) (by decide +kernel)
private theorem p88301 : Nat.Prime 88301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (883, 1)]) (.cons p2 (.cons p5 (.cons p883 .nil))) (by decide +kernel)
private theorem p7498520921 : Nat.Prime 7498520921 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (193, 1), (88301, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p193 (.cons p88301 .nil))))) (by decide +kernel)
private theorem row21647 : Covered 21647 21648 :=
  one (certified_pair (j:=21647) (d:=87) p7498520747 p7498520921 (by decide +kernel))
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p60139 : Nat.Prime 60139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p7499213023 : Nat.Prime 7499213023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (2969, 1), (60139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2969 (.cons p60139 .nil))))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p43717 : Nat.Prime 43717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p3643 .nil))) (by decide +kernel)
private theorem p7499214181 : Nat.Prime 7499214181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (953, 1), (43717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p953 (.cons p43717 .nil))))) (by decide +kernel)
private theorem row21648 : Covered 21648 21649 :=
  one (certified_pair (j:=21648) (d:=579) p7499213023 p7499214181 (by decide +kernel))
private theorem p50593 : Nat.Prime 50593 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7499906321 : Nat.Prime 7499906321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (109, 1), (50593, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p109 (.cons p50593 .nil))))) (by decide +kernel)
private theorem p10623097 : Nat.Prime 10623097 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (11, 1), (17, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p263 .nil))))) (by decide +kernel)
private theorem p7499906483 : Nat.Prime 7499906483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (353, 1), (10623097, 1)]) (.cons p2 (.cons p353 (.cons p10623097 .nil))) (by decide +kernel)
private theorem row21649 : Covered 21649 21650 :=
  one (certified_pair (j:=21649) (d:=81) p7499906321 p7499906483 (by decide +kernel))
private theorem p85234081 : Nat.Prime 85234081 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (5, 1), (41, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p61 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p7500599129 : Nat.Prime 7500599129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (85234081, 1)]) (.cons p2 (.cons p11 (.cons p85234081 .nil))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p18287 : Nat.Prime 18287 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (223, 1)]) (.cons p2 (.cons p41 (.cons p223 .nil))) (by decide +kernel)
private theorem p2194441 : Nat.Prime 2194441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (18287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18287 .nil)))) (by decide +kernel)
private theorem p7500599339 : Nat.Prime 7500599339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1709, 1), (2194441, 1)]) (.cons p2 (.cons p1709 (.cons p2194441 .nil))) (by decide +kernel)
private theorem row21650 : Covered 21650 21651 :=
  one (certified_pair (j:=21650) (d:=105) p7500599129 p7500599339 (by decide +kernel))
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p7501291807 : Nat.Prime 7501291807 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (73, 1), (211, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 (.cons p211 (.cons p3529 .nil)))))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p18731 : Nat.Prime 18731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p1873 .nil))) (by decide +kernel)
private theorem p37463 : Nat.Prime 37463 :=
  certified_prime (a:=5) (f:=[(2, 1), (18731, 1)]) (.cons p2 (.cons p18731 .nil)) (by decide +kernel)
private theorem p7717379 : Nat.Prime 7717379 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (37463, 1)]) (.cons p2 (.cons p103 (.cons p37463 .nil))) (by decide +kernel)
private theorem p7501292389 : Nat.Prime 7501292389 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 5), (7717379, 1)]) (.cons p2 (.cons p3 (.cons p7717379 .nil))) (by decide +kernel)
private theorem row21651 : Covered 21651 21652 :=
  one (certified_pair (j:=21651) (d:=291) p7501291807 p7501292389 (by decide +kernel))
private theorem p100361 : Nat.Prime 100361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p193 .nil)))) (by decide +kernel)
private theorem p7501984751 : Nat.Prime 7501984751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (13, 1), (23, 1), (100361, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p100361 .nil))))) (by decide +kernel)
private theorem p11299 : Nat.Prime 11299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p45197 : Nat.Prime 45197 :=
  certified_prime (a:=2) (f:=[(2, 2), (11299, 1)]) (.cons p2 (.cons p11299 .nil)) (by decide +kernel)
private theorem p1175123 : Nat.Prime 1175123 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (45197, 1)]) (.cons p2 (.cons p13 (.cons p45197 .nil))) (by decide +kernel)
private theorem p1875496309 : Nat.Prime 1875496309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (1175123, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1175123 .nil))))) (by decide +kernel)
private theorem p7501985237 : Nat.Prime 7501985237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1875496309, 1)]) (.cons p2 (.cons p1875496309 .nil)) (by decide +kernel)
private theorem row21652 : Covered 21652 21653 :=
  one (certified_pair (j:=21652) (d:=243) p7501984751 p7501985237 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p256169 : Nat.Prime 256169 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (41, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p71 .nil)))) (by decide +kernel)
private theorem p7502677673 : Nat.Prime 7502677673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (523, 1), (256169, 1)]) (.cons p2 (.cons p7 (.cons p523 (.cons p256169 .nil)))) (by decide +kernel)
private theorem p6971 : Nat.Prime 6971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p7502678171 : Nat.Prime 7502678171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (487, 1), (6971, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p487 (.cons p6971 .nil)))))) (by decide +kernel)
private theorem row21653 : Covered 21653 21654 :=
  one (certified_pair (j:=21653) (d:=249) p7502677673 p7502678171 (by decide +kernel))
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p7503370741 : Nat.Prime 7503370741 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (2887, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2887 (.cons p4813 .nil))))) (by decide +kernel)
private theorem p37003 : Nat.Prime 37003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p881 .nil)))) (by decide +kernel)
private theorem p148013 : Nat.Prime 148013 :=
  certified_prime (a:=2) (f:=[(2, 2), (37003, 1)]) (.cons p2 (.cons p37003 .nil)) (by decide +kernel)
private theorem p7503371023 : Nat.Prime 7503371023 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (71, 1), (148013, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p71 (.cons p148013 .nil)))))) (by decide +kernel)
private theorem row21654 : Covered 21654 21655 :=
  one (certified_pair (j:=21654) (d:=141) p7503370741 p7503371023 (by decide +kernel))
private theorem p1898801 : Nat.Prime 1898801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (47, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p101 .nil)))) (by decide +kernel)
private theorem p3797603 : Nat.Prime 3797603 :=
  certified_prime (a:=2) (f:=[(2, 1), (1898801, 1)]) (.cons p2 (.cons p1898801 .nil)) (by decide +kernel)
private theorem p7504063529 : Nat.Prime 7504063529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (3797603, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p3797603 .nil)))) (by decide +kernel)
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p17189 : Nat.Prime 17189 :=
  certified_prime (a:=2) (f:=[(2, 2), (4297, 1)]) (.cons p2 (.cons p4297 .nil)) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p31183 : Nat.Prime 31183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5197, 1)]) (.cons p2 (.cons p3 (.cons p5197 .nil))) (by decide +kernel)
private theorem p7504064219 : Nat.Prime 7504064219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17189, 1), (31183, 1)]) (.cons p2 (.cons p7 (.cons p17189 (.cons p31183 .nil)))) (by decide +kernel)
private theorem row21655 : Covered 21655 21656 :=
  one (certified_pair (j:=21655) (d:=345) p7504063529 p7504064219 (by decide +kernel))
private theorem p116791 : Nat.Prime 116791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p229 .nil))))) (by decide +kernel)
private theorem p7504756079 : Nat.Prime 7504756079 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (19, 2), (89, 1), (116791, 1)]) (.cons p2 (.cons p19 (.cons p89 (.cons p116791 .nil)))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2285249 : Nat.Prime 2285249 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (5101, 1)]) (.cons p2 (.cons p7 (.cons p5101 .nil))) (by decide +kernel)
private theorem p7504757717 : Nat.Prime 7504757717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (821, 1), (2285249, 1)]) (.cons p2 (.cons p821 (.cons p2285249 .nil))) (by decide +kernel)
private theorem row21656 : Covered 21656 21657 :=
  one (certified_pair (j:=21656) (d:=819) p7504756079 p7504757717 (by decide +kernel))
private theorem p2270251 : Nat.Prime 2270251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 3), (1009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p7505449807 : Nat.Prime 7505449807 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (2270251, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p2270251 .nil))))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p93701 : Nat.Prime 93701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p7505450101 : Nat.Prime 7505450101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (89, 1), (93701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p93701 .nil))))) (by decide +kernel)
private theorem row21657 : Covered 21657 21658 :=
  one (certified_pair (j:=21657) (d:=147) p7505449807 p7505450101 (by decide +kernel))
private theorem p171029 : Nat.Prime 171029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 2), (23, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p342059 : Nat.Prime 342059 :=
  certified_prime (a:=2) (f:=[(2, 1), (171029, 1)]) (.cons p2 (.cons p171029 .nil)) (by decide +kernel)
private theorem p7506142697 : Nat.Prime 7506142697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (211, 1), (342059, 1)]) (.cons p2 (.cons p13 (.cons p211 (.cons p342059 .nil)))) (by decide +kernel)
private theorem p91807 : Nat.Prime 91807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p107 .nil))))) (by decide +kernel)
private theorem p3672281 : Nat.Prime 3672281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (91807, 1)]) (.cons p2 (.cons p5 (.cons p91807 .nil))) (by decide +kernel)
private theorem p7344563 : Nat.Prime 7344563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3672281, 1)]) (.cons p2 (.cons p3672281 .nil)) (by decide +kernel)
private theorem p7506143387 : Nat.Prime 7506143387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (7344563, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p7344563 .nil)))) (by decide +kernel)
private theorem row21658 : Covered 21658 21659 :=
  one (certified_pair (j:=21658) (d:=345) p7506142697 p7506143387 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1911109 : Nat.Prime 1911109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p7506836153 : Nat.Prime 7506836153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (491, 1), (1911109, 1)]) (.cons p2 (.cons p491 (.cons p1911109 .nil))) (by decide +kernel)
private theorem p21661 : Nat.Prime 21661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p750683617 : Nat.Prime 750683617 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19, 2), (21661, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p21661 .nil)))) (by decide +kernel)
private theorem p7506836171 : Nat.Prime 7506836171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (750683617, 1)]) (.cons p2 (.cons p5 (.cons p750683617 .nil))) (by decide +kernel)
private theorem row21659 : Covered 21659 21660 :=
  one (certified_pair (j:=21659) (d:=9) p7506836153 p7506836171 (by decide +kernel))
private theorem p206887 : Nat.Prime 206887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 .nil)))) (by decide +kernel)
private theorem p827549 : Nat.Prime 827549 :=
  certified_prime (a:=2) (f:=[(2, 2), (206887, 1)]) (.cons p2 (.cons p206887 .nil)) (by decide +kernel)
private theorem p1655099 : Nat.Prime 1655099 :=
  certified_prime (a:=2) (f:=[(2, 1), (827549, 1)]) (.cons p2 (.cons p827549 .nil)) (by decide +kernel)
private theorem p139028317 : Nat.Prime 139028317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1655099, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1655099 .nil)))) (by decide +kernel)
private theorem p7507529119 : Nat.Prime 7507529119 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (139028317, 1)]) (.cons p2 (.cons p3 (.cons p139028317 .nil))) (by decide +kernel)
private theorem p53281 : Nat.Prime 53281 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p319687 : Nat.Prime 319687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53281, 1)]) (.cons p2 (.cons p3 (.cons p53281 .nil))) (by decide +kernel)
private theorem p7507529509 : Nat.Prime 7507529509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (103, 1), (319687, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 (.cons p319687 .nil))))) (by decide +kernel)
private theorem row21660 : Covered 21660 21661 :=
  one (certified_pair (j:=21660) (d:=195) p7507529119 p7507529509 (by decide +kernel))
private theorem p7508222213 : Nat.Prime 7508222213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (281, 1), (359, 1), (809, 1)]) (.cons p2 (.cons p23 (.cons p281 (.cons p359 (.cons p809 .nil))))) (by decide +kernel)
private theorem p19056403 : Nat.Prime 19056403 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (467, 1), (2267, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p2267 .nil)))) (by decide +kernel)
private theorem p7508222783 : Nat.Prime 7508222783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (197, 1), (19056403, 1)]) (.cons p2 (.cons p197 (.cons p19056403 .nil))) (by decide +kernel)
private theorem row21661 : Covered 21661 21662 :=
  one (certified_pair (j:=21661) (d:=285) p7508222213 p7508222783 (by decide +kernel))
private theorem p56659 : Nat.Prime 56659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p71 .nil))))) (by decide +kernel)
private theorem p679909 : Nat.Prime 679909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (56659, 1)]) (.cons p2 (.cons p3 (.cons p56659 .nil))) (by decide +kernel)
private theorem p7508914997 : Nat.Prime 7508914997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (251, 1), (679909, 1)]) (.cons p2 (.cons p11 (.cons p251 (.cons p679909 .nil)))) (by decide +kernel)
private theorem p198859 : Nat.Prime 198859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p131 .nil))))) (by decide +kernel)
private theorem p12726977 : Nat.Prime 12726977 :=
  certified_prime (a:=3) (f:=[(2, 6), (198859, 1)]) (.cons p2 (.cons p198859 .nil)) (by decide +kernel)
private theorem p7508916431 : Nat.Prime 7508916431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (59, 1), (12726977, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p12726977 .nil)))) (by decide +kernel)
private theorem row21662 : Covered 21662 21663 :=
  one (certified_pair (j:=21662) (d:=717) p7508914997 p7508916431 (by decide +kernel))
private theorem p1251601441 : Nat.Prime 1251601441 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (19, 2), (31, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p31 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p7509608647 : Nat.Prime 7509608647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1251601441, 1)]) (.cons p2 (.cons p3 (.cons p1251601441 .nil))) (by decide +kernel)
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p7509609277 : Nat.Prime 7509609277 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (29, 1), (307, 1), (5407, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p307 (.cons p5407 .nil)))))) (by decide +kernel)
private theorem row21663 : Covered 21663 21664 :=
  one (certified_pair (j:=21663) (d:=315) p7509608647 p7509609277 (by decide +kernel))
private theorem p45697 : Nat.Prime 45697 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7510301951 : Nat.Prime 7510301951 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (19, 1), (173, 1), (45697, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p173 (.cons p45697 .nil))))) (by decide +kernel)
private theorem p75079 : Nat.Prime 75079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1877575633 : Nat.Prime 1877575633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (521, 1), (75079, 1)]) (.cons p2 (.cons p3 (.cons p521 (.cons p75079 .nil)))) (by decide +kernel)
private theorem p7510302533 : Nat.Prime 7510302533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1877575633, 1)]) (.cons p2 (.cons p1877575633 .nil)) (by decide +kernel)
private theorem row21664 : Covered 21664 21665 :=
  one (certified_pair (j:=21664) (d:=291) p7510301951 p7510302533 (by decide +kernel))
private theorem p10729993 : Nat.Prime 10729993 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (17, 3)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p7510995101 : Nat.Prime 7510995101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (10729993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p10729993 .nil)))) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p16747 : Nat.Prime 16747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p2791 .nil))) (by decide +kernel)
private theorem p7510996007 : Nat.Prime 7510996007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (67, 1), (3347, 1), (16747, 1)]) (.cons p2 (.cons p67 (.cons p3347 (.cons p16747 .nil)))) (by decide +kernel)
private theorem row21665 : Covered 21665 21666 :=
  one (certified_pair (j:=21665) (d:=453) p7510995101 p7510996007 (by decide +kernel))
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p304907 : Nat.Prime 304907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (751, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p751 .nil)))) (by decide +kernel)
private theorem p1251948143 : Nat.Prime 1251948143 :=
  certified_prime (a:=5) (f:=[(2, 1), (2053, 1), (304907, 1)]) (.cons p2 (.cons p2053 (.cons p304907 .nil))) (by decide +kernel)
private theorem p7511688859 : Nat.Prime 7511688859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1251948143, 1)]) (.cons p2 (.cons p3 (.cons p1251948143 .nil))) (by decide +kernel)
private theorem p298937 : Nat.Prime 298937 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (43, 1), (79, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p79 .nil)))) (by decide +kernel)
private theorem p7511688937 : Nat.Prime 7511688937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (349, 1), (298937, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p298937 .nil)))) (by decide +kernel)
private theorem row21666 : Covered 21666 21667 :=
  one (certified_pair (j:=21666) (d:=39) p7511688859 p7511688937 (by decide +kernel))
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7512382247 : Nat.Prime 7512382247 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (17, 1), (37, 1), (1459, 1), (4093, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p1459 (.cons p4093 .nil))))) (by decide +kernel)
private theorem p176347 : Nat.Prime 176347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p101 .nil)))) (by decide +kernel)
private theorem p75123823 : Nat.Prime 75123823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (176347, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p176347 .nil)))) (by decide +kernel)
private theorem p7512382301 : Nat.Prime 7512382301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (75123823, 1)]) (.cons p2 (.cons p5 (.cons p75123823 .nil))) (by decide +kernel)
private theorem row21667 : Covered 21667 21668 :=
  one (certified_pair (j:=21667) (d:=27) p7512382247 p7512382301 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p969179 : Nat.Prime 969179 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (37, 1), (1871, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p220972813 : Nat.Prime 220972813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (969179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p969179 .nil)))) (by decide +kernel)
private theorem p7513075643 : Nat.Prime 7513075643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (220972813, 1)]) (.cons p2 (.cons p17 (.cons p220972813 .nil))) (by decide +kernel)
private theorem p9929 : Nat.Prime 9929 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (73, 1)]) (.cons p2 (.cons p17 (.cons p73 .nil))) (by decide +kernel)
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p18917 : Nat.Prime 18917 :=
  certified_prime (a:=2) (f:=[(2, 2), (4729, 1)]) (.cons p2 (.cons p4729 .nil)) (by decide +kernel)
private theorem p7513075721 : Nat.Prime 7513075721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (9929, 1), (18917, 1)]) (.cons p2 (.cons p5 (.cons p9929 (.cons p18917 .nil)))) (by decide +kernel)
private theorem row21668 : Covered 21668 21669 :=
  one (certified_pair (j:=21668) (d:=39) p7513075643 p7513075721 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7513769071 : Nat.Prime 7513769071 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (673, 1), (6529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p673 (.cons p6529 .nil)))))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p7513769173 : Nat.Prime 7513769173 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (13, 1), (787, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p787 (.cons p1249 .nil)))))) (by decide +kernel)
private theorem row21669 : Covered 21669 21670 :=
  one (certified_pair (j:=21669) (d:=51) p7513769071 p7513769173 (by decide +kernel))
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p72019 : Nat.Prime 72019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (4001, 1)]) (.cons p2 (.cons p3 (.cons p4001 .nil))) (by decide +kernel)
private theorem p751446247 : Nat.Prime 751446247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (47, 1), (72019, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p47 (.cons p72019 .nil))))) (by decide +kernel)
private theorem p7514462471 : Nat.Prime 7514462471 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (751446247, 1)]) (.cons p2 (.cons p5 (.cons p751446247 .nil))) (by decide +kernel)
private theorem p5923 : Nat.Prime 5923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p10937 : Nat.Prime 10937 :=
  certified_prime (a:=3) (f:=[(2, 3), (1367, 1)]) (.cons p2 (.cons p1367 .nil)) (by decide +kernel)
private theorem p7514462717 : Nat.Prime 7514462717 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (29, 1), (5923, 1), (10937, 1)]) (.cons p2 (.cons p29 (.cons p5923 (.cons p10937 .nil)))) (by decide +kernel)
private theorem row21670 : Covered 21670 21671 :=
  one (certified_pair (j:=21670) (d:=123) p7514462471 p7514462717 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p3634021 : Nat.Prime 3634021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1553 .nil))))) (by decide +kernel)
private theorem p7515155429 : Nat.Prime 7515155429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (47, 1), (3634021, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p3634021 .nil)))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p941513 : Nat.Prime 941513 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (823, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p823 .nil)))) (by decide +kernel)
private theorem p7515156767 : Nat.Prime 7515156767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (307, 1), (941513, 1)]) (.cons p2 (.cons p13 (.cons p307 (.cons p941513 .nil)))) (by decide +kernel)
private theorem row21671 : Covered 21671 21672 :=
  one (certified_pair (j:=21671) (d:=669) p7515155429 p7515156767 (by decide +kernel))
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p56009 : Nat.Prime 56009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7001, 1)]) (.cons p2 (.cons p7001 .nil)) (by decide +kernel)
private theorem p7515847711 : Nat.Prime 7515847711 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (71, 1), (56009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 (.cons p56009 .nil)))))) (by decide +kernel)
private theorem p15809 : Nat.Prime 15809 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (19, 1)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p626320963 : Nat.Prime 626320963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (31, 1), (71, 1), (15809, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p71 (.cons p15809 .nil))))) (by decide +kernel)
private theorem p7515851557 : Nat.Prime 7515851557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (626320963, 1)]) (.cons p2 (.cons p3 (.cons p626320963 .nil))) (by decide +kernel)
private theorem row21672 : Covered 21672 21673 :=
  one (certified_pair (j:=21672) (d:=1923) p7515847711 p7515851557 (by decide +kernel))
private theorem p13422397 : Nat.Prime 13422397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (139, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p139 (.cons p619 .nil))))) (by decide +kernel)
private theorem p3758271161 : Nat.Prime 3758271161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (13422397, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13422397 .nil)))) (by decide +kernel)
private theorem p7516542323 : Nat.Prime 7516542323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3758271161, 1)]) (.cons p2 (.cons p3758271161 .nil)) (by decide +kernel)
private theorem p23297 : Nat.Prime 23297 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p7516544081 : Nat.Prime 7516544081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (109, 1), (23297, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p109 (.cons p23297 .nil))))) (by decide +kernel)
private theorem row21673 : Covered 21673 21674 :=
  one (certified_pair (j:=21673) (d:=879) p7516542323 p7516544081 (by decide +kernel))
private theorem p22369 : Nat.Prime 22369 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p110547599 : Nat.Prime 110547599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1), (22369, 1)]) (.cons p2 (.cons p7 (.cons p353 (.cons p22369 .nil)))) (by decide +kernel)
private theorem p7517236733 : Nat.Prime 7517236733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (110547599, 1)]) (.cons p2 (.cons p17 (.cons p110547599 .nil))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p111847 : Nat.Prime 111847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p7517236871 : Nat.Prime 7517236871 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (47, 1), (111847, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p47 (.cons p111847 .nil)))))) (by decide +kernel)
private theorem row21674 : Covered 21674 21675 :=
  one (certified_pair (j:=21674) (d:=69) p7517236733 p7517236871 (by decide +kernel))
private theorem p262681 : Nat.Prime 262681 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p199 .nil))))) (by decide +kernel)
private theorem p7517930221 : Nat.Prime 7517930221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (53, 1), (262681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p262681 .nil))))) (by decide +kernel)
private theorem p1252988441 : Nat.Prime 1252988441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (19, 1), (67, 1), (2237, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p67 (.cons p2237 .nil)))))) (by decide +kernel)
private theorem p7517930647 : Nat.Prime 7517930647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1252988441, 1)]) (.cons p2 (.cons p3 (.cons p1252988441 .nil))) (by decide +kernel)
private theorem row21675 : Covered 21675 21676 :=
  one (certified_pair (j:=21675) (d:=213) p7517930221 p7517930647 (by decide +kernel))
private theorem p7518622919 : Nat.Prime 7518622919 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (79, 1), (113, 1), (373, 1), (1129, 1)]) (.cons p2 (.cons p79 (.cons p113 (.cons p373 (.cons p1129 .nil))))) (by decide +kernel)
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p7518625277 : Nat.Prime 7518625277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (347, 1), (727, 1), (7451, 1)]) (.cons p2 (.cons p347 (.cons p727 (.cons p7451 .nil)))) (by decide +kernel)
private theorem row21676 : Covered 21676 21677 :=
  one (certified_pair (j:=21676) (d:=1179) p7518622919 p7518625277 (by decide +kernel))
private theorem p6143233 : Nat.Prime 6143233 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (19, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p421 .nil)))) (by decide +kernel)
private theorem p221156389 : Nat.Prime 221156389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (6143233, 1)]) (.cons p2 (.cons p3 (.cons p6143233 .nil))) (by decide +kernel)
private theorem p7519317227 : Nat.Prime 7519317227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (221156389, 1)]) (.cons p2 (.cons p17 (.cons p221156389 .nil))) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p648217 : Nat.Prime 648217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (3001, 1)]) (.cons p2 (.cons p3 (.cons p3001 .nil))) (by decide +kernel)
private theorem p6482171 : Nat.Prime 6482171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (648217, 1)]) (.cons p2 (.cons p5 (.cons p648217 .nil))) (by decide +kernel)
private theorem p7519318361 : Nat.Prime 7519318361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (6482171, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p6482171 .nil)))) (by decide +kernel)
private theorem row21677 : Covered 21677 21678 :=
  one (certified_pair (j:=21677) (d:=567) p7519317227 p7519318361 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p9949 : Nat.Prime 9949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p104444603 : Nat.Prime 104444603 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (181, 1), (9949, 1)]) (.cons p2 (.cons p29 (.cons p181 (.cons p9949 .nil)))) (by decide +kernel)
private theorem p7520011417 : Nat.Prime 7520011417 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (104444603, 1)]) (.cons p2 (.cons p3 (.cons p104444603 .nil))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p367547 : Nat.Prime 367547 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (6337, 1)]) (.cons p2 (.cons p29 (.cons p6337 .nil))) (by decide +kernel)
private theorem p1253335271 : Nat.Prime 1253335271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (367547, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p367547 .nil))))) (by decide +kernel)
private theorem p7520011627 : Nat.Prime 7520011627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1253335271, 1)]) (.cons p2 (.cons p3 (.cons p1253335271 .nil))) (by decide +kernel)
private theorem row21678 : Covered 21678 21679 :=
  one (certified_pair (j:=21678) (d:=105) p7520011417 p7520011627 (by decide +kernel))
private theorem p237997 : Nat.Prime 237997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p601 .nil)))) (by decide +kernel)
private theorem p7520705201 : Nat.Prime 7520705201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (79, 1), (237997, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p237997 .nil)))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p7520705363 : Nat.Prime 7520705363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (107, 1), (1151, 1), (1607, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p1151 (.cons p1607 .nil))))) (by decide +kernel)
private theorem row21679 : Covered 21679 21680 :=
  one (certified_pair (j:=21679) (d:=81) p7520705201 p7520705363 (by decide +kernel))
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p42923 : Nat.Prime 42923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1951, 1)]) (.cons p2 (.cons p11 (.cons p1951 .nil))) (by decide +kernel)
private theorem p85847 : Nat.Prime 85847 :=
  certified_prime (a:=5) (f:=[(2, 1), (42923, 1)]) (.cons p2 (.cons p42923 .nil)) (by decide +kernel)
private theorem p7521399059 : Nat.Prime 7521399059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (617, 1), (85847, 1)]) (.cons p2 (.cons p71 (.cons p617 (.cons p85847 .nil)))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p29059 : Nat.Prime 29059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p167 .nil)))) (by decide +kernel)
private theorem p7521399089 : Nat.Prime 7521399089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (2311, 1), (29059, 1)]) (.cons p2 (.cons p7 (.cons p2311 (.cons p29059 .nil)))) (by decide +kernel)
private theorem row21680 : Covered 21680 21681 :=
  one (certified_pair (j:=21680) (d:=15) p7521399059 p7521399089 (by decide +kernel))
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p7522092667 : Nat.Prime 7522092667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (499, 1), (4007, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p499 (.cons p4007 .nil)))))) (by decide +kernel)
private theorem p28492777 : Nat.Prime 28492777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (73, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 (.cons p139 .nil))))) (by decide +kernel)
private theorem p7522093129 : Nat.Prime 7522093129 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (28492777, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p28492777 .nil)))) (by decide +kernel)
private theorem row21681 : Covered 21681 21682 :=
  one (certified_pair (j:=21681) (d:=231) p7522092667 p7522093129 (by decide +kernel))
private theorem p1728581 : Nat.Prime 1728581 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (12347, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p12347 .nil)))) (by decide +kernel)
private theorem p3457163 : Nat.Prime 3457163 :=
  certified_prime (a:=2) (f:=[(2, 1), (1728581, 1)]) (.cons p2 (.cons p1728581 .nil)) (by decide +kernel)
private theorem p940348337 : Nat.Prime 940348337 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (3457163, 1)]) (.cons p2 (.cons p17 (.cons p3457163 .nil))) (by decide +kernel)
private theorem p7522786697 : Nat.Prime 7522786697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (940348337, 1)]) (.cons p2 (.cons p940348337 .nil)) (by decide +kernel)
private theorem p7522786811 : Nat.Prime 7522786811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (193, 1), (223, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p193 (.cons p223 (.cons p227 .nil))))))) (by decide +kernel)
private theorem row21682 : Covered 21682 21683 :=
  one (certified_pair (j:=21682) (d:=57) p7522786697 p7522786811 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p52517 : Nat.Prime 52517 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (691, 1)]) (.cons p2 (.cons p19 (.cons p691 .nil))) (by decide +kernel)
private theorem p7523480387 : Nat.Prime 7523480387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (83, 1), (863, 1), (52517, 1)]) (.cons p2 (.cons p83 (.cons p863 (.cons p52517 .nil)))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p2733823 : Nat.Prime 2733823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1669 .nil))))) (by decide +kernel)
private theorem p7523480897 : Nat.Prime 7523480897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (43, 1), (2733823, 1)]) (.cons p2 (.cons p43 (.cons p2733823 .nil))) (by decide +kernel)
private theorem row21683 : Covered 21683 21684 :=
  one (certified_pair (j:=21683) (d:=255) p7523480387 p7523480897 (by decide +kernel))
private theorem p162713 : Nat.Prime 162713 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (43, 2)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p7524174547 : Nat.Prime 7524174547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (367, 1), (162713, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 (.cons p162713 .nil))))) (by decide +kernel)
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p87037 : Nat.Prime 87037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7253, 1)]) (.cons p2 (.cons p3 (.cons p7253 .nil))) (by decide +kernel)
private theorem p7524174577 : Nat.Prime 7524174577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (1801, 1), (87037, 1)]) (.cons p2 (.cons p3 (.cons p1801 (.cons p87037 .nil)))) (by decide +kernel)
private theorem row21684 : Covered 21684 21685 :=
  one (certified_pair (j:=21684) (d:=15) p7524174547 p7524174577 (by decide +kernel))
private theorem p9781 : Nat.Prime 9781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p58687 : Nat.Prime 58687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (9781, 1)]) (.cons p2 (.cons p3 (.cons p9781 .nil))) (by decide +kernel)
private theorem p352123 : Nat.Prime 352123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (58687, 1)]) (.cons p2 (.cons p3 (.cons p58687 .nil))) (by decide +kernel)
private theorem p7524868511 : Nat.Prime 7524868511 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (2137, 1), (352123, 1)]) (.cons p2 (.cons p5 (.cons p2137 (.cons p352123 .nil)))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p7524868517 : Nat.Prime 7524868517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (3943, 2)]) (.cons p2 (.cons p11 (.cons p3943 .nil))) (by decide +kernel)
private theorem row21685 : Covered 21685 21686 :=
  one (certified_pair (j:=21685) (d:=3) p7524868511 p7524868517 (by decide +kernel))
private theorem p5140411 : Nat.Prime 5140411 :=
  certified_prime (a:=26) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p421 .nil)))))) (by decide +kernel)
private theorem p30842467 : Nat.Prime 30842467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5140411, 1)]) (.cons p2 (.cons p3 (.cons p5140411 .nil))) (by decide +kernel)
private theorem p7525561949 : Nat.Prime 7525561949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (30842467, 1)]) (.cons p2 (.cons p61 (.cons p30842467 .nil))) (by decide +kernel)
private theorem p2127067 : Nat.Prime 2127067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (241, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p7525563047 : Nat.Prime 7525563047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (61, 1), (2127067, 1)]) (.cons p2 (.cons p29 (.cons p61 (.cons p2127067 .nil)))) (by decide +kernel)
private theorem row21686 : Covered 21686 21687 :=
  one (certified_pair (j:=21686) (d:=549) p7525561949 p7525563047 (by decide +kernel))
private theorem p250875203 : Nat.Prime 250875203 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (67, 1), (211, 1), (467, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p211 (.cons p467 .nil))))) (by decide +kernel)
private theorem p7526256091 : Nat.Prime 7526256091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (250875203, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p250875203 .nil)))) (by decide +kernel)
private theorem p79411 : Nat.Prime 79411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2647 .nil)))) (by decide +kernel)
private theorem p7526256937 : Nat.Prime 7526256937 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (359, 1), (79411, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p359 (.cons p79411 .nil))))) (by decide +kernel)
private theorem row21687 : Covered 21687 21688 :=
  one (certified_pair (j:=21687) (d:=423) p7526256091 p7526256937 (by decide +kernel))
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p884483 : Nat.Prime 884483 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (4969, 1)]) (.cons p2 (.cons p89 (.cons p4969 .nil))) (by decide +kernel)
private theorem p7526950331 : Nat.Prime 7526950331 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (23, 1), (37, 1), (884483, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p37 (.cons p884483 .nil))))) (by decide +kernel)
private theorem p21683 : Nat.Prime 21683 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (293, 1)]) (.cons p2 (.cons p37 (.cons p293 .nil))) (by decide +kernel)
private theorem p8326273 : Nat.Prime 8326273 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (21683, 1)]) (.cons p2 (.cons p3 (.cons p21683 .nil))) (by decide +kernel)
private theorem p7526950793 : Nat.Prime 7526950793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (113, 1), (8326273, 1)]) (.cons p2 (.cons p113 (.cons p8326273 .nil))) (by decide +kernel)
private theorem row21688 : Covered 21688 21689 :=
  one (certified_pair (j:=21688) (d:=231) p7526950331 p7526950793 (by decide +kernel))
private theorem p36190597 : Nat.Prime 36190597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (139, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p139 (.cons p1669 .nil))))) (by decide +kernel)
private theorem p7527644177 : Nat.Prime 7527644177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (36190597, 1)]) (.cons p2 (.cons p13 (.cons p36190597 .nil))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3763822553 : Nat.Prime 3763822553 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (67, 1), (827, 1), (1213, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p827 (.cons p1213 .nil))))) (by decide +kernel)
private theorem p7527645107 : Nat.Prime 7527645107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3763822553, 1)]) (.cons p2 (.cons p3763822553 .nil)) (by decide +kernel)
private theorem row21689 : Covered 21689 21690 :=
  one (certified_pair (j:=21689) (d:=465) p7527644177 p7527645107 (by decide +kernel))
private theorem p7528338709 : Nat.Prime 7528338709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (83, 1), (337, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p337 (.cons p2039 .nil)))))) (by decide +kernel)
private theorem p1254723133 : Nat.Prime 1254723133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (37, 1), (181, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p181 (.cons p1201 .nil)))))) (by decide +kernel)
private theorem p7528338799 : Nat.Prime 7528338799 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (1254723133, 1)]) (.cons p2 (.cons p3 (.cons p1254723133 .nil))) (by decide +kernel)
private theorem row21690 : Covered 21690 21691 :=
  one (certified_pair (j:=21690) (d:=45) p7528338709 p7528338799 (by decide +kernel))
private theorem p87433 : Nat.Prime 87433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p3643 .nil))) (by decide +kernel)
private theorem p4546517 : Nat.Prime 4546517 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (87433, 1)]) (.cons p2 (.cons p13 (.cons p87433 .nil))) (by decide +kernel)
private theorem p1882258039 : Nat.Prime 1882258039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (23, 1), (4546517, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p4546517 .nil)))) (by decide +kernel)
private theorem p7529032157 : Nat.Prime 7529032157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1882258039, 1)]) (.cons p2 (.cons p1882258039 .nil)) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p313031 : Nat.Prime 313031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (1361, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p626063 : Nat.Prime 626063 :=
  certified_prime (a:=5) (f:=[(2, 1), (313031, 1)]) (.cons p2 (.cons p313031 .nil)) (by decide +kernel)
private theorem p7529033639 : Nat.Prime 7529033639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (859, 1), (626063, 1)]) (.cons p2 (.cons p7 (.cons p859 (.cons p626063 .nil)))) (by decide +kernel)
private theorem row21691 : Covered 21691 21692 :=
  one (certified_pair (j:=21691) (d:=741) p7529032157 p7529033639 (by decide +kernel))
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p64037 : Nat.Prime 64037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2287, 1)]) (.cons p2 (.cons p7 (.cons p2287 .nil))) (by decide +kernel)
private theorem p7529726609 : Nat.Prime 7529726609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7349, 1), (64037, 1)]) (.cons p2 (.cons p7349 (.cons p64037 .nil))) (by decide +kernel)
private theorem p1498751 : Nat.Prime 1498751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 4), (11, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p2997503 : Nat.Prime 2997503 :=
  certified_prime (a:=5) (f:=[(2, 1), (1498751, 1)]) (.cons p2 (.cons p1498751 .nil)) (by decide +kernel)
private theorem p3764863769 : Nat.Prime 3764863769 :=
  certified_prime (a:=3) (f:=[(2, 3), (157, 1), (2997503, 1)]) (.cons p2 (.cons p157 (.cons p2997503 .nil))) (by decide +kernel)
private theorem p7529727539 : Nat.Prime 7529727539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3764863769, 1)]) (.cons p2 (.cons p3764863769 .nil)) (by decide +kernel)
private theorem row21692 : Covered 21692 21693 :=
  one (certified_pair (j:=21692) (d:=465) p7529726609 p7529727539 (by decide +kernel))
private theorem p6143 : Nat.Prime 6143 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p37 (.cons p83 .nil))) (by decide +kernel)
private theorem p7530421123 : Nat.Prime 7530421123 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 4), (7, 1), (23, 1), (47, 1), (6143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p47 (.cons p6143 .nil)))))) (by decide +kernel)
private theorem p182423 : Nat.Prime 182423 :=
  certified_prime (a:=5) (f:=[(2, 1), (197, 1), (463, 1)]) (.cons p2 (.cons p197 (.cons p463 .nil))) (by decide +kernel)
private theorem p7530421441 : Nat.Prime 7530421441 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 6), (3, 1), (5, 1), (43, 1), (182423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p182423 .nil))))) (by decide +kernel)
private theorem row21693 : Covered 21693 21694 :=
  one (certified_pair (j:=21693) (d:=159) p7530421123 p7530421441 (by decide +kernel))
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p22150339 : Nat.Prime 22150339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (5437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p5437 .nil))))) (by decide +kernel)
private theorem p7531115261 : Nat.Prime 7531115261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (22150339, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p22150339 .nil)))) (by decide +kernel)
private theorem p12433 : Nat.Prime 12433 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p80118253 : Nat.Prime 80118253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (179, 1), (12433, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p12433 .nil)))) (by decide +kernel)
private theorem p7531115783 : Nat.Prime 7531115783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (47, 1), (80118253, 1)]) (.cons p2 (.cons p47 (.cons p80118253 .nil))) (by decide +kernel)
private theorem row21694 : Covered 21694 21695 :=
  one (certified_pair (j:=21694) (d:=261) p7531115261 p7531115783 (by decide +kernel))
private theorem p20117 : Nat.Prime 20117 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (107, 1)]) (.cons p2 (.cons p47 (.cons p107 .nil))) (by decide +kernel)
private theorem p1810531 : Nat.Prime 1810531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (20117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20117 .nil)))) (by decide +kernel)
private theorem p941476121 : Nat.Prime 941476121 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (1810531, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1810531 .nil)))) (by decide +kernel)
private theorem p7531808969 : Nat.Prime 7531808969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (941476121, 1)]) (.cons p2 (.cons p941476121 .nil)) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p91851349 : Nat.Prime 91851349 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (47, 1), (149, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p149 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p7531810619 : Nat.Prime 7531810619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (91851349, 1)]) (.cons p2 (.cons p41 (.cons p91851349 .nil))) (by decide +kernel)
private theorem row21695 : Covered 21695 21696 :=
  one (certified_pair (j:=21695) (d:=825) p7531808969 p7531810619 (by decide +kernel))
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p31387 : Nat.Prime 31387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p5231 .nil))) (by decide +kernel)
private theorem p7532503357 : Nat.Prime 7532503357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (2857, 1), (31387, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2857 (.cons p31387 .nil))))) (by decide +kernel)
private theorem p2771341 : Nat.Prime 2771341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (13, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p17 (.cons p19 .nil))))))) (by decide +kernel)
private theorem p7532504839 : Nat.Prime 7532504839 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (151, 1), (2771341, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p2771341 .nil)))) (by decide +kernel)
private theorem row21696 : Covered 21696 21697 :=
  one (certified_pair (j:=21696) (d:=741) p7532503357 p7532504839 (by decide +kernel))
private theorem p98809 : Nat.Prime 98809 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (23, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p179 .nil)))) (by decide +kernel)
private theorem p7533198161 : Nat.Prime 7533198161 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (5, 1), (953, 1), (98809, 1)]) (.cons p2 (.cons p5 (.cons p953 (.cons p98809 .nil)))) (by decide +kernel)
private theorem p11701 : Nat.Prime 11701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5803697 : Nat.Prime 5803697 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (11701, 1)]) (.cons p2 (.cons p31 (.cons p11701 .nil))) (by decide +kernel)
private theorem p7533198707 : Nat.Prime 7533198707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (59, 1), (5803697, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p5803697 .nil)))) (by decide +kernel)
private theorem row21697 : Covered 21697 21698 :=
  one (certified_pair (j:=21697) (d:=273) p7533198161 p7533198707 (by decide +kernel))
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p52181 : Nat.Prime 52181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2609, 1)]) (.cons p2 (.cons p5 (.cons p2609 .nil))) (by decide +kernel)
private theorem p7533892781 : Nat.Prime 7533892781 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7219, 1), (52181, 1)]) (.cons p2 (.cons p5 (.cons p7219 (.cons p52181 .nil)))) (by decide +kernel)
private theorem p221585083 : Nat.Prime 221585083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (37, 1), (43397, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p43397 .nil))))) (by decide +kernel)
private theorem p7533892823 : Nat.Prime 7533892823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (221585083, 1)]) (.cons p2 (.cons p17 (.cons p221585083 .nil))) (by decide +kernel)
private theorem row21698 : Covered 21698 21699 :=
  one (certified_pair (j:=21698) (d:=21) p7533892781 p7533892823 (by decide +kernel))
private theorem p150247 : Nat.Prime 150247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p491 .nil)))) (by decide +kernel)
private theorem p7534586557 : Nat.Prime 7534586557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (199, 1), (150247, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199 (.cons p150247 .nil))))) (by decide +kernel)
private theorem p76777 : Nat.Prime 76777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p457 .nil)))) (by decide +kernel)
private theorem p43302229 : Nat.Prime 43302229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (47, 1), (76777, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p76777 .nil)))) (by decide +kernel)
private theorem p7534587847 : Nat.Prime 7534587847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (43302229, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43302229 .nil)))) (by decide +kernel)
private theorem row21699 : Covered 21699 21700 :=
  one (certified_pair (j:=21699) (d:=645) p7534586557 p7534587847 (by decide +kernel))
private theorem p579637 : Nat.Prime 579637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (1789, 1)]) (.cons p2 (.cons p3 (.cons p1789 .nil))) (by decide +kernel)
private theorem p7535281001 : Nat.Prime 7535281001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 3), (13, 1), (579637, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p579637 .nil)))) (by decide +kernel)
private theorem p221625949 : Nat.Prime 221625949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (313031, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p313031 .nil)))) (by decide +kernel)
private theorem p7535282267 : Nat.Prime 7535282267 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (221625949, 1)]) (.cons p2 (.cons p17 (.cons p221625949 .nil))) (by decide +kernel)
private theorem row21700 : Covered 21700 21701 :=
  one (certified_pair (j:=21700) (d:=633) p7535281001 p7535282267 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2570251 : Nat.Prime 2570251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (23, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p149 .nil))))) (by decide +kernel)
private theorem p7535975933 : Nat.Prime 7535975933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (733, 1), (2570251, 1)]) (.cons p2 (.cons p733 (.cons p2570251 .nil))) (by decide +kernel)
private theorem p45763 : Nat.Prime 45763 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p263 .nil)))) (by decide +kernel)
private theorem p7535976263 : Nat.Prime 7535976263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (137, 1), (601, 1), (45763, 1)]) (.cons p2 (.cons p137 (.cons p601 (.cons p45763 .nil)))) (by decide +kernel)
private theorem row21701 : Covered 21701 21702 :=
  one (certified_pair (j:=21701) (d:=165) p7535975933 p7535976263 (by decide +kernel))
private theorem p10828549 : Nat.Prime 10828549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 2), (313, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p313 .nil)))) (by decide +kernel)
private theorem p628055843 : Nat.Prime 628055843 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (10828549, 1)]) (.cons p2 (.cons p29 (.cons p10828549 .nil))) (by decide +kernel)
private theorem p7536670117 : Nat.Prime 7536670117 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (628055843, 1)]) (.cons p2 (.cons p3 (.cons p628055843 .nil))) (by decide +kernel)
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p40763 : Nat.Prime 40763 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (229, 1)]) (.cons p2 (.cons p89 (.cons p229 .nil))) (by decide +kernel)
private theorem p7536671071 : Nat.Prime 7536671071 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6163, 1), (40763, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6163 (.cons p40763 .nil))))) (by decide +kernel)
private theorem row21702 : Covered 21702 21703 :=
  one (certified_pair (j:=21702) (d:=477) p7536670117 p7536671071 (by decide +kernel))
private theorem p15227 : Nat.Prime 15227 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (331, 1)]) (.cons p2 (.cons p23 (.cons p331 .nil))) (by decide +kernel)
private theorem p171303751 : Nat.Prime 171303751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 4), (15227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15227 .nil)))) (by decide +kernel)
private theorem p3768682523 : Nat.Prime 3768682523 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (171303751, 1)]) (.cons p2 (.cons p11 (.cons p171303751 .nil))) (by decide +kernel)
private theorem p7537365047 : Nat.Prime 7537365047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3768682523, 1)]) (.cons p2 (.cons p3768682523 .nil)) (by decide +kernel)
private theorem p21701 : Nat.Prime 21701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p28124497 : Nat.Prime 28124497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (21701, 1)]) (.cons p2 (.cons p3 (.cons p21701 .nil))) (by decide +kernel)
private theorem p7537365197 : Nat.Prime 7537365197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (28124497, 1)]) (.cons p2 (.cons p67 (.cons p28124497 .nil))) (by decide +kernel)
private theorem row21703 : Covered 21703 21704 :=
  one (certified_pair (j:=21703) (d:=75) p7537365047 p7537365197 (by decide +kernel))
private theorem p14827 : Nat.Prime 14827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 .nil)))) (by decide +kernel)
private theorem p593081 : Nat.Prime 593081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (14827, 1)]) (.cons p2 (.cons p5 (.cons p14827 .nil))) (by decide +kernel)
private theorem p7538059511 : Nat.Prime 7538059511 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (41, 1), (593081, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p41 (.cons p593081 .nil))))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p28127089 : Nat.Prime 28127089 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 4), (11, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p7538059853 : Nat.Prime 7538059853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (28127089, 1)]) (.cons p2 (.cons p67 (.cons p28127089 .nil))) (by decide +kernel)
private theorem row21704 : Covered 21704 21705 :=
  one (certified_pair (j:=21704) (d:=171) p7538059511 p7538059853 (by decide +kernel))
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p7538753977 : Nat.Prime 7538753977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (23, 1), (179, 1), (5869, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p179 (.cons p5869 .nil)))))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p2059769 : Nat.Prime 2059769 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (3527, 1)]) (.cons p2 (.cons p73 (.cons p3527 .nil))) (by decide +kernel)
private theorem p251291819 : Nat.Prime 251291819 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (2059769, 1)]) (.cons p2 (.cons p61 (.cons p2059769 .nil))) (by decide +kernel)
private theorem p7538754571 : Nat.Prime 7538754571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (251291819, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251291819 .nil)))) (by decide +kernel)
private theorem row21705 : Covered 21705 21706 :=
  one (certified_pair (j:=21705) (d:=297) p7538753977 p7538754571 (by decide +kernel))
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p88591 : Nat.Prime 88591 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (2953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2953 .nil)))) (by decide +kernel)
private theorem p19135657 : Nat.Prime 19135657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (88591, 1)]) (.cons p2 (.cons p3 (.cons p88591 .nil))) (by decide +kernel)
private theorem p7539448859 : Nat.Prime 7539448859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (197, 1), (19135657, 1)]) (.cons p2 (.cons p197 (.cons p19135657 .nil))) (by decide +kernel)
private theorem p21418889 : Nat.Prime 21418889 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (59, 1), (1973, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p942431117 : Nat.Prime 942431117 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (21418889, 1)]) (.cons p2 (.cons p11 (.cons p21418889 .nil))) (by decide +kernel)
private theorem p7539448937 : Nat.Prime 7539448937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (942431117, 1)]) (.cons p2 (.cons p942431117 .nil)) (by decide +kernel)
private theorem row21706 : Covered 21706 21707 :=
  one (certified_pair (j:=21706) (d:=39) p7539448859 p7539448937 (by decide +kernel))
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 :=
  certified_prime (a:=11) (f:=[(2, 1), (3359, 1)]) (.cons p2 (.cons p3359 .nil)) (by decide +kernel)
private theorem p7540142429 : Nat.Prime 7540142429 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (3083, 1), (6719, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p3083 (.cons p6719 .nil))))) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p9263077 : Nat.Prime 9263077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (241, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p3203 .nil)))) (by decide +kernel)
private theorem p7540144679 : Nat.Prime 7540144679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (37, 1), (9263077, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p9263077 .nil)))) (by decide +kernel)
private theorem row21707 : Covered 21707 21708 :=
  one (certified_pair (j:=21707) (d:=1125) p7540142429 p7540144679 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p27929029 : Nat.Prime 27929029 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (17, 1), (79, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 (.cons p1733 .nil))))) (by decide +kernel)
private theorem p7540837831 : Nat.Prime 7540837831 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (27929029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27929029 .nil)))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p3471841 : Nat.Prime 3471841 :=
  certified_prime (a:=37) (f:=[(2, 5), (3, 2), (5, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2411 .nil)))) (by decide +kernel)
private theorem p7540838653 : Nat.Prime 7540838653 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (181, 1), (3471841, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p3471841 .nil)))) (by decide +kernel)
private theorem row21708 : Covered 21708 21709 :=
  one (certified_pair (j:=21708) (d:=411) p7540837831 p7540838653 (by decide +kernel))
private theorem p16477 : Nat.Prime 16477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p1373 .nil))) (by decide +kernel)
private theorem p757943 : Nat.Prime 757943 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (16477, 1)]) (.cons p2 (.cons p23 (.cons p16477 .nil))) (by decide +kernel)
private theorem p7541532851 : Nat.Prime 7541532851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (199, 1), (757943, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p757943 .nil)))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p471345817 : Nat.Prime 471345817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (73, 1), (9277, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 (.cons p9277 .nil))))) (by decide +kernel)
private theorem p7541533073 : Nat.Prime 7541533073 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (471345817, 1)]) (.cons p2 (.cons p471345817 .nil)) (by decide +kernel)
private theorem row21709 : Covered 21709 21710 :=
  one (certified_pair (j:=21709) (d:=111) p7541532851 p7541533073 (by decide +kernel))
private theorem p16047293 : Nat.Prime 16047293 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (97, 1), (701, 1)]) (.cons p2 (.cons p59 (.cons p97 (.cons p701 .nil)))) (by decide +kernel)
private theorem p7542227711 : Nat.Prime 7542227711 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (47, 1), (16047293, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p16047293 .nil)))) (by decide +kernel)
private theorem p7542227717 : Nat.Prime 7542227717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (173, 2), (251, 2)]) (.cons p2 (.cons p173 (.cons p251 .nil))) (by decide +kernel)
private theorem row21710 : Covered 21710 21711 :=
  one (certified_pair (j:=21710) (d:=3) p7542227711 p7542227717 (by decide +kernel))
private theorem p4816681 : Nat.Prime 4816681 :=
  certified_prime (a:=34) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p7542922447 : Nat.Prime 7542922447 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (29, 1), (4816681, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p4816681 .nil)))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1472077 : Nat.Prime 1472077 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (103, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p397 .nil)))) (by decide +kernel)
private theorem p7542922549 : Nat.Prime 7542922549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (61, 1), (1472077, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p1472077 .nil))))) (by decide +kernel)
private theorem row21711 : Covered 21711 21712 :=
  one (certified_pair (j:=21711) (d:=51) p7542922447 p7542922549 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p234989 : Nat.Prime 234989 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (4519, 1)]) (.cons p2 (.cons p13 (.cons p4519 .nil))) (by decide +kernel)
private theorem p7543616879 : Nat.Prime 7543616879 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (2293, 1), (234989, 1)]) (.cons p2 (.cons p7 (.cons p2293 (.cons p234989 .nil)))) (by decide +kernel)
private theorem p15643 : Nat.Prime 15643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p7543617749 : Nat.Prime 7543617749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (3889, 1), (15643, 1)]) (.cons p2 (.cons p31 (.cons p3889 (.cons p15643 .nil)))) (by decide +kernel)
private theorem row21712 : Covered 21712 21713 :=
  one (certified_pair (j:=21712) (d:=435) p7543616879 p7543617749 (by decide +kernel))
private theorem p81031 : Nat.Prime 81031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p73 .nil))))) (by decide +kernel)
private theorem p7130729 : Nat.Prime 7130729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (81031, 1)]) (.cons p2 (.cons p11 (.cons p81031 .nil))) (by decide +kernel)
private theorem p7544311283 : Nat.Prime 7544311283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 2), (7130729, 1)]) (.cons p2 (.cons p23 (.cons p7130729 .nil))) (by decide +kernel)
private theorem p504299 : Nat.Prime 504299 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (23, 1), (577, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p577 .nil)))) (by decide +kernel)
private theorem p7544313041 : Nat.Prime 7544313041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (17, 1), (504299, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p504299 .nil))))) (by decide +kernel)
private theorem row21713 : Covered 21713 21714 :=
  one (certified_pair (j:=21713) (d:=879) p7544311283 p7544313041 (by decide +kernel))
private theorem p68209 : Nat.Prime 68209 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p57159143 : Nat.Prime 57159143 :=
  certified_prime (a:=5) (f:=[(2, 1), (419, 1), (68209, 1)]) (.cons p2 (.cons p419 (.cons p68209 .nil))) (by decide +kernel)
private theorem p7545006877 : Nat.Prime 7545006877 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (57159143, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p57159143 .nil)))) (by decide +kernel)
private theorem p116177 : Nat.Prime 116177 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (137, 1)]) (.cons p2 (.cons p53 (.cons p137 .nil))) (by decide +kernel)
private theorem p929417 : Nat.Prime 929417 :=
  certified_prime (a:=3) (f:=[(2, 3), (116177, 1)]) (.cons p2 (.cons p116177 .nil)) (by decide +kernel)
private theorem p7545007207 : Nat.Prime 7545007207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (41, 1), (929417, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p929417 .nil))))) (by decide +kernel)
private theorem row21714 : Covered 21714 21715 :=
  one (certified_pair (j:=21714) (d:=165) p7545006877 p7545007207 (by decide +kernel))
private theorem p2061667 : Nat.Prime 2061667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (73, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p523 .nil)))) (by decide +kernel)
private theorem p12370003 : Nat.Prime 12370003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2061667, 1)]) (.cons p2 (.cons p3 (.cons p2061667 .nil))) (by decide +kernel)
private theorem p7545701831 : Nat.Prime 7545701831 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (61, 1), (12370003, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p12370003 .nil)))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p26339 : Nat.Prime 26339 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1013, 1)]) (.cons p2 (.cons p13 (.cons p1013 .nil))) (by decide +kernel)
private theorem p7545702077 : Nat.Prime 7545702077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (383, 1), (26339, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p383 (.cons p26339 .nil))))) (by decide +kernel)
private theorem row21715 : Covered 21715 21716 :=
  one (certified_pair (j:=21715) (d:=123) p7545701831 p7545702077 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p943299491 : Nat.Prime 943299491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (479, 1), (4019, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p479 (.cons p4019 .nil))))) (by decide +kernel)
private theorem p7546395929 : Nat.Prime 7546395929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (943299491, 1)]) (.cons p2 (.cons p943299491 .nil)) (by decide +kernel)
private theorem p4770163 : Nat.Prime 4770163 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (43, 1), (6163, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p6163 .nil)))) (by decide +kernel)
private theorem p7546397867 : Nat.Prime 7546397867 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (113, 1), (4770163, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p4770163 .nil)))) (by decide +kernel)
private theorem row21716 : Covered 21716 21717 :=
  one (certified_pair (j:=21716) (d:=969) p7546395929 p7546397867 (by decide +kernel))
private theorem p122693 : Nat.Prime 122693 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (829, 1)]) (.cons p2 (.cons p37 (.cons p829 .nil))) (by decide +kernel)
private theorem p7547091817 : Nat.Prime 7547091817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (233, 1), (122693, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p233 (.cons p122693 .nil))))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p11979511 : Nat.Prime 11979511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (193, 1), (2069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p2069 .nil))))) (by decide +kernel)
private theorem p7547091931 : Nat.Prime 7547091931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11979511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11979511 .nil))))) (by decide +kernel)
private theorem row21717 : Covered 21717 21718 :=
  one (certified_pair (j:=21717) (d:=57) p7547091817 p7547091931 (by decide +kernel))
private theorem p1995713 : Nat.Prime 1995713 :=
  certified_prime (a:=3) (f:=[(2, 6), (31183, 1)]) (.cons p2 (.cons p31183 .nil)) (by decide +kernel)
private theorem p7547786567 : Nat.Prime 7547786567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (61, 1), (1995713, 1)]) (.cons p2 (.cons p31 (.cons p61 (.cons p1995713 .nil)))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p30391 : Nat.Prime 30391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p7547787197 : Nat.Prime 7547787197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (2141, 1), (30391, 1)]) (.cons p2 (.cons p29 (.cons p2141 (.cons p30391 .nil)))) (by decide +kernel)
private theorem row21718 : Covered 21718 21719 :=
  one (certified_pair (j:=21718) (d:=315) p7547786567 p7547787197 (by decide +kernel))
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p11369 : Nat.Prime 11369 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p773093 : Nat.Prime 773093 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (11369, 1)]) (.cons p2 (.cons p17 (.cons p11369 .nil))) (by decide +kernel)
private theorem p7548480053 : Nat.Prime 7548480053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (2441, 1), (773093, 1)]) (.cons p2 (.cons p2441 (.cons p773093 .nil))) (by decide +kernel)
private theorem p14489 : Nat.Prime 14489 :=
  certified_prime (a:=3) (f:=[(2, 3), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p1651747 : Nat.Prime 1651747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (14489, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p14489 .nil)))) (by decide +kernel)
private theorem p7548483791 : Nat.Prime 7548483791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (457, 1), (1651747, 1)]) (.cons p2 (.cons p5 (.cons p457 (.cons p1651747 .nil)))) (by decide +kernel)
private theorem row21719 : Covered 21719 21720 :=
  one (certified_pair (j:=21719) (d:=1869) p7548480053 p7548483791 (by decide +kernel))
private theorem p3106657 : Nat.Prime 3106657 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p67 .nil))))) (by decide +kernel)
private theorem p7549176511 : Nat.Prime 7549176511 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 5), (5, 1), (3106657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3106657 .nil)))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p1249 .nil))) (by decide +kernel)
private theorem p449677 : Nat.Prime 449677 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (12491, 1)]) (.cons p2 (.cons p3 (.cons p12491 .nil))) (by decide +kernel)
private theorem p7549177477 : Nat.Prime 7549177477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1399, 1), (449677, 1)]) (.cons p2 (.cons p3 (.cons p1399 (.cons p449677 .nil)))) (by decide +kernel)
private theorem row21720 : Covered 21720 21721 :=
  one (certified_pair (j:=21720) (d:=483) p7549176511 p7549177477 (by decide +kernel))
private theorem p10093411 : Nat.Prime 10093411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (17, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p733 .nil))))) (by decide +kernel)
private theorem p7549871429 : Nat.Prime 7549871429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (10093411, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p10093411 .nil)))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p49547 : Nat.Prime 49547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3539, 1)]) (.cons p2 (.cons p7 (.cons p3539 .nil))) (by decide +kernel)
private theorem p7549872767 : Nat.Prime 7549872767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (1249, 1), (49547, 1)]) (.cons p2 (.cons p61 (.cons p1249 (.cons p49547 .nil)))) (by decide +kernel)
private theorem row21721 : Covered 21721 21722 :=
  one (certified_pair (j:=21721) (d:=669) p7549871429 p7549872767 (by decide +kernel))
private theorem p7550566889 : Nat.Prime 7550566889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (41, 1), (101, 1), (113, 1), (2017, 1)]) (.cons p2 (.cons p41 (.cons p101 (.cons p113 (.cons p2017 .nil))))) (by decide +kernel)
private theorem p127703 : Nat.Prime 127703 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (953, 1)]) (.cons p2 (.cons p67 (.cons p953 .nil))) (by decide +kernel)
private theorem p7550567579 : Nat.Prime 7550567579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (47, 1), (127703, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p47 (.cons p127703 .nil))))) (by decide +kernel)
private theorem row21722 : Covered 21722 21723 :=
  one (certified_pair (j:=21722) (d:=345) p7550566889 p7550567579 (by decide +kernel))
private theorem p444401 : Nat.Prime 444401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (11, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p101 .nil)))) (by decide +kernel)
private theorem p7551261793 : Nat.Prime 7551261793 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (59, 1), (444401, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p444401 .nil)))) (by decide +kernel)
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p48677 : Nat.Prime 48677 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (283, 1)]) (.cons p2 (.cons p43 (.cons p283 .nil))) (by decide +kernel)
private theorem p7551263011 : Nat.Prime 7551263011 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (5171, 1), (48677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5171 (.cons p48677 .nil))))) (by decide +kernel)
private theorem row21723 : Covered 21723 21724 :=
  one (certified_pair (j:=21723) (d:=609) p7551261793 p7551263011 (by decide +kernel))
private theorem p32411 : Nat.Prime 32411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p7551957467 : Nat.Prime 7551957467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (113, 1), (1031, 1), (32411, 1)]) (.cons p2 (.cons p113 (.cons p1031 (.cons p32411 .nil)))) (by decide +kernel)
private theorem p55529101 : Nat.Prime 55529101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1), (71, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p7551957737 : Nat.Prime 7551957737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (55529101, 1)]) (.cons p2 (.cons p17 (.cons p55529101 .nil))) (by decide +kernel)
private theorem row21724 : Covered 21724 21725 :=
  one (certified_pair (j:=21724) (d:=135) p7551957467 p7551957737 (by decide +kernel))
private theorem p16901 : Nat.Prime 16901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p7552651277 : Nat.Prime 7552651277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (2377, 1), (16901, 1)]) (.cons p2 (.cons p47 (.cons p2377 (.cons p16901 .nil)))) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p322901 : Nat.Prime 322901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (3229, 1)]) (.cons p2 (.cons p5 (.cons p3229 .nil))) (by decide +kernel)
private theorem p7552654391 : Nat.Prime 7552654391 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (2339, 1), (322901, 1)]) (.cons p2 (.cons p5 (.cons p2339 (.cons p322901 .nil)))) (by decide +kernel)
private theorem row21725 : Covered 21725 21726 :=
  one (certified_pair (j:=21725) (d:=1557) p7552651277 p7552654391 (by decide +kernel))
private theorem p72701 : Nat.Prime 72701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (727, 1)]) (.cons p2 (.cons p5 (.cons p727 .nil))) (by decide +kernel)
private theorem p1890227 : Nat.Prime 1890227 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (72701, 1)]) (.cons p2 (.cons p13 (.cons p72701 .nil))) (by decide +kernel)
private theorem p7553347093 : Nat.Prime 7553347093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (37, 1), (1890227, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1890227 .nil)))) (by decide +kernel)
private theorem p96837809 : Nat.Prime 96837809 :=
  certified_prime (a:=3) (f:=[(2, 4), (251, 1), (24113, 1)]) (.cons p2 (.cons p251 (.cons p24113 .nil))) (by decide +kernel)
private theorem p7553349103 : Nat.Prime 7553349103 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (96837809, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p96837809 .nil)))) (by decide +kernel)
private theorem row21726 : Covered 21726 21727 :=
  one (certified_pair (j:=21726) (d:=1005) p7553347093 p7553349103 (by decide +kernel))
private theorem p57559 : Nat.Prime 57559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (53, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p181 .nil)))) (by decide +kernel)
private theorem p44435549 : Nat.Prime 44435549 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1), (57559, 1)]) (.cons p2 (.cons p193 (.cons p57559 .nil))) (by decide +kernel)
private theorem p7554043331 : Nat.Prime 7554043331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (44435549, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p44435549 .nil)))) (by decide +kernel)
private theorem p5131823 : Nat.Prime 5131823 :=
  certified_prime (a:=5) (f:=[(2, 1), (593, 1), (4327, 1)]) (.cons p2 (.cons p593 (.cons p4327 .nil))) (by decide +kernel)
private theorem p7554043457 : Nat.Prime 7554043457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (23, 1), (5131823, 1)]) (.cons p2 (.cons p23 (.cons p5131823 .nil))) (by decide +kernel)
private theorem row21727 : Covered 21727 21728 :=
  one (certified_pair (j:=21727) (d:=63) p7554043331 p7554043457 (by decide +kernel))
private theorem p82837 : Nat.Prime 82837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1988089 : Nat.Prime 1988089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (82837, 1)]) (.cons p2 (.cons p3 (.cons p82837 .nil))) (by decide +kernel)
private theorem p377736911 : Nat.Prime 377736911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (1988089, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1988089 .nil)))) (by decide +kernel)
private theorem p7554738221 : Nat.Prime 7554738221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (377736911, 1)]) (.cons p2 (.cons p5 (.cons p377736911 .nil))) (by decide +kernel)
private theorem p40897 : Nat.Prime 40897 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p46181 : Nat.Prime 46181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2309, 1)]) (.cons p2 (.cons p5 (.cons p2309 .nil))) (by decide +kernel)
private theorem p92363 : Nat.Prime 92363 :=
  certified_prime (a:=2) (f:=[(2, 1), (46181, 1)]) (.cons p2 (.cons p46181 .nil)) (by decide +kernel)
private theorem p7554739223 : Nat.Prime 7554739223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (40897, 1), (92363, 1)]) (.cons p2 (.cons p40897 (.cons p92363 .nil))) (by decide +kernel)
private theorem row21728 : Covered 21728 21729 :=
  one (certified_pair (j:=21728) (d:=501) p7554738221 p7554739223 (by decide +kernel))
private theorem p191461 : Nat.Prime 191461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (3191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3191 .nil)))) (by decide +kernel)
private theorem p7555433983 : Nat.Prime 7555433983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (6577, 1), (191461, 1)]) (.cons p2 (.cons p3 (.cons p6577 (.cons p191461 .nil)))) (by decide +kernel)
private theorem p31177 : Nat.Prime 31177 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p7555434181 : Nat.Prime 7555434181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (577, 1), (31177, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p577 (.cons p31177 .nil)))))) (by decide +kernel)
private theorem row21729 : Covered 21729 21730 :=
  one (certified_pair (j:=21729) (d:=99) p7555433983 p7555434181 (by decide +kernel))
private theorem p7556129201 : Nat.Prime 7556129201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (113, 1), (349, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p349 (.cons p479 .nil))))) (by decide +kernel)
private theorem p1826917 : Nat.Prime 1826917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (13, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p239 .nil))))) (by decide +kernel)
private theorem p7307669 : Nat.Prime 7307669 :=
  certified_prime (a:=2) (f:=[(2, 2), (1826917, 1)]) (.cons p2 (.cons p1826917 .nil)) (by decide +kernel)
private theorem p7556129747 : Nat.Prime 7556129747 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (47, 1), (7307669, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p7307669 .nil)))) (by decide +kernel)
private theorem row21730 : Covered 21730 21731 :=
  one (certified_pair (j:=21730) (d:=273) p7556129201 p7556129747 (by decide +kernel))
private theorem p101603 : Nat.Prime 101603 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1373, 1)]) (.cons p2 (.cons p37 (.cons p1373 .nil))) (by decide +kernel)
private theorem p1889206183 : Nat.Prime 1889206183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1033, 1), (101603, 1)]) (.cons p2 (.cons p3 (.cons p1033 (.cons p101603 .nil)))) (by decide +kernel)
private theorem p7556824733 : Nat.Prime 7556824733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1889206183, 1)]) (.cons p2 (.cons p1889206183 .nil)) (by decide +kernel)
private theorem p39233 : Nat.Prime 39233 :=
  certified_prime (a:=3) (f:=[(2, 6), (613, 1)]) (.cons p2 (.cons p613 .nil)) (by decide +kernel)
private theorem p7556825063 : Nat.Prime 7556825063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (193, 1), (499, 1), (39233, 1)]) (.cons p2 (.cons p193 (.cons p499 (.cons p39233 .nil)))) (by decide +kernel)
private theorem row21731 : Covered 21731 21732 :=
  one (certified_pair (j:=21731) (d:=165) p7556824733 p7556825063 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7557520291 : Nat.Prime 7557520291 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1), (853, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 (.cons p853 (.cons p1051 .nil)))))) (by decide +kernel)
private theorem p78724171 : Nat.Prime 78724171 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (23, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p1811 .nil)))))) (by decide +kernel)
private theorem p7557520417 : Nat.Prime 7557520417 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (78724171, 1)]) (.cons p2 (.cons p3 (.cons p78724171 .nil))) (by decide +kernel)
private theorem row21732 : Covered 21732 21733 :=
  one (certified_pair (j:=21732) (d:=63) p7557520291 p7557520417 (by decide +kernel))
private theorem p7213 : Nat.Prime 7213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p8727731 : Nat.Prime 8727731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (7213, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7213 .nil)))) (by decide +kernel)
private theorem p7558215047 : Nat.Prime 7558215047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (433, 1), (8727731, 1)]) (.cons p2 (.cons p433 (.cons p8727731 .nil))) (by decide +kernel)
private theorem p1019177 : Nat.Prime 1019177 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (29, 1), (191, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p191 .nil)))) (by decide +kernel)
private theorem p1889554159 : Nat.Prime 1889554159 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (103, 1), (1019177, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1019177 .nil)))) (by decide +kernel)
private theorem p7558216637 : Nat.Prime 7558216637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1889554159, 1)]) (.cons p2 (.cons p1889554159 .nil)) (by decide +kernel)
private theorem row21733 : Covered 21733 21734 :=
  one (certified_pair (j:=21733) (d:=795) p7558215047 p7558216637 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p7558909763 : Nat.Prime 7558909763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (149, 1), (4271, 1), (5939, 1)]) (.cons p2 (.cons p149 (.cons p4271 (.cons p5939 .nil)))) (by decide +kernel)
private theorem p23957 : Nat.Prime 23957 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (113, 1)]) (.cons p2 (.cons p53 (.cons p113 .nil))) (by decide +kernel)
private theorem p23621603 : Nat.Prime 23621603 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (23957, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p23957 .nil)))) (by decide +kernel)
private theorem p7558912961 : Nat.Prime 7558912961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (23621603, 1)]) (.cons p2 (.cons p5 (.cons p23621603 .nil))) (by decide +kernel)
private theorem row21734 : Covered 21734 21735 :=
  one (certified_pair (j:=21734) (d:=1599) p7558909763 p7558912961 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p18859 : Nat.Prime 18859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p449 .nil)))) (by decide +kernel)
private theorem p528053 : Nat.Prime 528053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (18859, 1)]) (.cons p2 (.cons p7 (.cons p18859 .nil))) (by decide +kernel)
private theorem p7559606749 : Nat.Prime 7559606749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1193, 1), (528053, 1)]) (.cons p2 (.cons p3 (.cons p1193 (.cons p528053 .nil)))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p99971 : Nat.Prime 99971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p769 .nil)))) (by decide +kernel)
private theorem p7559607079 : Nat.Prime 7559607079 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (4201, 1), (99971, 1)]) (.cons p2 (.cons p3 (.cons p4201 (.cons p99971 .nil)))) (by decide +kernel)
private theorem row21735 : Covered 21735 21736 :=
  one (certified_pair (j:=21735) (d:=165) p7559606749 p7559607079 (by decide +kernel))
private theorem p1788151 : Nat.Prime 1788151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p7560302429 : Nat.Prime 7560302429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (151, 1), (1788151, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p1788151 .nil)))) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p21487 : Nat.Prime 21487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3581, 1)]) (.cons p2 (.cons p3 (.cons p3581 .nil))) (by decide +kernel)
private theorem p128923 : Nat.Prime 128923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (21487, 1)]) (.cons p2 (.cons p3 (.cons p21487 .nil))) (by decide +kernel)
private theorem p7560302567 : Nat.Prime 7560302567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (109, 1), (269, 1), (128923, 1)]) (.cons p2 (.cons p109 (.cons p269 (.cons p128923 .nil)))) (by decide +kernel)
private theorem row21736 : Covered 21736 21737 :=
  one (certified_pair (j:=21736) (d:=69) p7560302429 p7560302567 (by decide +kernel))
private theorem p22079 : Nat.Prime 22079 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p7560997709 : Nat.Prime 7560997709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (181, 1), (22079, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p181 (.cons p22079 .nil))))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p7560998519 : Nat.Prime 7560998519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (23, 1), (31, 1), (41, 1), (79, 1), (1637, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p41 (.cons p79 (.cons p1637 .nil)))))) (by decide +kernel)
private theorem row21737 : Covered 21737 21738 :=
  one (certified_pair (j:=21737) (d:=405) p7560997709 p7560998519 (by decide +kernel))
private theorem p3796031 : Nat.Prime 3796031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (61, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p127 .nil))))) (by decide +kernel)
private theorem p7561693753 : Nat.Prime 7561693753 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (83, 1), (3796031, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p3796031 .nil)))) (by decide +kernel)
private theorem p20921 : Nat.Prime 20921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p1004209 : Nat.Prime 1004209 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (20921, 1)]) (.cons p2 (.cons p3 (.cons p20921 .nil))) (by decide +kernel)
private theorem p7561693771 : Nat.Prime 7561693771 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (251, 1), (1004209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 (.cons p1004209 .nil))))) (by decide +kernel)
private theorem row21738 : Covered 21738 21739 :=
  one (certified_pair (j:=21738) (d:=9) p7561693753 p7561693771 (by decide +kernel))
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p7562389193 : Nat.Prime 7562389193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (59, 1), (3191, 1), (5021, 1)]) (.cons p2 (.cons p59 (.cons p3191 (.cons p5021 .nil)))) (by decide +kernel)
private theorem p5861 : Nat.Prime 5861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p6791 : Nat.Prime 6791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p7562389691 : Nat.Prime 7562389691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (5861, 1), (6791, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p5861 (.cons p6791 .nil))))) (by decide +kernel)
private theorem row21739 : Covered 21739 21740 :=
  one (certified_pair (j:=21739) (d:=249) p7562389193 p7562389691 (by decide +kernel))
private theorem p48731 : Nat.Prime 48731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p443 .nil)))) (by decide +kernel)
private theorem p389849 : Nat.Prime 389849 :=
  certified_prime (a:=3) (f:=[(2, 3), (48731, 1)]) (.cons p2 (.cons p48731 .nil)) (by decide +kernel)
private theorem p779699 : Nat.Prime 779699 :=
  certified_prime (a:=2) (f:=[(2, 1), (389849, 1)]) (.cons p2 (.cons p389849 .nil)) (by decide +kernel)
private theorem p1559399 : Nat.Prime 1559399 :=
  certified_prime (a:=7) (f:=[(2, 1), (779699, 1)]) (.cons p2 (.cons p779699 .nil)) (by decide +kernel)
private theorem p7563085151 : Nat.Prime 7563085151 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (97, 1), (1559399, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p1559399 .nil)))) (by decide +kernel)
private theorem p7563085157 : Nat.Prime 7563085157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (59, 2), (67, 2)]) (.cons p2 (.cons p11 (.cons p59 (.cons p67 .nil)))) (by decide +kernel)
private theorem row21740 : Covered 21740 21741 :=
  one (certified_pair (j:=21740) (d:=3) p7563085151 p7563085157 (by decide +kernel))
private theorem p25621 : Nat.Prime 25621 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 .nil))))) (by decide +kernel)
private theorem p7563780379 : Nat.Prime 7563780379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (71, 1), (25621, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p71 (.cons p25621 .nil)))))) (by decide +kernel)
private theorem p5479 : Nat.Prime 5479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p7563781417 : Nat.Prime 7563781417 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (97, 1), (593, 1), (5479, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p593 (.cons p5479 .nil))))) (by decide +kernel)
private theorem row21741 : Covered 21741 21742 :=
  one (certified_pair (j:=21741) (d:=519) p7563780379 p7563781417 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p3782237813 : Nat.Prime 3782237813 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (79, 1), (491, 1), (1283, 1)]) (.cons p2 (.cons p19 (.cons p79 (.cons p491 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p7564475627 : Nat.Prime 7564475627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3782237813, 1)]) (.cons p2 (.cons p3782237813 .nil)) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p3502073 : Nat.Prime 3502073 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (2719, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p2719 .nil)))) (by decide +kernel)
private theorem p189111943 : Nat.Prime 189111943 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (3502073, 1)]) (.cons p2 (.cons p3 (.cons p3502073 .nil))) (by decide +kernel)
private theorem p7564477721 : Nat.Prime 7564477721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (189111943, 1)]) (.cons p2 (.cons p5 (.cons p189111943 .nil))) (by decide +kernel)
private theorem row21742 : Covered 21742 21743 :=
  one (certified_pair (j:=21742) (d:=1047) p7564475627 p7564477721 (by decide +kernel))
private theorem p529033 : Nat.Prime 529033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p67 .nil))))) (by decide +kernel)
private theorem p3782585951 : Nat.Prime 3782585951 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 2), (11, 1), (13, 1), (529033, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p529033 .nil))))) (by decide +kernel)
private theorem p7565171903 : Nat.Prime 7565171903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3782585951, 1)]) (.cons p2 (.cons p3782585951 .nil)) (by decide +kernel)
private theorem p22250509 : Nat.Prime 22250509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (79, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p479 .nil))))) (by decide +kernel)
private theorem p7565173061 : Nat.Prime 7565173061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (22250509, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p22250509 .nil)))) (by decide +kernel)
private theorem row21743 : Covered 21743 21744 :=
  one (certified_pair (j:=21743) (d:=579) p7565171903 p7565173061 (by decide +kernel))
private theorem p41999 : Nat.Prime 41999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p83 .nil)))) (by decide +kernel)
private theorem p7565867857 : Nat.Prime 7565867857 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 4), (139, 1), (41999, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p41999 .nil)))) (by decide +kernel)
private theorem p180139733 : Nat.Prime 180139733 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (563, 1), (1951, 1)]) (.cons p2 (.cons p41 (.cons p563 (.cons p1951 .nil)))) (by decide +kernel)
private theorem p7565868787 : Nat.Prime 7565868787 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (180139733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p180139733 .nil)))) (by decide +kernel)
private theorem row21744 : Covered 21744 21745 :=
  one (certified_pair (j:=21744) (d:=465) p7565867857 p7565868787 (by decide +kernel))
private theorem p337793 : Nat.Prime 337793 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p47291021 : Nat.Prime 47291021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (337793, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p337793 .nil)))) (by decide +kernel)
private theorem p94582043 : Nat.Prime 94582043 :=
  certified_prime (a:=2) (f:=[(2, 1), (47291021, 1)]) (.cons p2 (.cons p47291021 .nil)) (by decide +kernel)
private theorem p7566563441 : Nat.Prime 7566563441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (94582043, 1)]) (.cons p2 (.cons p5 (.cons p94582043 .nil))) (by decide +kernel)
private theorem p6637 : Nat.Prime 6637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p570029 : Nat.Prime 570029 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (4597, 1)]) (.cons p2 (.cons p31 (.cons p4597 .nil))) (by decide +kernel)
private theorem p7566564947 : Nat.Prime 7566564947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (6637, 1), (570029, 1)]) (.cons p2 (.cons p6637 (.cons p570029 .nil))) (by decide +kernel)
private theorem row21745 : Covered 21745 21746 :=
  one (certified_pair (j:=21745) (d:=753) p7566563441 p7566564947 (by decide +kernel))
private theorem p17207 : Nat.Prime 17207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1229, 1)]) (.cons p2 (.cons p7 (.cons p1229 .nil))) (by decide +kernel)
private theorem p219889 : Nat.Prime 219889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (509, 1)]) (.cons p2 (.cons p3 (.cons p509 .nil))) (by decide +kernel)
private theorem p7567260047 : Nat.Prime 7567260047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17207, 1), (219889, 1)]) (.cons p2 (.cons p17207 (.cons p219889 .nil))) (by decide +kernel)
private theorem p10463 : Nat.Prime 10463 :=
  certified_prime (a:=5) (f:=[(2, 1), (5231, 1)]) (.cons p2 (.cons p5231 .nil)) (by decide +kernel)
private theorem p270259291 : Nat.Prime 270259291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (41, 1), (10463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p10463 .nil)))))) (by decide +kernel)
private theorem p7567260149 : Nat.Prime 7567260149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (270259291, 1)]) (.cons p2 (.cons p7 (.cons p270259291 .nil))) (by decide +kernel)
private theorem row21746 : Covered 21746 21747 :=
  one (certified_pair (j:=21746) (d:=51) p7567260047 p7567260149 (by decide +kernel))
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p7567956031 : Nat.Prime 7567956031 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (71, 1), (1301, 1), (2731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p1301 (.cons p2731 .nil)))))) (by decide +kernel)
private theorem p7567956037 : Nat.Prime 7567956037 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 10), (179, 2)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem row21747 : Covered 21747 21748 :=
  one (certified_pair (j:=21747) (d:=3) p7567956031 p7567956037 (by decide +kernel))
private theorem p48871 : Nat.Prime 48871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p7568651771 : Nat.Prime 7568651771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (911, 1), (48871, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p911 (.cons p48871 .nil))))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p6703 : Nat.Prime 6703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p7568652233 : Nat.Prime 7568652233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (31, 1), (157, 1), (6703, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p157 (.cons p6703 .nil))))) (by decide +kernel)
private theorem row21748 : Covered 21748 21749 :=
  one (certified_pair (j:=21748) (d:=231) p7568651771 p7568652233 (by decide +kernel))
private theorem p941461 : Nat.Prime 941461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p5648767 : Nat.Prime 5648767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941461, 1)]) (.cons p2 (.cons p3 (.cons p941461 .nil))) (by decide +kernel)
private theorem p3784673891 : Nat.Prime 3784673891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (5648767, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p5648767 .nil)))) (by decide +kernel)
private theorem p7569347783 : Nat.Prime 7569347783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3784673891, 1)]) (.cons p2 (.cons p3784673891 .nil)) (by decide +kernel)
private theorem p54066773 : Nat.Prime 54066773 :=
  certified_prime (a:=2) (f:=[(2, 2), (2467, 1), (5479, 1)]) (.cons p2 (.cons p2467 (.cons p5479 .nil))) (by decide +kernel)
private theorem p7569348221 : Nat.Prime 7569348221 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (54066773, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p54066773 .nil)))) (by decide +kernel)
private theorem row21749 : Covered 21749 21750 :=
  one (certified_pair (j:=21749) (d:=219) p7569347783 p7569348221 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p46831 : Nat.Prime 46831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p223 .nil))))) (by decide +kernel)
private theorem p7570043827 : Nat.Prime 7570043827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (929, 1), (46831, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p929 (.cons p46831 .nil))))) (by decide +kernel)
private theorem p168673 : Nat.Prime 168673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 .nil)))) (by decide +kernel)
private theorem p7570044241 : Nat.Prime 7570044241 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (17, 1), (168673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p168673 .nil)))))) (by decide +kernel)
private theorem row21750 : Covered 21750 21751 :=
  one (certified_pair (j:=21750) (d:=207) p7570043827 p7570044241 (by decide +kernel))
private theorem p7570739807 : Nat.Prime 7570739807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (139, 1), (647, 1), (859, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p647 (.cons p859 .nil))))) (by decide +kernel)
private theorem p18803 : Nat.Prime 18803 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p37607 : Nat.Prime 37607 :=
  certified_prime (a:=5) (f:=[(2, 1), (18803, 1)]) (.cons p2 (.cons p18803 .nil)) (by decide +kernel)
private theorem p1892685097 : Nat.Prime 1892685097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (233, 1), (37607, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p37607 .nil)))) (by decide +kernel)
private theorem p7570740389 : Nat.Prime 7570740389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1892685097, 1)]) (.cons p2 (.cons p1892685097 .nil)) (by decide +kernel)
private theorem row21751 : Covered 21751 21752 :=
  one (certified_pair (j:=21751) (d:=291) p7570739807 p7570740389 (by decide +kernel))
private theorem p28711 : Nat.Prime 28711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p11541823 : Nat.Prime 11541823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (28711, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p28711 .nil)))) (by decide +kernel)
private theorem p946429487 : Nat.Prime 946429487 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (11541823, 1)]) (.cons p2 (.cons p41 (.cons p11541823 .nil))) (by decide +kernel)
private theorem p7571435897 : Nat.Prime 7571435897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (946429487, 1)]) (.cons p2 (.cons p946429487 .nil)) (by decide +kernel)
private theorem p11393 : Nat.Prime 11393 :=
  certified_prime (a:=3) (f:=[(2, 7), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p22787 : Nat.Prime 22787 :=
  certified_prime (a:=2) (f:=[(2, 1), (11393, 1)]) (.cons p2 (.cons p11393 .nil)) (by decide +kernel)
private theorem p7571436491 : Nat.Prime 7571436491 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (149, 1), (223, 1), (22787, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p223 (.cons p22787 .nil))))) (by decide +kernel)
private theorem row21752 : Covered 21752 21753 :=
  one (certified_pair (j:=21752) (d:=297) p7571435897 p7571436491 (by decide +kernel))
private theorem p1815859 : Nat.Prime 1815859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p7572132031 : Nat.Prime 7572132031 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (139, 1), (1815859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p1815859 .nil))))) (by decide +kernel)
private theorem p87313 : Nat.Prime 87313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p107 .nil)))) (by decide +kernel)
private theorem p7572132613 : Nat.Prime 7572132613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (73, 1), (87313, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p87313 .nil))))) (by decide +kernel)
private theorem row21753 : Covered 21753 21754 :=
  one (certified_pair (j:=21753) (d:=291) p7572132031 p7572132613 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p26891 : Nat.Prime 26891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (2689, 1)]) (.cons p2 (.cons p5 (.cons p2689 .nil))) (by decide +kernel)
private theorem p7572828293 : Nat.Prime 7572828293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (3061, 1), (26891, 1)]) (.cons p2 (.cons p23 (.cons p3061 (.cons p26891 .nil)))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p213139 : Nat.Prime 213139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (3947, 1)]) (.cons p2 (.cons p3 (.cons p3947 .nil))) (by decide +kernel)
private theorem p7572828671 : Nat.Prime 7572828671 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (19, 1), (213139, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p19 (.cons p213139 .nil)))))) (by decide +kernel)
private theorem row21754 : Covered 21754 21755 :=
  one (certified_pair (j:=21754) (d:=189) p7572828293 p7572828671 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p10631 : Nat.Prime 10631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p1063 .nil))) (by decide +kernel)
private theorem p7573524401 : Nat.Prime 7573524401 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 2), (13, 1), (137, 1), (10631, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p137 (.cons p10631 .nil))))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p291289421 : Nat.Prime 291289421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (109, 1), (3259, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p109 (.cons p3259 .nil))))) (by decide +kernel)
private theorem p7573524947 : Nat.Prime 7573524947 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (291289421, 1)]) (.cons p2 (.cons p13 (.cons p291289421 .nil))) (by decide +kernel)
private theorem row21755 : Covered 21755 21756 :=
  one (certified_pair (j:=21755) (d:=273) p7573524401 p7573524947 (by decide +kernel))
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p210394997 : Nat.Prime 210394997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (977, 1), (7691, 1)]) (.cons p2 (.cons p7 (.cons p977 (.cons p7691 .nil)))) (by decide +kernel)
private theorem p7574219893 : Nat.Prime 7574219893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (210394997, 1)]) (.cons p2 (.cons p3 (.cons p210394997 .nil))) (by decide +kernel)
private theorem p5110811 : Nat.Prime 5110811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (19, 1), (37, 1), (727, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p37 (.cons p727 .nil))))) (by decide +kernel)
private theorem p7574221903 : Nat.Prime 7574221903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (5110811, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p5110811 .nil))))) (by decide +kernel)
private theorem row21756 : Covered 21756 21757 :=
  one (certified_pair (j:=21756) (d:=1005) p7574219893 p7574221903 (by decide +kernel))
private theorem p32573 : Nat.Prime 32573 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (479, 1)]) (.cons p2 (.cons p17 (.cons p479 .nil))) (by decide +kernel)
private theorem p3787458149 : Nat.Prime 3787458149 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (709, 1), (32573, 1)]) (.cons p2 (.cons p41 (.cons p709 (.cons p32573 .nil)))) (by decide +kernel)
private theorem p7574916299 : Nat.Prime 7574916299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3787458149, 1)]) (.cons p2 (.cons p3787458149 .nil)) (by decide +kernel)
private theorem p432161 : Nat.Prime 432161 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p73 .nil)))) (by decide +kernel)
private theorem p7574918009 : Nat.Prime 7574918009 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (7, 1), (313, 1), (432161, 1)]) (.cons p2 (.cons p7 (.cons p313 (.cons p432161 .nil)))) (by decide +kernel)
private theorem row21757 : Covered 21757 21758 :=
  one (certified_pair (j:=21757) (d:=855) p7574916299 p7574918009 (by decide +kernel))
private theorem p4012507 : Nat.Prime 4012507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41, 1), (5437, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p5437 .nil)))) (by decide +kernel)
private theorem p7575613217 : Nat.Prime 7575613217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (59, 1), (4012507, 1)]) (.cons p2 (.cons p59 (.cons p4012507 .nil))) (by decide +kernel)
private theorem p44647 : Nat.Prime 44647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p7575613667 : Nat.Prime 7575613667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (1973, 1), (44647, 1)]) (.cons p2 (.cons p43 (.cons p1973 (.cons p44647 .nil)))) (by decide +kernel)
private theorem row21758 : Covered 21758 21759 :=
  one (certified_pair (j:=21758) (d:=225) p7575613217 p7575613667 (by decide +kernel))
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p7576309723 : Nat.Prime 7576309723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (2897, 1), (10631, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2897 (.cons p10631 .nil))))) (by decide +kernel)
private theorem p69001 : Nat.Prime 69001 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7576309801 : Nat.Prime 7576309801 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (61, 1), (69001, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p69001 .nil))))) (by decide +kernel)
private theorem row21759 : Covered 21759 21760 :=
  one (certified_pair (j:=21759) (d:=39) p7576309723 p7576309801 (by decide +kernel))
private theorem p15199 : Nat.Prime 15199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 .nil)))) (by decide +kernel)
private theorem p7577005481 : Nat.Prime 7577005481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 2), (103, 1), (15199, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103 (.cons p15199 .nil))))) (by decide +kernel)
private theorem p12142639 : Nat.Prime 12142639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (31, 1), (47, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 (.cons p463 .nil))))) (by decide +kernel)
private theorem p947125843 : Nat.Prime 947125843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (12142639, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p12142639 .nil)))) (by decide +kernel)
private theorem p3788503373 : Nat.Prime 3788503373 :=
  certified_prime (a:=2) (f:=[(2, 2), (947125843, 1)]) (.cons p2 (.cons p947125843 .nil)) (by decide +kernel)
private theorem p7577006747 : Nat.Prime 7577006747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3788503373, 1)]) (.cons p2 (.cons p3788503373 .nil)) (by decide +kernel)
private theorem row21760 : Covered 21760 21761 :=
  one (certified_pair (j:=21760) (d:=633) p7577005481 p7577006747 (by decide +kernel))
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p3788851229 : Nat.Prime 3788851229 :=
  certified_prime (a:=2) (f:=[(2, 2), (313, 1), (743, 1), (4073, 1)]) (.cons p2 (.cons p313 (.cons p743 (.cons p4073 .nil)))) (by decide +kernel)
private theorem p7577702459 : Nat.Prime 7577702459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3788851229, 1)]) (.cons p2 (.cons p3788851229 .nil)) (by decide +kernel)
private theorem p21997 : Nat.Prime 21997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p7577702537 : Nat.Prime 7577702537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 2), (149, 1), (21997, 1)]) (.cons p2 (.cons p17 (.cons p149 (.cons p21997 .nil)))) (by decide +kernel)
private theorem row21761 : Covered 21761 21762 :=
  one (certified_pair (j:=21761) (d:=39) p7577702459 p7577702537 (by decide +kernel))
private theorem p6029 : Nat.Prime 6029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p84407 : Nat.Prime 84407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (6029, 1)]) (.cons p2 (.cons p7 (.cons p6029 .nil))) (by decide +kernel)
private theorem p7578398089 : Nat.Prime 7578398089 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (29, 1), (43, 1), (84407, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p84407 .nil))))) (by decide +kernel)
private theorem p26041 : Nat.Prime 26041 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p7578399739 : Nat.Prime 7578399739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 2), (41, 1), (26041, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p41 (.cons p26041 .nil)))))) (by decide +kernel)
private theorem row21762 : Covered 21762 21763 :=
  one (certified_pair (j:=21762) (d:=825) p7578398089 p7578399739 (by decide +kernel))
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p934537 : Nat.Prime 934537 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (23, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1693 .nil)))) (by decide +kernel)
private theorem p7579095071 : Nat.Prime 7579095071 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (811, 1), (934537, 1)]) (.cons p2 (.cons p5 (.cons p811 (.cons p934537 .nil)))) (by decide +kernel)
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7579095653 : Nat.Prime 7579095653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (131, 1), (139, 1), (6121, 1)]) (.cons p2 (.cons p17 (.cons p131 (.cons p139 (.cons p6121 .nil))))) (by decide +kernel)
private theorem row21763 : Covered 21763 21764 :=
  one (certified_pair (j:=21763) (d:=291) p7579095071 p7579095653 (by decide +kernel))
private theorem p75041 : Nat.Prime 75041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p150083 : Nat.Prime 150083 :=
  certified_prime (a:=2) (f:=[(2, 1), (75041, 1)]) (.cons p2 (.cons p75041 .nil)) (by decide +kernel)
private theorem p7579791833 : Nat.Prime 7579791833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (59, 1), (107, 1), (150083, 1)]) (.cons p2 (.cons p59 (.cons p107 (.cons p150083 .nil)))) (by decide +kernel)
private theorem p151595837 : Nat.Prime 151595837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (89, 1), (127, 1), (479, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p127 (.cons p479 .nil))))) (by decide +kernel)
private theorem p7579791851 : Nat.Prime 7579791851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (151595837, 1)]) (.cons p2 (.cons p5 (.cons p151595837 .nil))) (by decide +kernel)
private theorem row21764 : Covered 21764 21765 :=
  one (certified_pair (j:=21764) (d:=9) p7579791833 p7579791851 (by decide +kernel))
private theorem p26387 : Nat.Prime 26387 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (167, 1)]) (.cons p2 (.cons p79 (.cons p167 .nil))) (by decide +kernel)
private theorem p369419 : Nat.Prime 369419 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (26387, 1)]) (.cons p2 (.cons p7 (.cons p26387 .nil))) (by decide +kernel)
private theorem p738839 : Nat.Prime 738839 :=
  certified_prime (a:=19) (f:=[(2, 1), (369419, 1)]) (.cons p2 (.cons p369419 .nil)) (by decide +kernel)
private theorem p252682939 : Nat.Prime 252682939 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (19, 1), (738839, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p738839 .nil)))) (by decide +kernel)
private theorem p7580488171 : Nat.Prime 7580488171 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (252682939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p252682939 .nil)))) (by decide +kernel)
private theorem p228383 : Nat.Prime 228383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (1483, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1483 .nil)))) (by decide +kernel)
private theorem p7580488537 : Nat.Prime 7580488537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (461, 1), (228383, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p228383 .nil)))) (by decide +kernel)
private theorem row21765 : Covered 21765 21766 :=
  one (certified_pair (j:=21765) (d:=183) p7580488171 p7580488537 (by decide +kernel))
private theorem p100153 : Nat.Prime 100153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2403673 : Nat.Prime 2403673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (100153, 1)]) (.cons p2 (.cons p3 (.cons p100153 .nil))) (by decide +kernel)
private theorem p7581184643 : Nat.Prime 7581184643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (83, 1), (2403673, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p2403673 .nil)))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7581185153 : Nat.Prime 7581185153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (37, 1), (1171, 1), (1367, 1)]) (.cons p2 (.cons p37 (.cons p1171 (.cons p1367 .nil)))) (by decide +kernel)
private theorem row21766 : Covered 21766 21767 :=
  one (certified_pair (j:=21766) (d:=255) p7581184643 p7581185153 (by decide +kernel))
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p21767 : Nat.Prime 21767 :=
  certified_prime (a:=5) (f:=[(2, 1), (10883, 1)]) (.cons p2 (.cons p10883 .nil)) (by decide +kernel)
private theorem p7581881441 : Nat.Prime 7581881441 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 5), (5, 1), (7, 1), (311, 1), (21767, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p311 (.cons p21767 .nil))))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p164823511 : Nat.Prime 164823511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (631, 1), (8707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p631 (.cons p8707 .nil))))) (by decide +kernel)
private theorem p7581881507 : Nat.Prime 7581881507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (164823511, 1)]) (.cons p2 (.cons p23 (.cons p164823511 .nil))) (by decide +kernel)
private theorem row21767 : Covered 21767 21768 :=
  one (certified_pair (j:=21767) (d:=33) p7581881441 p7581881507 (by decide +kernel))
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p60179191 : Nat.Prime 60179191 :=
  certified_prime (a:=29) (f:=[(2, 1), (3, 1), (5, 1), (691, 1), (2903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p691 (.cons p2903 .nil))))) (by decide +kernel)
private theorem p7582578067 : Nat.Prime 7582578067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (60179191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p60179191 .nil)))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8111 : Nat.Prime 8111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p291997 : Nat.Prime 291997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (8111, 1)]) (.cons p2 (.cons p3 (.cons p8111 .nil))) (by decide +kernel)
private theorem p7582578097 : Nat.Prime 7582578097 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (541, 1), (291997, 1)]) (.cons p2 (.cons p3 (.cons p541 (.cons p291997 .nil)))) (by decide +kernel)
private theorem row21768 : Covered 21768 21769 :=
  one (certified_pair (j:=21768) (d:=15) p7582578067 p7582578097 (by decide +kernel))
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p7583274581 : Nat.Prime 7583274581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (6221, 1), (8707, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6221 (.cons p8707 .nil))))) (by decide +kernel)
private theorem p5915191 : Nat.Prime 5915191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (73, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p73 .nil))))) (by decide +kernel)
private theorem p7583274863 : Nat.Prime 7583274863 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (641, 1), (5915191, 1)]) (.cons p2 (.cons p641 (.cons p5915191 .nil))) (by decide +kernel)
private theorem row21769 : Covered 21769 21770 :=
  one (certified_pair (j:=21769) (d:=141) p7583274581 p7583274863 (by decide +kernel))
private theorem p363217 : Nat.Prime 363217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p47 .nil))))) (by decide +kernel)
private theorem p758397097 : Nat.Prime 758397097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (29, 1), (363217, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p363217 .nil)))) (by decide +kernel)
private theorem p7583970971 : Nat.Prime 7583970971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (758397097, 1)]) (.cons p2 (.cons p5 (.cons p758397097 .nil))) (by decide +kernel)
private theorem p20359 : Nat.Prime 20359 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p947996477 : Nat.Prime 947996477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1663, 1), (20359, 1)]) (.cons p2 (.cons p7 (.cons p1663 (.cons p20359 .nil)))) (by decide +kernel)
private theorem p7583971817 : Nat.Prime 7583971817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (947996477, 1)]) (.cons p2 (.cons p947996477 .nil)) (by decide +kernel)
private theorem row21770 : Covered 21770 21771 :=
  one (certified_pair (j:=21770) (d:=423) p7583970971 p7583971817 (by decide +kernel))
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p7584667957 : Nat.Prime 7584667957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (23, 1), (631, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p631 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p7584668239 : Nat.Prime 7584668239 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (197, 1), (229, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 (.cons p229 (.cons p4003 .nil)))))) (by decide +kernel)
private theorem row21771 : Covered 21771 21772 :=
  one (certified_pair (j:=21771) (d:=141) p7584667957 p7584668239 (by decide +kernel))
private theorem p7585364261 : Nat.Prime 7585364261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (1013, 1), (8707, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1013 (.cons p8707 .nil))))) (by decide +kernel)
private theorem p183959 : Nat.Prime 183959 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (47, 1), (103, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7585365407 : Nat.Prime 7585365407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (389, 1), (183959, 1)]) (.cons p2 (.cons p53 (.cons p389 (.cons p183959 .nil)))) (by decide +kernel)
private theorem row21772 : Covered 21772 21773 :=
  one (certified_pair (j:=21772) (d:=573) p7585364261 p7585365407 (by decide +kernel))
private theorem p748723 : Nat.Prime 748723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p331 .nil))))) (by decide +kernel)
private theorem p7586061437 : Nat.Prime 7586061437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (149, 1), (748723, 1)]) (.cons p2 (.cons p17 (.cons p149 (.cons p748723 .nil)))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p372523 : Nat.Prime 372523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p2235139 : Nat.Prime 2235139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (372523, 1)]) (.cons p2 (.cons p3 (.cons p372523 .nil))) (by decide +kernel)
private theorem p7586061767 : Nat.Prime 7586061767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1697, 1), (2235139, 1)]) (.cons p2 (.cons p1697 (.cons p2235139 .nil))) (by decide +kernel)
private theorem row21773 : Covered 21773 21774 :=
  one (certified_pair (j:=21773) (d:=165) p7586061437 p7586061767 (by decide +kernel))
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p12647 : Nat.Prime 12647 :=
  certified_prime (a:=5) (f:=[(2, 1), (6323, 1)]) (.cons p2 (.cons p6323 .nil)) (by decide +kernel)
private theorem p7586758243 : Nat.Prime 7586758243 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (23, 2), (12647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p12647 .nil))))) (by decide +kernel)
private theorem p14869 : Nat.Prime 14869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p7586758561 : Nat.Prime 7586758561 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (1063, 1), (14869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1063 (.cons p14869 .nil))))) (by decide +kernel)
private theorem row21774 : Covered 21774 21775 :=
  one (certified_pair (j:=21774) (d:=159) p7586758243 p7586758561 (by decide +kernel))
private theorem p3793727603 : Nat.Prime 3793727603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (257, 1), (383, 1), (2753, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p383 (.cons p2753 .nil))))) (by decide +kernel)
private theorem p7587455207 : Nat.Prime 7587455207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3793727603, 1)]) (.cons p2 (.cons p3793727603 .nil)) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p7587455261 : Nat.Prime 7587455261 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (1733, 1), (2843, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1733 (.cons p2843 .nil)))))) (by decide +kernel)
private theorem row21775 : Covered 21775 21776 :=
  one (certified_pair (j:=21775) (d:=27) p7587455207 p7587455261 (by decide +kernel))
private theorem p248141 : Nat.Prime 248141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (653, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p653 .nil)))) (by decide +kernel)
private theorem p27295511 : Nat.Prime 27295511 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (11, 1), (248141, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p248141 .nil)))) (by decide +kernel)
private theorem p7588152059 : Nat.Prime 7588152059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (139, 1), (27295511, 1)]) (.cons p2 (.cons p139 (.cons p27295511 .nil))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p7588152137 : Nat.Prime 7588152137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (269, 1), (569, 1), (6197, 1)]) (.cons p2 (.cons p269 (.cons p569 (.cons p6197 .nil)))) (by decide +kernel)
private theorem row21776 : Covered 21776 21777 :=
  one (certified_pair (j:=21776) (d:=39) p7588152059 p7588152137 (by decide +kernel))
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p15991 : Nat.Prime 15991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p7588848871 : Nat.Prime 7588848871 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (5273, 1), (15991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5273 (.cons p15991 .nil))))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p158537 : Nat.Prime 158537 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p149 .nil)))) (by decide +kernel)
private theorem p7588849117 : Nat.Prime 7588849117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (3989, 1), (158537, 1)]) (.cons p2 (.cons p3 (.cons p3989 (.cons p158537 .nil)))) (by decide +kernel)
private theorem row21777 : Covered 21777 21778 :=
  one (certified_pair (j:=21777) (d:=123) p7588848871 p7588849117 (by decide +kernel))
private theorem p21799 : Nat.Prime 21799 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p1395137 : Nat.Prime 1395137 :=
  certified_prime (a:=3) (f:=[(2, 6), (21799, 1)]) (.cons p2 (.cons p21799 .nil)) (by decide +kernel)
private theorem p27902741 : Nat.Prime 27902741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1395137, 1)]) (.cons p2 (.cons p5 (.cons p1395137 .nil))) (by decide +kernel)
private theorem p7589545553 : Nat.Prime 7589545553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17, 1), (27902741, 1)]) (.cons p2 (.cons p17 (.cons p27902741 .nil))) (by decide +kernel)
private theorem p90481 : Nat.Prime 90481 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p758954629 : Nat.Prime 758954629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (233, 1), (90481, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p90481 .nil)))) (by decide +kernel)
private theorem p7589546291 : Nat.Prime 7589546291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (758954629, 1)]) (.cons p2 (.cons p5 (.cons p758954629 .nil))) (by decide +kernel)
private theorem row21778 : Covered 21778 21779 :=
  one (certified_pair (j:=21778) (d:=369) p7589545553 p7589546291 (by decide +kernel))
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1828093 : Nat.Prime 1828093 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (3109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3109 .nil)))) (by decide +kernel)
private theorem p21937117 : Nat.Prime 21937117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1828093, 1)]) (.cons p2 (.cons p3 (.cons p1828093 .nil))) (by decide +kernel)
private theorem p7590242483 : Nat.Prime 7590242483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (173, 1), (21937117, 1)]) (.cons p2 (.cons p173 (.cons p21937117 .nil))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p22531 : Nat.Prime 22531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p751 .nil)))) (by decide +kernel)
private theorem p7590243281 : Nat.Prime 7590243281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (4211, 1), (22531, 1)]) (.cons p2 (.cons p5 (.cons p4211 (.cons p22531 .nil)))) (by decide +kernel)
private theorem row21779 : Covered 21779 21780 :=
  one (certified_pair (j:=21779) (d:=399) p7590242483 p7590243281 (by decide +kernel))
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p57221 : Nat.Prime 57221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2861, 1)]) (.cons p2 (.cons p5 (.cons p2861 .nil))) (by decide +kernel)
private theorem p3776587 : Nat.Prime 3776587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (57221, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p57221 .nil)))) (by decide +kernel)
private theorem p7590939871 : Nat.Prime 7590939871 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1), (3776587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p3776587 .nil))))) (by decide +kernel)
private theorem p7590939877 : Nat.Prime 7590939877 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (13, 2), (1117, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1117 .nil)))) (by decide +kernel)
private theorem row21780 : Covered 21780 21781 :=
  one (certified_pair (j:=21780) (d:=3) p7590939871 p7590939877 (by decide +kernel))
private theorem p52719697 : Nat.Prime 52719697 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (269, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p1897909093 : Nat.Prime 1897909093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (52719697, 1)]) (.cons p2 (.cons p3 (.cons p52719697 .nil))) (by decide +kernel)
private theorem p7591636373 : Nat.Prime 7591636373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1897909093, 1)]) (.cons p2 (.cons p1897909093 .nil)) (by decide +kernel)
private theorem p9283 : Nat.Prime 9283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p379581871 : Nat.Prime 379581871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (47, 1), (9283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p47 (.cons p9283 .nil)))))) (by decide +kernel)
private theorem p3795818711 : Nat.Prime 3795818711 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (379581871, 1)]) (.cons p2 (.cons p5 (.cons p379581871 .nil))) (by decide +kernel)
private theorem p7591637423 : Nat.Prime 7591637423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3795818711, 1)]) (.cons p2 (.cons p3795818711 .nil)) (by decide +kernel)
private theorem row21781 : Covered 21781 21782 :=
  one (certified_pair (j:=21781) (d:=525) p7591636373 p7591637423 (by decide +kernel))
private theorem p223303939 : Nat.Prime 223303939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (233, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p233 (.cons p1117 .nil)))))) (by decide +kernel)
private theorem p7592333927 : Nat.Prime 7592333927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (223303939, 1)]) (.cons p2 (.cons p17 (.cons p223303939 .nil))) (by decide +kernel)
private theorem p12143 : Nat.Prime 12143 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (467, 1)]) (.cons p2 (.cons p13 (.cons p467 .nil))) (by decide +kernel)
private theorem p170003 : Nat.Prime 170003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (12143, 1)]) (.cons p2 (.cons p7 (.cons p12143 .nil))) (by decide +kernel)
private theorem p7592333981 : Nat.Prime 7592333981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (29, 1), (170003, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p170003 .nil)))))) (by decide +kernel)
private theorem row21782 : Covered 21782 21783 :=
  one (certified_pair (j:=21782) (d:=27) p7592333927 p7592333981 (by decide +kernel))
private theorem p7593030481 : Nat.Prime 7593030481 :=
  certified_prime_with_fuel (fuel:=33) (a:=34) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (23, 1), (37, 1), (47, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p37 (.cons p47 (.cons p113 .nil)))))))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p21647 : Nat.Prime 21647 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (137, 1)]) (.cons p2 (.cons p79 (.cons p137 .nil))) (by decide +kernel)
private theorem p7593031603 : Nat.Prime 7593031603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (1499, 1), (21647, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1499 (.cons p21647 .nil))))) (by decide +kernel)
private theorem row21783 : Covered 21783 21784 :=
  one (certified_pair (j:=21783) (d:=561) p7593030481 p7593031603 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p1730567 : Nat.Prime 1730567 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (2213, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p2213 .nil)))) (by decide +kernel)
private theorem p7593727997 : Nat.Prime 7593727997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1097, 1), (1730567, 1)]) (.cons p2 (.cons p1097 (.cons p1730567 .nil))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p12107 : Nat.Prime 12107 :=
  certified_prime (a:=2) (f:=[(2, 1), (6053, 1)]) (.cons p2 (.cons p6053 .nil)) (by decide +kernel)
private theorem p7593728327 : Nat.Prime 7593728327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (7649, 1), (12107, 1)]) (.cons p2 (.cons p41 (.cons p7649 (.cons p12107 .nil)))) (by decide +kernel)
private theorem row21784 : Covered 21784 21785 :=
  one (certified_pair (j:=21784) (d:=165) p7593727997 p7593728327 (by decide +kernel))
private theorem p27449 : Nat.Prime 27449 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (73, 1)]) (.cons p2 (.cons p47 (.cons p73 .nil))) (by decide +kernel)
private theorem p138337 : Nat.Prime 138337 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p7594424627 : Nat.Prime 7594424627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (27449, 1), (138337, 1)]) (.cons p2 (.cons p27449 (.cons p138337 .nil))) (by decide +kernel)
private theorem p7594426001 : Nat.Prime 7594426001 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 3), (7, 1), (457, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p457 (.cons p1187 .nil))))) (by decide +kernel)
private theorem row21785 : Covered 21785 21786 :=
  one (certified_pair (j:=21785) (d:=687) p7594424627 p7594426001 (by decide +kernel))
private theorem p8191 : Nat.Prime 8191 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p7595121133 : Nat.Prime 7595121133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (43, 1), (599, 1), (8191, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p599 (.cons p8191 .nil))))) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p10163 : Nat.Prime 10163 :=
  certified_prime (a:=2) (f:=[(2, 1), (5081, 1)]) (.cons p2 (.cons p5081 .nil)) (by decide +kernel)
private theorem p20327 : Nat.Prime 20327 :=
  certified_prime (a:=5) (f:=[(2, 1), (10163, 1)]) (.cons p2 (.cons p10163 .nil)) (by decide +kernel)
private theorem p121963 : Nat.Prime 121963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20327, 1)]) (.cons p2 (.cons p3 (.cons p20327 .nil))) (by decide +kernel)
private theorem p7595123863 : Nat.Prime 7595123863 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (107, 1), (121963, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p107 (.cons p121963 .nil))))) (by decide +kernel)
private theorem row21786 : Covered 21786 21787 :=
  one (certified_pair (j:=21786) (d:=1365) p7595121133 p7595123863 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p7595819549 : Nat.Prime 7595819549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (3023, 1), (21661, 1)]) (.cons p2 (.cons p29 (.cons p3023 (.cons p21661 .nil)))) (by decide +kernel)
private theorem p13417 : Nat.Prime 13417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p16651 : Nat.Prime 16651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p7595819879 : Nat.Prime 7595819879 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (13417, 1), (16651, 1)]) (.cons p2 (.cons p17 (.cons p13417 (.cons p16651 .nil)))) (by decide +kernel)
private theorem row21787 : Covered 21787 21788 :=
  one (certified_pair (j:=21787) (d:=165) p7595819549 p7595819879 (by decide +kernel))
private theorem p6373 : Nat.Prime 6373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2906089 : Nat.Prime 2906089 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (6373, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6373 .nil)))) (by decide +kernel)
private theorem p7596516647 : Nat.Prime 7596516647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1307, 1), (2906089, 1)]) (.cons p2 (.cons p1307 (.cons p2906089 .nil))) (by decide +kernel)
private theorem p10609661 : Nat.Prime 10609661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (619, 1), (857, 1)]) (.cons p2 (.cons p5 (.cons p619 (.cons p857 .nil)))) (by decide +kernel)
private theorem p7596517277 : Nat.Prime 7596517277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (179, 1), (10609661, 1)]) (.cons p2 (.cons p179 (.cons p10609661 .nil))) (by decide +kernel)
private theorem row21788 : Covered 21788 21789 :=
  one (certified_pair (j:=21788) (d:=315) p7596516647 p7596517277 (by decide +kernel))
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p23887 : Nat.Prime 23887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p7597212577 : Nat.Prime 7597212577 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 1), (3313, 1), (23887, 1)]) (.cons p2 (.cons p3 (.cons p3313 (.cons p23887 .nil)))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p58013 : Nat.Prime 58013 :=
  certified_prime (a:=2) (f:=[(2, 2), (14503, 1)]) (.cons p2 (.cons p14503 .nil)) (by decide +kernel)
private theorem p116027 : Nat.Prime 116027 :=
  certified_prime (a:=2) (f:=[(2, 1), (58013, 1)]) (.cons p2 (.cons p58013 .nil)) (by decide +kernel)
private theorem p7597215907 : Nat.Prime 7597215907 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (1559, 1), (116027, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1559 (.cons p116027 .nil))))) (by decide +kernel)
private theorem row21789 : Covered 21789 21790 :=
  one (certified_pair (j:=21789) (d:=1665) p7597212577 p7597215907 (by decide +kernel))
private theorem p749153 : Nat.Prime 749153 :=
  certified_prime (a:=3) (f:=[(2, 5), (41, 1), (571, 1)]) (.cons p2 (.cons p41 (.cons p571 .nil))) (by decide +kernel)
private theorem p7597909727 : Nat.Prime 7597909727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (461, 1), (749153, 1)]) (.cons p2 (.cons p11 (.cons p461 (.cons p749153 .nil)))) (by decide +kernel)
private theorem p12391 : Nat.Prime 12391 :=
  certified_prime (a:=26) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p7597913381 : Nat.Prime 7597913381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (31, 1), (43, 1), (12391, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 (.cons p43 (.cons p12391 .nil)))))) (by decide +kernel)
private theorem row21790 : Covered 21790 21791 :=
  one (certified_pair (j:=21790) (d:=1827) p7597909727 p7597913381 (by decide +kernel))
private theorem p11353 : Nat.Prime 11353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p83663 : Nat.Prime 83663 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (709, 1)]) (.cons p2 (.cons p59 (.cons p709 .nil))) (by decide +kernel)
private theorem p7598608313 : Nat.Prime 7598608313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11353, 1), (83663, 1)]) (.cons p2 (.cons p11353 (.cons p83663 .nil))) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p686911 : Nat.Prime 686911 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (3271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3271 .nil))))) (by decide +kernel)
private theorem p7598609483 : Nat.Prime 7598609483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5531, 1), (686911, 1)]) (.cons p2 (.cons p5531 (.cons p686911 .nil))) (by decide +kernel)
private theorem row21791 : Covered 21791 21792 :=
  one (certified_pair (j:=21791) (d:=585) p7598608313 p7598609483 (by decide +kernel))
private theorem p9811 : Nat.Prime 9811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p25819 : Nat.Prime 25819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p331 .nil)))) (by decide +kernel)
private theorem p7599306271 : Nat.Prime 7599306271 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (9811, 1), (25819, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9811 (.cons p25819 .nil))))) (by decide +kernel)
private theorem p7599306277 : Nat.Prime 7599306277 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 4), (29, 2), (167, 2)]) (.cons p2 (.cons p3 (.cons p29 (.cons p167 .nil)))) (by decide +kernel)
private theorem row21792 : Covered 21792 21793 :=
  one (certified_pair (j:=21792) (d:=3) p7599306271 p7599306277 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p328379 : Nat.Prime 328379 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (1453, 1)]) (.cons p2 (.cons p113 (.cons p1453 .nil))) (by decide +kernel)
private theorem p7600003577 : Nat.Prime 7600003577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (263, 1), (328379, 1)]) (.cons p2 (.cons p11 (.cons p263 (.cons p328379 .nil)))) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p7600003787 : Nat.Prime 7600003787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (61, 1), (233, 1), (6521, 1)]) (.cons p2 (.cons p41 (.cons p61 (.cons p233 (.cons p6521 .nil))))) (by decide +kernel)
private theorem row21793 : Covered 21793 21794 :=
  one (certified_pair (j:=21793) (d:=105) p7600003577 p7600003787 (by decide +kernel))
private theorem p100207 : Nat.Prime 100207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p293 .nil)))) (by decide +kernel)
private theorem p7600700951 : Nat.Prime 7600700951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (37, 1), (41, 1), (100207, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p41 (.cons p100207 .nil))))) (by decide +kernel)
private theorem p128477 : Nat.Prime 128477 :=
  certified_prime (a:=2) (f:=[(2, 2), (32119, 1)]) (.cons p2 (.cons p32119 .nil)) (by decide +kernel)
private theorem p3854311 : Nat.Prime 3854311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (128477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p128477 .nil)))) (by decide +kernel)
private theorem p7600701293 : Nat.Prime 7600701293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (3854311, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p3854311 .nil)))) (by decide +kernel)
private theorem row21794 : Covered 21794 21795 :=
  one (certified_pair (j:=21794) (d:=171) p7600700951 p7600701293 (by decide +kernel))
private theorem p70313 : Nat.Prime 70313 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p180985663 : Nat.Prime 180985663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (70313, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p70313 .nil))))) (by decide +kernel)
private theorem p7601397847 : Nat.Prime 7601397847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (180985663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p180985663 .nil)))) (by decide +kernel)
private theorem p16417 : Nat.Prime 16417 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p7601399341 : Nat.Prime 7601399341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7717, 1), (16417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7717 (.cons p16417 .nil))))) (by decide +kernel)
private theorem row21795 : Covered 21795 21796 :=
  one (certified_pair (j:=21795) (d:=747) p7601397847 p7601399341 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7602095777 : Nat.Prime 7602095777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (19, 1), (31, 1), (37, 1), (991, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 (.cons p37 (.cons p991 .nil)))))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p16091 : Nat.Prime 16091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1609, 1)]) (.cons p2 (.cons p5 (.cons p1609 .nil))) (by decide +kernel)
private theorem p543006887 : Nat.Prime 543006887 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (359, 1), (16091, 1)]) (.cons p2 (.cons p47 (.cons p359 (.cons p16091 .nil)))) (by decide +kernel)
private theorem p7602096419 : Nat.Prime 7602096419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (543006887, 1)]) (.cons p2 (.cons p7 (.cons p543006887 .nil))) (by decide +kernel)
private theorem row21796 : Covered 21796 21797 :=
  one (certified_pair (j:=21796) (d:=321) p7602095777 p7602096419 (by decide +kernel))
private theorem p12611 : Nat.Prime 12611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p7602793571 : Nat.Prime 7602793571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 2), (167, 1), (12611, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p167 (.cons p12611 .nil))))) (by decide +kernel)
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p7602793697 : Nat.Prime 7602793697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (47, 1), (1103, 1), (4583, 1)]) (.cons p2 (.cons p47 (.cons p1103 (.cons p4583 .nil)))) (by decide +kernel)
private theorem row21797 : Covered 21797 21798 :=
  one (certified_pair (j:=21797) (d:=63) p7602793571 p7602793697 (by decide +kernel))
private theorem p1267248481 : Nat.Prime 1267248481 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (23, 1), (79, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p79 (.cons p1453 .nil)))))) (by decide +kernel)
private theorem p7603490887 : Nat.Prime 7603490887 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1267248481, 1)]) (.cons p2 (.cons p3 (.cons p1267248481 .nil))) (by decide +kernel)
private theorem p497741 : Nat.Prime 497741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p607 .nil)))) (by decide +kernel)
private theorem p7603491517 : Nat.Prime 7603491517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (67, 1), (497741, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 (.cons p497741 .nil))))) (by decide +kernel)
private theorem row21798 : Covered 21798 21799 :=
  one (certified_pair (j:=21798) (d:=315) p7603490887 p7603491517 (by decide +kernel))
private theorem p7604188751 : Nat.Prime 7604188751 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 4), (47, 1), (71, 1), (1823, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p71 (.cons p1823 .nil))))) (by decide +kernel)
private theorem p363767 : Nat.Prime 363767 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (823, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p823 .nil)))) (by decide +kernel)
private theorem p2182603 : Nat.Prime 2182603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (363767, 1)]) (.cons p2 (.cons p3 (.cons p363767 .nil))) (by decide +kernel)
private theorem p7604188853 : Nat.Prime 7604188853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (67, 1), (2182603, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p2182603 .nil)))) (by decide +kernel)
private theorem row21799 : Covered 21799 21800 :=
  one (certified_pair (j:=21799) (d:=51) p7604188751 p7604188853 (by decide +kernel))
private theorem p31793 : Nat.Prime 31793 :=
  certified_prime (a:=3) (f:=[(2, 4), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p950610701 : Nat.Prime 950610701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (23, 1), (31793, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p31793 .nil))))) (by decide +kernel)
private theorem p7604885609 : Nat.Prime 7604885609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (950610701, 1)]) (.cons p2 (.cons p950610701 .nil)) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p471241 : Nat.Prime 471241 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p7604887259 : Nat.Prime 7604887259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (8069, 1), (471241, 1)]) (.cons p2 (.cons p8069 (.cons p471241 .nil))) (by decide +kernel)
private theorem row21800 : Covered 21800 21801 :=
  one (certified_pair (j:=21800) (d:=825) p7604885609 p7604887259 (by decide +kernel))
private theorem p749171 : Nat.Prime 749171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (3943, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3943 .nil)))) (by decide +kernel)
private theorem p140844149 : Nat.Prime 140844149 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (749171, 1)]) (.cons p2 (.cons p47 (.cons p749171 .nil))) (by decide +kernel)
private theorem p7605584047 : Nat.Prime 7605584047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (140844149, 1)]) (.cons p2 (.cons p3 (.cons p140844149 .nil))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p7605584149 : Nat.Prime 7605584149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (97, 1), (2143, 1), (3049, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p2143 (.cons p3049 .nil))))) (by decide +kernel)
private theorem row21801 : Covered 21801 21802 :=
  one (certified_pair (j:=21801) (d:=51) p7605584047 p7605584149 (by decide +kernel))
private theorem p73039 : Nat.Prime 73039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p47 .nil))))) (by decide +kernel)
private theorem p7606281461 : Nat.Prime 7606281461 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (41, 1), (127, 1), (73039, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p127 (.cons p73039 .nil))))) (by decide +kernel)
private theorem p312527 : Nat.Prime 312527 :=
  certified_prime (a:=5) (f:=[(2, 1), (307, 1), (509, 1)]) (.cons p2 (.cons p307 (.cons p509 .nil))) (by decide +kernel)
private theorem p7606282127 : Nat.Prime 7606282127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (283, 1), (312527, 1)]) (.cons p2 (.cons p43 (.cons p283 (.cons p312527 .nil)))) (by decide +kernel)
private theorem row21802 : Covered 21802 21803 :=
  one (certified_pair (j:=21802) (d:=333) p7606281461 p7606282127 (by decide +kernel))
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p1945519 : Nat.Prime 1945519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (6899, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p6899 .nil)))) (by decide +kernel)
private theorem p7606979291 : Nat.Prime 7606979291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (1945519, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p1945519 .nil))))) (by decide +kernel)
private theorem p14197 : Nat.Prime 14197 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p66977 : Nat.Prime 66977 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7606979753 : Nat.Prime 7606979753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (14197, 1), (66977, 1)]) (.cons p2 (.cons p14197 (.cons p66977 .nil))) (by decide +kernel)
private theorem row21803 : Covered 21803 21804 :=
  one (certified_pair (j:=21803) (d:=231) p7606979291 p7606979753 (by decide +kernel))
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7607677111 : Nat.Prime 7607677111 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1), (139, 1), (7211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p139 (.cons p7211 .nil))))))) (by decide +kernel)
private theorem p62627 : Nat.Prime 62627 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (181, 1)]) (.cons p2 (.cons p173 (.cons p181 .nil))) (by decide +kernel)
private theorem p7607677453 : Nat.Prime 7607677453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (191, 1), (62627, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p191 (.cons p62627 .nil))))) (by decide +kernel)
private theorem row21804 : Covered 21804 21805 :=
  one (certified_pair (j:=21804) (d:=171) p7607677111 p7607677453 (by decide +kernel))
private theorem p39799 : Nat.Prime 39799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7608374831 : Nat.Prime 7608374831 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (2731, 1), (39799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2731 (.cons p39799 .nil))))) (by decide +kernel)
private theorem p12109 : Nat.Prime 12109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p1009 .nil))) (by decide +kernel)
private theorem p157081 : Nat.Prime 157081 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p7608375317 : Nat.Prime 7608375317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (12109, 1), (157081, 1)]) (.cons p2 (.cons p12109 (.cons p157081 .nil))) (by decide +kernel)
private theorem row21805 : Covered 21805 21806 :=
  one (certified_pair (j:=21805) (d:=243) p7608374831 p7608375317 (by decide +kernel))
private theorem p33997 : Nat.Prime 33997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p2833 .nil))) (by decide +kernel)
private theorem p7609072553 : Nat.Prime 7609072553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (101, 1), (277, 1), (33997, 1)]) (.cons p2 (.cons p101 (.cons p277 (.cons p33997 .nil)))) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p3709 : Nat.Prime 3709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p749219 : Nat.Prime 749219 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (3709, 1)]) (.cons p2 (.cons p101 (.cons p3709 .nil))) (by decide +kernel)
private theorem p1498439 : Nat.Prime 1498439 :=
  certified_prime (a:=13) (f:=[(2, 1), (749219, 1)]) (.cons p2 (.cons p749219 .nil)) (by decide +kernel)
private theorem p7609073243 : Nat.Prime 7609073243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2539, 1), (1498439, 1)]) (.cons p2 (.cons p2539 (.cons p1498439 .nil))) (by decide +kernel)
private theorem row21806 : Covered 21806 21807 :=
  one (certified_pair (j:=21806) (d:=345) p7609072553 p7609073243 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p97561157 : Nat.Prime 97561157 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (37, 1), (1223, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p37 (.cons p1223 .nil))))) (by decide +kernel)
private theorem p7609770247 : Nat.Prime 7609770247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (97561157, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97561157 .nil)))) (by decide +kernel)
private theorem p6733 : Nat.Prime 6733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7609771261 : Nat.Prime 7609771261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (13, 1), (23, 1), (6733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p6733 .nil))))))) (by decide +kernel)
private theorem row21807 : Covered 21807 21808 :=
  one (certified_pair (j:=21807) (d:=507) p7609770247 p7609771261 (by decide +kernel))
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p12577 : Nat.Prime 12577 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p7610468471 : Nat.Prime 7610468471 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (5501, 1), (12577, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5501 (.cons p12577 .nil))))) (by decide +kernel)
private theorem p10111 : Nat.Prime 10111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p11069 : Nat.Prime 11069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2767, 1)]) (.cons p2 (.cons p2767 .nil)) (by decide +kernel)
private theorem p7610468813 : Nat.Prime 7610468813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (10111, 1), (11069, 1)]) (.cons p2 (.cons p17 (.cons p10111 (.cons p11069 .nil)))) (by decide +kernel)
private theorem row21808 : Covered 21808 21809 :=
  one (certified_pair (j:=21808) (d:=171) p7610468471 p7610468813 (by decide +kernel))
private theorem p28351 : Nat.Prime 28351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7611166163 : Nat.Prime 7611166163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (269, 1), (499, 1), (28351, 1)]) (.cons p2 (.cons p269 (.cons p499 (.cons p28351 .nil)))) (by decide +kernel)
private theorem p651641 : Nat.Prime 651641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (1481, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1481 .nil)))) (by decide +kernel)
private theorem p95139587 : Nat.Prime 95139587 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (651641, 1)]) (.cons p2 (.cons p73 (.cons p651641 .nil))) (by decide +kernel)
private theorem p7611166961 : Nat.Prime 7611166961 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (95139587, 1)]) (.cons p2 (.cons p5 (.cons p95139587 .nil))) (by decide +kernel)
private theorem row21809 : Covered 21809 21810 :=
  one (certified_pair (j:=21809) (d:=399) p7611166163 p7611166961 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p7611864277 : Nat.Prime 7611864277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (967, 1), (9239, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p967 (.cons p9239 .nil))))) (by decide +kernel)
private theorem p28429 : Nat.Prime 28429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7611864751 : Nat.Prime 7611864751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (5, 3), (7, 1), (17, 1), (28429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p28429 .nil)))))) (by decide +kernel)
private theorem row21810 : Covered 21810 21811 :=
  one (certified_pair (j:=21810) (d:=237) p7611864277 p7611864751 (by decide +kernel))
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p147811 : Nat.Prime 147811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p379 .nil))))) (by decide +kernel)
private theorem p7612562123 : Nat.Prime 7612562123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (2341, 1), (147811, 1)]) (.cons p2 (.cons p11 (.cons p2341 (.cons p147811 .nil)))) (by decide +kernel)
private theorem p113539 : Nat.Prime 113539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p149 .nil)))) (by decide +kernel)
private theorem p7612562873 : Nat.Prime 7612562873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 2), (29, 1), (113539, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p113539 .nil)))) (by decide +kernel)
private theorem row21811 : Covered 21811 21812 :=
  one (certified_pair (j:=21811) (d:=375) p7612562123 p7612562873 (by decide +kernel))
private theorem p394633 : Nat.Prime 394633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 5), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p41831099 : Nat.Prime 41831099 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (394633, 1)]) (.cons p2 (.cons p53 (.cons p394633 .nil))) (by decide +kernel)
private theorem p7613260019 : Nat.Prime 7613260019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (41831099, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p41831099 .nil)))) (by decide +kernel)
private theorem p13217467 : Nat.Prime 13217467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (101, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p475828813 : Nat.Prime 475828813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13217467, 1)]) (.cons p2 (.cons p3 (.cons p13217467 .nil))) (by decide +kernel)
private theorem p7613261009 : Nat.Prime 7613261009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (475828813, 1)]) (.cons p2 (.cons p475828813 .nil)) (by decide +kernel)
private theorem row21812 : Covered 21812 21813 :=
  one (certified_pair (j:=21812) (d:=495) p7613260019 p7613261009 (by decide +kernel))
private theorem p3688933 : Nat.Prime 3688933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p107 .nil))))) (by decide +kernel)
private theorem p7613957713 : Nat.Prime 7613957713 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (43, 1), (3688933, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p3688933 .nil)))) (by decide +kernel)
private theorem p6653 : Nat.Prime 6653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1)]) (.cons p2 (.cons p1663 .nil)) (by decide +kernel)
private theorem p84599549 : Nat.Prime 84599549 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 2), (6653, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p6653 .nil)))) (by decide +kernel)
private theorem p7613959411 : Nat.Prime 7613959411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (84599549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p84599549 .nil)))) (by decide +kernel)
private theorem row21813 : Covered 21813 21814 :=
  one (certified_pair (j:=21813) (d:=849) p7613957713 p7613959411 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p7614656603 : Nat.Prime 7614656603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (127, 1), (1831, 1), (2339, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p1831 (.cons p2339 .nil))))) (by decide +kernel)
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p190366417 : Nat.Prime 190366417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (101, 1), (4363, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p4363 .nil)))) (by decide +kernel)
private theorem p7614656681 : Nat.Prime 7614656681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (190366417, 1)]) (.cons p2 (.cons p5 (.cons p190366417 .nil))) (by decide +kernel)
private theorem row21814 : Covered 21814 21815 :=
  one (certified_pair (j:=21814) (d:=39) p7614656603 p7614656681 (by decide +kernel))
private theorem p8896441 : Nat.Prime 8896441 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p7615353497 : Nat.Prime 7615353497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (107, 1), (8896441, 1)]) (.cons p2 (.cons p107 (.cons p8896441 .nil))) (by decide +kernel)
private theorem p18013 : Nat.Prime 18013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p7615356011 : Nat.Prime 7615356011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (631, 1), (18013, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p631 (.cons p18013 .nil))))) (by decide +kernel)
private theorem row21815 : Covered 21815 21816 :=
  one (certified_pair (j:=21815) (d:=1257) p7615353497 p7615356011 (by decide +kernel))
private theorem p32063 : Nat.Prime 32063 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p7616052643 : Nat.Prime 7616052643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (59, 1), (61, 1), (32063, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p61 (.cons p32063 .nil)))))) (by decide +kernel)
private theorem p94109 : Nat.Prime 94109 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3361, 1)]) (.cons p2 (.cons p7 (.cons p3361 .nil))) (by decide +kernel)
private theorem p7616053153 : Nat.Prime 7616053153 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (281, 1), (94109, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p94109 .nil)))) (by decide +kernel)
private theorem row21816 : Covered 21816 21817 :=
  one (certified_pair (j:=21816) (d:=255) p7616052643 p7616053153 (by decide +kernel))
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p16649 : Nat.Prime 16649 :=
  certified_prime (a:=3) (f:=[(2, 3), (2081, 1)]) (.cons p2 (.cons p2081 .nil)) (by decide +kernel)
private theorem p7616751011 : Nat.Prime 7616751011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (4159, 1), (16649, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4159 (.cons p16649 .nil))))) (by decide +kernel)
private theorem p14876467 : Nat.Prime 14876467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2), (31, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p661 .nil))))) (by decide +kernel)
private theorem p238023473 : Nat.Prime 238023473 :=
  certified_prime (a:=3) (f:=[(2, 4), (14876467, 1)]) (.cons p2 (.cons p14876467 .nil)) (by decide +kernel)
private theorem p7616751137 : Nat.Prime 7616751137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (238023473, 1)]) (.cons p2 (.cons p238023473 .nil)) (by decide +kernel)
private theorem row21817 : Covered 21817 21818 :=
  one (certified_pair (j:=21817) (d:=63) p7616751011 p7616751137 (by decide +kernel))
private theorem p982643 : Nat.Prime 982643 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 2), (1361, 1)]) (.cons p2 (.cons p19 (.cons p1361 .nil))) (by decide +kernel)
private theorem p100229587 : Nat.Prime 100229587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (982643, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p982643 .nil)))) (by decide +kernel)
private theorem p7617448613 : Nat.Prime 7617448613 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (19, 1), (100229587, 1)]) (.cons p2 (.cons p19 (.cons p100229587 .nil))) (by decide +kernel)
private theorem p1154159 : Nat.Prime 1154159 :=
  certified_prime (a:=13) (f:=[(2, 1), (59, 1), (9781, 1)]) (.cons p2 (.cons p59 (.cons p9781 .nil))) (by decide +kernel)
private theorem p13849909 : Nat.Prime 13849909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1154159, 1)]) (.cons p2 (.cons p3 (.cons p1154159 .nil))) (by decide +kernel)
private theorem p7617449951 : Nat.Prime 7617449951 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (13849909, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13849909 .nil)))) (by decide +kernel)
private theorem row21818 : Covered 21818 21819 :=
  one (certified_pair (j:=21818) (d:=669) p7617448613 p7617449951 (by decide +kernel))
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p2112631 : Nat.Prime 2112631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (5417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p5417 .nil))))) (by decide +kernel)
private theorem p7618147387 : Nat.Prime 7618147387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (601, 1), (2112631, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p2112631 .nil)))) (by decide +kernel)
private theorem p7618147657 : Nat.Prime 7618147657 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (47, 1), (593, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p593 (.cons p1627 .nil)))))) (by decide +kernel)
private theorem row21819 : Covered 21819 21820 :=
  one (certified_pair (j:=21819) (d:=135) p7618147387 p7618147657 (by decide +kernel))
private theorem p14051 : Nat.Prime 14051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (281, 1)]) (.cons p2 (.cons p5 (.cons p281 .nil))) (by decide +kernel)
private theorem p7618845629 : Nat.Prime 7618845629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (283, 1), (479, 1), (14051, 1)]) (.cons p2 (.cons p283 (.cons p479 (.cons p14051 .nil)))) (by decide +kernel)
private theorem p3809422979 : Nat.Prime 3809422979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (173, 2), (2767, 1)]) (.cons p2 (.cons p23 (.cons p173 (.cons p2767 .nil)))) (by decide +kernel)
private theorem p7618845959 : Nat.Prime 7618845959 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3809422979, 1)]) (.cons p2 (.cons p3809422979 .nil)) (by decide +kernel)
private theorem row21820 : Covered 21820 21821 :=
  one (certified_pair (j:=21820) (d:=165) p7618845629 p7618845959 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p7619543969 : Nat.Prime 7619543969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (181, 1), (1019, 1), (1291, 1)]) (.cons p2 (.cons p181 (.cons p1019 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p13291 : Nat.Prime 13291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p443 .nil)))) (by decide +kernel)
private theorem p40949 : Nat.Prime 40949 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (353, 1)]) (.cons p2 (.cons p29 (.cons p353 .nil))) (by decide +kernel)
private theorem p7619544227 : Nat.Prime 7619544227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13291, 1), (40949, 1)]) (.cons p2 (.cons p7 (.cons p13291 (.cons p40949 .nil)))) (by decide +kernel)
private theorem row21821 : Covered 21821 21822 :=
  one (certified_pair (j:=21821) (d:=129) p7619543969 p7619544227 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p79377523 : Nat.Prime 79377523 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (107, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p107 (.cons p1039 .nil)))))) (by decide +kernel)
private theorem p7620242209 : Nat.Prime 7620242209 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 5), (3, 1), (79377523, 1)]) (.cons p2 (.cons p3 (.cons p79377523 .nil))) (by decide +kernel)
private theorem p175979 : Nat.Prime 175979 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (421, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p421 .nil)))) (by decide +kernel)
private theorem p7620242659 : Nat.Prime 7620242659 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1031, 1), (175979, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1031 (.cons p175979 .nil))))) (by decide +kernel)
private theorem row21822 : Covered 21822 21823 :=
  one (certified_pair (j:=21822) (d:=225) p7620242209 p7620242659 (by decide +kernel))
private theorem p727189 : Nat.Prime 727189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p787 .nil))))) (by decide +kernel)
private theorem p190523519 : Nat.Prime 190523519 :=
  certified_prime (a:=7) (f:=[(2, 1), (131, 1), (727189, 1)]) (.cons p2 (.cons p131 (.cons p727189 .nil))) (by decide +kernel)
private theorem p381047039 : Nat.Prime 381047039 :=
  certified_prime (a:=7) (f:=[(2, 1), (190523519, 1)]) (.cons p2 (.cons p190523519 .nil)) (by decide +kernel)
private theorem p7620940781 : Nat.Prime 7620940781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (381047039, 1)]) (.cons p2 (.cons p5 (.cons p381047039 .nil))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p12263 : Nat.Prime 12263 :=
  certified_prime (a:=5) (f:=[(2, 1), (6131, 1)]) (.cons p2 (.cons p6131 .nil)) (by decide +kernel)
private theorem p294313 : Nat.Prime 294313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (12263, 1)]) (.cons p2 (.cons p3 (.cons p12263 .nil))) (by decide +kernel)
private theorem p7620940823 : Nat.Prime 7620940823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 2), (107, 1), (294313, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p294313 .nil)))) (by decide +kernel)
private theorem row21823 : Covered 21823 21824 :=
  one (certified_pair (j:=21823) (d:=21) p7620940781 p7620940823 (by decide +kernel))
private theorem p7621638047 : Nat.Prime 7621638047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (61, 1), (127, 1), (197, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p127 (.cons p197 (.cons p227 .nil)))))) (by decide +kernel)
private theorem p10433 : Nat.Prime 10433 :=
  certified_prime (a:=3) (f:=[(2, 6), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p16603 : Nat.Prime 16603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p2767 .nil))) (by decide +kernel)
private theorem p7621640357 : Nat.Prime 7621640357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (10433, 1), (16603, 1)]) (.cons p2 (.cons p11 (.cons p10433 (.cons p16603 .nil)))) (by decide +kernel)
private theorem row21824 : Covered 21824 21825 :=
  one (certified_pair (j:=21824) (d:=1155) p7621638047 p7621640357 (by decide +kernel))
private theorem p7622337439 : Nat.Prime 7622337439 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 3), (29, 1), (743, 1), (6551, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p743 (.cons p6551 .nil))))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p25801 : Nat.Prime 25801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p7622337829 : Nat.Prime 7622337829 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (3517, 1), (25801, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3517 (.cons p25801 .nil))))) (by decide +kernel)
private theorem row21825 : Covered 21825 21826 :=
  one (certified_pair (j:=21825) (d:=195) p7622337439 p7622337829 (by decide +kernel))
private theorem p131777 : Nat.Prime 131777 :=
  certified_prime (a:=3) (f:=[(2, 6), (29, 1), (71, 1)]) (.cons p2 (.cons p29 (.cons p71 .nil))) (by decide +kernel)
private theorem p7623035897 : Nat.Prime 7623035897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (1033, 1), (131777, 1)]) (.cons p2 (.cons p7 (.cons p1033 (.cons p131777 .nil)))) (by decide +kernel)
private theorem p106861 : Nat.Prime 106861 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p137 .nil))))) (by decide +kernel)
private theorem p3811518149 : Nat.Prime 3811518149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (241, 1), (106861, 1)]) (.cons p2 (.cons p37 (.cons p241 (.cons p106861 .nil)))) (by decide +kernel)
private theorem p7623036299 : Nat.Prime 7623036299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3811518149, 1)]) (.cons p2 (.cons p3811518149 .nil)) (by decide +kernel)
private theorem row21826 : Covered 21826 21827 :=
  one (certified_pair (j:=21826) (d:=201) p7623035897 p7623036299 (by decide +kernel))
private theorem p110881 : Nat.Prime 110881 :=
  certified_prime (a:=69) (f:=[(2, 5), (3, 2), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p3811867019 : Nat.Prime 3811867019 :=
  certified_prime (a:=2) (f:=[(2, 1), (17189, 1), (110881, 1)]) (.cons p2 (.cons p17189 (.cons p110881 .nil))) (by decide +kernel)
private theorem p7623734039 : Nat.Prime 7623734039 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3811867019, 1)]) (.cons p2 (.cons p3811867019 .nil)) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p386051 : Nat.Prime 386051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (1103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p7623735149 : Nat.Prime 7623735149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (4937, 1), (386051, 1)]) (.cons p2 (.cons p4937 (.cons p386051 .nil))) (by decide +kernel)
private theorem row21827 : Covered 21827 21828 :=
  one (certified_pair (j:=21827) (d:=555) p7623734039 p7623735149 (by decide +kernel))
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p154591 : Nat.Prime 154591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (5153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5153 .nil)))) (by decide +kernel)
private theorem p1545911 : Nat.Prime 1545911 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (154591, 1)]) (.cons p2 (.cons p5 (.cons p154591 .nil))) (by decide +kernel)
private theorem p7624433053 : Nat.Prime 7624433053 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (137, 1), (1545911, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p1545911 .nil)))) (by decide +kernel)
private theorem p12821 : Nat.Prime 12821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p641 .nil))) (by decide +kernel)
private theorem p25643 : Nat.Prime 25643 :=
  certified_prime (a:=2) (f:=[(2, 1), (12821, 1)]) (.cons p2 (.cons p12821 .nil)) (by decide +kernel)
private theorem p7624433191 : Nat.Prime 7624433191 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (17, 1), (53, 1), (25643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p53 (.cons p25643 .nil))))))) (by decide +kernel)
private theorem row21828 : Covered 21828 21829 :=
  one (certified_pair (j:=21828) (d:=69) p7624433053 p7624433191 (by decide +kernel))
private theorem p52952303 : Nat.Prime 52952303 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (73, 1), (1213, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p73 (.cons p1213 .nil))))) (by decide +kernel)
private theorem p1906282909 : Nat.Prime 1906282909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (52952303, 1)]) (.cons p2 (.cons p3 (.cons p52952303 .nil))) (by decide +kernel)
private theorem p7625131637 : Nat.Prime 7625131637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1906282909, 1)]) (.cons p2 (.cons p1906282909 .nil)) (by decide +kernel)
private theorem p18041 : Nat.Prime 18041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p36083 : Nat.Prime 36083 :=
  certified_prime (a:=2) (f:=[(2, 1), (18041, 1)]) (.cons p2 (.cons p18041 .nil)) (by decide +kernel)
private theorem p7625131727 : Nat.Prime 7625131727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (157, 1), (673, 1), (36083, 1)]) (.cons p2 (.cons p157 (.cons p673 (.cons p36083 .nil)))) (by decide +kernel)
private theorem row21829 : Covered 21829 21830 :=
  one (certified_pair (j:=21829) (d:=45) p7625131637 p7625131727 (by decide +kernel))
private theorem p20563 : Nat.Prime 20563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p149 .nil)))) (by decide +kernel)
private theorem p7625829677 : Nat.Prime 7625829677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (29, 1), (139, 1), (20563, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p139 (.cons p20563 .nil))))) (by decide +kernel)
private theorem p31513 : Nat.Prime 31513 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p7625830871 : Nat.Prime 7625830871 :=
  certified_prime_with_fuel (fuel:=33) (a:=21) (f:=[(2, 1), (5, 1), (7, 1), (3457, 1), (31513, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3457 (.cons p31513 .nil))))) (by decide +kernel)
private theorem row21830 : Covered 21830 21831 :=
  one (certified_pair (j:=21830) (d:=597) p7625829677 p7625830871 (by decide +kernel))
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p137519 : Nat.Prime 137519 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (2371, 1)]) (.cons p2 (.cons p29 (.cons p2371 .nil))) (by decide +kernel)
private theorem p7626528703 : Nat.Prime 7626528703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (13, 1), (79, 1), (137519, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 (.cons p137519 .nil))))) (by decide +kernel)
private theorem p7626529093 : Nat.Prime 7626529093 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (19, 1), (277, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p277 (.cons p1327 .nil))))))) (by decide +kernel)
private theorem row21831 : Covered 21831 21832 :=
  one (certified_pair (j:=21831) (d:=195) p7626528703 p7626529093 (by decide +kernel))
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p86673031 : Nat.Prime 86673031 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (337, 1), (8573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 (.cons p8573 .nil))))) (by decide +kernel)
private theorem p7627226729 : Nat.Prime 7627226729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (86673031, 1)]) (.cons p2 (.cons p11 (.cons p86673031 .nil))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p7075351 : Nat.Prime 7075351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 2), (1747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p7627228379 : Nat.Prime 7627228379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (7075351, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p7075351 .nil)))) (by decide +kernel)
private theorem row21832 : Covered 21832 21833 :=
  one (certified_pair (j:=21832) (d:=825) p7627226729 p7627228379 (by decide +kernel))
private theorem p16703 : Nat.Prime 16703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1193, 1)]) (.cons p2 (.cons p7 (.cons p1193 .nil))) (by decide +kernel)
private theorem p7627926041 : Nat.Prime 7627926041 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (5, 1), (7, 2), (233, 1), (16703, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p233 (.cons p16703 .nil))))) (by decide +kernel)
private theorem p1080749 : Nat.Prime 1080749 :=
  certified_prime (a:=2) (f:=[(2, 2), (271, 1), (997, 1)]) (.cons p2 (.cons p271 (.cons p997 .nil))) (by decide +kernel)
private theorem p7627926443 : Nat.Prime 7627926443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3529, 1), (1080749, 1)]) (.cons p2 (.cons p3529 (.cons p1080749 .nil))) (by decide +kernel)
private theorem row21833 : Covered 21833 21834 :=
  one (certified_pair (j:=21833) (d:=201) p7627926041 p7627926443 (by decide +kernel))
private theorem p4369201 : Nat.Prime 4369201 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 2), (11, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p331 .nil))))) (by decide +kernel)
private theorem p7628624947 : Nat.Prime 7628624947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (97, 1), (4369201, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p4369201 .nil)))) (by decide +kernel)
private theorem p7628624977 : Nat.Prime 7628624977 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 2), (73, 1), (157, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p157 (.cons p283 .nil)))))) (by decide +kernel)
private theorem row21834 : Covered 21834 21835 :=
  one (certified_pair (j:=21834) (d:=15) p7628624947 p7628624977 (by decide +kernel))
private theorem p1166563 : Nat.Prime 1166563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (19, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p379 .nil)))) (by decide +kernel)
private theorem p6999379 : Nat.Prime 6999379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1166563, 1)]) (.cons p2 (.cons p3 (.cons p1166563 .nil))) (by decide +kernel)
private theorem p7629323111 : Nat.Prime 7629323111 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (109, 1), (6999379, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p6999379 .nil)))) (by decide +kernel)
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p7629324317 : Nat.Prime 7629324317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (73, 1), (97, 1), (8689, 1)]) (.cons p2 (.cons p31 (.cons p73 (.cons p97 (.cons p8689 .nil))))) (by decide +kernel)
private theorem row21835 : Covered 21835 21836 :=
  one (certified_pair (j:=21835) (d:=603) p7629323111 p7629324317 (by decide +kernel))
private theorem p7630021757 : Nat.Prime 7630021757 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (7, 1), (173, 1), (1187, 1), (1327, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p1187 (.cons p1327 .nil))))) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p302971 : Nat.Prime 302971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (10099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10099 .nil)))) (by decide +kernel)
private theorem p4847537 : Nat.Prime 4847537 :=
  certified_prime (a:=3) (f:=[(2, 4), (302971, 1)]) (.cons p2 (.cons p302971 .nil)) (by decide +kernel)
private theorem p7630023239 : Nat.Prime 7630023239 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (787, 1), (4847537, 1)]) (.cons p2 (.cons p787 (.cons p4847537 .nil))) (by decide +kernel)
private theorem row21836 : Covered 21836 21837 :=
  one (certified_pair (j:=21836) (d:=741) p7630021757 p7630023239 (by decide +kernel))
private theorem p9420643 : Nat.Prime 9420643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (11, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p971 .nil))))) (by decide +kernel)
private theorem p7630720831 : Nat.Prime 7630720831 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (9420643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9420643 .nil)))) (by decide +kernel)
private theorem p7630721797 : Nat.Prime 7630721797 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (31, 1), (659, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p659 (.cons p1831 .nil)))))) (by decide +kernel)
private theorem row21837 : Covered 21837 21838 :=
  one (certified_pair (j:=21837) (d:=483) p7630720831 p7630721797 (by decide +kernel))
private theorem p7631420123 : Nat.Prime 7631420123 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 2), (29, 1), (307, 1), (1483, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p307 (.cons p1483 .nil))))) (by decide +kernel)
private theorem p25153 : Nat.Prime 25153 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p7631420201 : Nat.Prime 7631420201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (37, 1), (41, 1), (25153, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p41 (.cons p25153 .nil))))) (by decide +kernel)
private theorem row21838 : Covered 21838 21839 :=
  one (certified_pair (j:=21838) (d:=39) p7631420123 p7631420201 (by decide +kernel))
private theorem p95401483 : Nat.Prime 95401483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (331, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p331 (.cons p397 .nil))))) (by decide +kernel)
private theorem p381605933 : Nat.Prime 381605933 :=
  certified_prime (a:=2) (f:=[(2, 2), (95401483, 1)]) (.cons p2 (.cons p95401483 .nil)) (by decide +kernel)
private theorem p7632118661 : Nat.Prime 7632118661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (381605933, 1)]) (.cons p2 (.cons p5 (.cons p381605933 .nil))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p25611139 : Nat.Prime 25611139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (181, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p7632119423 : Nat.Prime 7632119423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (149, 1), (25611139, 1)]) (.cons p2 (.cons p149 (.cons p25611139 .nil))) (by decide +kernel)
private theorem row21839 : Covered 21839 21840 :=
  one (certified_pair (j:=21839) (d:=381) p7632118661 p7632119423 (by decide +kernel))
private theorem p2120227 : Nat.Prime 2120227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (97, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p3643 .nil)))) (by decide +kernel)
private theorem p7632817201 : Nat.Prime 7632817201 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 4), (3, 2), (5, 2), (2120227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2120227 .nil)))) (by decide +kernel)
private theorem p27066733 : Nat.Prime 27066733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 2), (2663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p2663 .nil))))) (by decide +kernel)
private theorem p7632818707 : Nat.Prime 7632818707 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (27066733, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p27066733 .nil)))) (by decide +kernel)
private theorem row21840 : Covered 21840 21841 :=
  one (certified_pair (j:=21840) (d:=753) p7632817201 p7632818707 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p503929 : Nat.Prime 503929 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (2333, 1)]) (.cons p2 (.cons p3 (.cons p2333 .nil))) (by decide +kernel)
private theorem p7633516493 : Nat.Prime 7633516493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (541, 1), (503929, 1)]) (.cons p2 (.cons p7 (.cons p541 (.cons p503929 .nil)))) (by decide +kernel)
private theorem p28297 : Nat.Prime 28297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p113189 : Nat.Prime 113189 :=
  certified_prime (a:=2) (f:=[(2, 2), (28297, 1)]) (.cons p2 (.cons p28297 .nil)) (by decide +kernel)
private theorem p226379 : Nat.Prime 226379 :=
  certified_prime (a:=2) (f:=[(2, 1), (113189, 1)]) (.cons p2 (.cons p113189 .nil)) (by decide +kernel)
private theorem p452759 : Nat.Prime 452759 :=
  certified_prime (a:=13) (f:=[(2, 1), (226379, 1)]) (.cons p2 (.cons p226379 .nil)) (by decide +kernel)
private theorem p13582771 : Nat.Prime 13582771 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (452759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p452759 .nil)))) (by decide +kernel)
private theorem p7633517303 : Nat.Prime 7633517303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (281, 1), (13582771, 1)]) (.cons p2 (.cons p281 (.cons p13582771 .nil))) (by decide +kernel)
private theorem row21841 : Covered 21841 21842 :=
  one (certified_pair (j:=21841) (d:=405) p7633516493 p7633517303 (by decide +kernel))
private theorem p901963 : Nat.Prime 901963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (16703, 1)]) (.cons p2 (.cons p3 (.cons p16703 .nil))) (by decide +kernel)
private theorem p41490299 : Nat.Prime 41490299 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (901963, 1)]) (.cons p2 (.cons p23 (.cons p901963 .nil))) (by decide +kernel)
private theorem p3817107509 : Nat.Prime 3817107509 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (41490299, 1)]) (.cons p2 (.cons p23 (.cons p41490299 .nil))) (by decide +kernel)
private theorem p7634215019 : Nat.Prime 7634215019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3817107509, 1)]) (.cons p2 (.cons p3817107509 .nil)) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p155167 : Nat.Prime 155167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (2351, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2351 .nil)))) (by decide +kernel)
private theorem p23275051 : Nat.Prime 23275051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (155167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p155167 .nil)))) (by decide +kernel)
private theorem p7634216729 : Nat.Prime 7634216729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (41, 1), (23275051, 1)]) (.cons p2 (.cons p41 (.cons p23275051 .nil))) (by decide +kernel)
private theorem row21842 : Covered 21842 21843 :=
  one (certified_pair (j:=21842) (d:=855) p7634215019 p7634216729 (by decide +kernel))
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p60661 : Nat.Prime 60661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p7634914783 : Nat.Prime 7634914783 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1907, 1), (60661, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1907 (.cons p60661 .nil))))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p13327 : Nat.Prime 13327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p53309 : Nat.Prime 53309 :=
  certified_prime (a:=2) (f:=[(2, 2), (13327, 1)]) (.cons p2 (.cons p13327 .nil)) (by decide +kernel)
private theorem p7634914981 : Nat.Prime 7634914981 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (31, 1), (53309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p53309 .nil))))))) (by decide +kernel)
private theorem row21843 : Covered 21843 21844 :=
  one (certified_pair (j:=21843) (d:=99) p7634914783 p7634914981 (by decide +kernel))
private theorem p5384777 : Nat.Prime 5384777 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (16417, 1)]) (.cons p2 (.cons p41 (.cons p16417 .nil))) (by decide +kernel)
private theorem p7635613787 : Nat.Prime 7635613787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (709, 1), (5384777, 1)]) (.cons p2 (.cons p709 (.cons p5384777 .nil))) (by decide +kernel)
private theorem p422137 : Nat.Prime 422137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p7635614057 : Nat.Prime 7635614057 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (7, 1), (17, 1), (19, 1), (422137, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p422137 .nil))))) (by decide +kernel)
private theorem row21844 : Covered 21844 21845 :=
  one (certified_pair (j:=21844) (d:=135) p7635613787 p7635614057 (by decide +kernel))
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p128939 : Nat.Prime 128939 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (2803, 1)]) (.cons p2 (.cons p23 (.cons p2803 .nil))) (by decide +kernel)
private theorem p257879 : Nat.Prime 257879 :=
  certified_prime (a:=13) (f:=[(2, 1), (128939, 1)]) (.cons p2 (.cons p128939 .nil)) (by decide +kernel)
private theorem p7636312949 : Nat.Prime 7636312949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (673, 1), (257879, 1)]) (.cons p2 (.cons p11 (.cons p673 (.cons p257879 .nil)))) (by decide +kernel)
private theorem p45181 : Nat.Prime 45181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 .nil)))) (by decide +kernel)
private theorem p6686789 : Nat.Prime 6686789 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (45181, 1)]) (.cons p2 (.cons p37 (.cons p45181 .nil))) (by decide +kernel)
private theorem p7636313039 : Nat.Prime 7636313039 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (571, 1), (6686789, 1)]) (.cons p2 (.cons p571 (.cons p6686789 .nil))) (by decide +kernel)
private theorem row21845 : Covered 21845 21846 :=
  one (certified_pair (j:=21845) (d:=45) p7636312949 p7636313039 (by decide +kernel))
private theorem p13151 : Nat.Prime 13151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p499739 : Nat.Prime 499739 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (13151, 1)]) (.cons p2 (.cons p19 (.cons p13151 .nil))) (by decide +kernel)
private theorem p7637011399 : Nat.Prime 7637011399 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (283, 1), (499739, 1)]) (.cons p2 (.cons p3 (.cons p283 (.cons p499739 .nil)))) (by decide +kernel)
private theorem p7637012797 : Nat.Prime 7637012797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (599, 1), (21683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p599 (.cons p21683 .nil))))) (by decide +kernel)
private theorem row21846 : Covered 21846 21847 :=
  one (certified_pair (j:=21846) (d:=699) p7637011399 p7637012797 (by decide +kernel))
private theorem p205957 : Nat.Prime 205957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p7637709389 : Nat.Prime 7637709389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (127, 1), (205957, 1)]) (.cons p2 (.cons p73 (.cons p127 (.cons p205957 .nil)))) (by decide +kernel)
private theorem p46687 : Nat.Prime 46687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p251 .nil)))) (by decide +kernel)
private theorem p7637713079 : Nat.Prime 7637713079 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (157, 1), (521, 1), (46687, 1)]) (.cons p2 (.cons p157 (.cons p521 (.cons p46687 .nil)))) (by decide +kernel)
private theorem row21847 : Covered 21847 21848 :=
  one (certified_pair (j:=21847) (d:=1845) p7637709389 p7637713079 (by decide +kernel))
private theorem p6949 : Nat.Prime 6949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p7638410291 : Nat.Prime 7638410291 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (383, 1), (6949, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p383 (.cons p6949 .nil)))))) (by decide +kernel)
private theorem p1555051 : Nat.Prime 1555051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1481 .nil))))) (by decide +kernel)
private theorem p7638410513 : Nat.Prime 7638410513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (307, 1), (1555051, 1)]) (.cons p2 (.cons p307 (.cons p1555051 .nil))) (by decide +kernel)
private theorem row21848 : Covered 21848 21849 :=
  one (certified_pair (j:=21848) (d:=111) p7638410291 p7638410513 (by decide +kernel))
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7639109437 : Nat.Prime 7639109437 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (127, 1), (157, 1), (4561, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p127 (.cons p157 (.cons p4561 .nil)))))) (by decide +kernel)
private theorem p140249 : Nat.Prime 140249 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (373, 1)]) (.cons p2 (.cons p47 (.cons p373 .nil))) (by decide +kernel)
private theorem p280499 : Nat.Prime 280499 :=
  certified_prime (a:=2) (f:=[(2, 1), (140249, 1)]) (.cons p2 (.cons p140249 .nil)) (by decide +kernel)
private theorem p7639109767 : Nat.Prime 7639109767 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (89, 1), (280499, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89 (.cons p280499 .nil))))) (by decide +kernel)
private theorem row21849 : Covered 21849 21850 :=
  one (certified_pair (j:=21849) (d:=165) p7639109437 p7639109767 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p17363201 : Nat.Prime 17363201 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 2), (2713, 1)]) (.cons p2 (.cons p5 (.cons p2713 .nil))) (by decide +kernel)
private theorem p7639808441 : Nat.Prime 7639808441 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (5, 1), (11, 1), (17363201, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17363201 .nil)))) (by decide +kernel)
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p16187 : Nat.Prime 16187 :=
  certified_prime (a:=2) (f:=[(2, 1), (8093, 1)]) (.cons p2 (.cons p8093 .nil)) (by decide +kernel)
private theorem p129497 : Nat.Prime 129497 :=
  certified_prime (a:=3) (f:=[(2, 3), (16187, 1)]) (.cons p2 (.cons p16187 .nil)) (by decide +kernel)
private theorem p1812959 : Nat.Prime 1812959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (129497, 1)]) (.cons p2 (.cons p7 (.cons p129497 .nil))) (by decide +kernel)
private theorem p7639809227 : Nat.Prime 7639809227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (43, 1), (1812959, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p1812959 .nil)))) (by decide +kernel)
private theorem row21850 : Covered 21850 21851 :=
  one (certified_pair (j:=21850) (d:=393) p7639808441 p7639809227 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p753799 : Nat.Prime 753799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (73, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p21106373 : Nat.Prime 21106373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (753799, 1)]) (.cons p2 (.cons p7 (.cons p753799 .nil))) (by decide +kernel)
private theorem p7640507027 : Nat.Prime 7640507027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (181, 1), (21106373, 1)]) (.cons p2 (.cons p181 (.cons p21106373 .nil))) (by decide +kernel)
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p179321 : Nat.Prime 179321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (4483, 1)]) (.cons p2 (.cons p5 (.cons p4483 .nil))) (by decide +kernel)
private theorem p7640509169 : Nat.Prime 7640509169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (2663, 1), (179321, 1)]) (.cons p2 (.cons p2663 (.cons p179321 .nil))) (by decide +kernel)
private theorem row21851 : Covered 21851 21852 :=
  one (certified_pair (j:=21851) (d:=1071) p7640507027 p7640509169 (by decide +kernel))
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p9319 : Nat.Prime 9319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p7641207241 : Nat.Prime 7641207241 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (6833, 1), (9319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6833 (.cons p9319 .nil))))) (by decide +kernel)
private theorem p5521 : Nat.Prime 5521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7641207547 : Nat.Prime 7641207547 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (1063, 1), (5521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p1063 (.cons p5521 .nil)))))) (by decide +kernel)
private theorem row21852 : Covered 21852 21853 :=
  one (certified_pair (j:=21852) (d:=153) p7641207241 p7641207547 (by decide +kernel))
private theorem p16823 : Nat.Prime 16823 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (647, 1)]) (.cons p2 (.cons p13 (.cons p647 .nil))) (by decide +kernel)
private theorem p33647 : Nat.Prime 33647 :=
  certified_prime (a:=5) (f:=[(2, 1), (16823, 1)]) (.cons p2 (.cons p16823 .nil)) (by decide +kernel)
private theorem p7641906641 : Nat.Prime 7641906641 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (17, 1), (167, 1), (33647, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p167 (.cons p33647 .nil))))) (by decide +kernel)
private theorem p1736797 : Nat.Prime 1736797 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (101, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p3820953401 : Nat.Prime 3820953401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (11, 1), (1736797, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1736797 .nil)))) (by decide +kernel)
private theorem p7641906803 : Nat.Prime 7641906803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3820953401, 1)]) (.cons p2 (.cons p3820953401 .nil)) (by decide +kernel)
private theorem row21853 : Covered 21853 21854 :=
  one (certified_pair (j:=21853) (d:=81) p7641906641 p7641906803 (by decide +kernel))
private theorem p132721 : Nat.Prime 132721 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p79 .nil))))) (by decide +kernel)
private theorem p955325759 : Nat.Prime 955325759 :=
  certified_prime (a:=11) (f:=[(2, 1), (59, 1), (61, 1), (132721, 1)]) (.cons p2 (.cons p59 (.cons p61 (.cons p132721 .nil)))) (by decide +kernel)
private theorem p7642606073 : Nat.Prime 7642606073 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (955325759, 1)]) (.cons p2 (.cons p955325759 .nil)) (by decide +kernel)
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p260573 : Nat.Prime 260573 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (5011, 1)]) (.cons p2 (.cons p13 (.cons p5011 .nil))) (by decide +kernel)
private theorem p7642606091 : Nat.Prime 7642606091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (419, 1), (260573, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p419 (.cons p260573 .nil))))) (by decide +kernel)
private theorem row21854 : Covered 21854 21855 :=
  one (certified_pair (j:=21854) (d:=9) p7642606073 p7642606091 (by decide +kernel))
private theorem p25117 : Nat.Prime 25117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p5375039 : Nat.Prime 5375039 :=
  certified_prime (a:=13) (f:=[(2, 1), (107, 1), (25117, 1)]) (.cons p2 (.cons p107 (.cons p25117 .nil))) (by decide +kernel)
private theorem p7643305459 : Nat.Prime 7643305459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (79, 1), (5375039, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p5375039 .nil)))) (by decide +kernel)
private theorem p47293 : Nat.Prime 47293 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p563 .nil)))) (by decide +kernel)
private theorem p7643305489 : Nat.Prime 7643305489 :=
  certified_prime_with_fuel (fuel:=33) (a:=33) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (37, 1), (47293, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p37 (.cons p47293 .nil)))))) (by decide +kernel)
private theorem row21855 : Covered 21855 21856 :=
  one (certified_pair (j:=21855) (d:=15) p7643305459 p7643305489 (by decide +kernel))
private theorem p10729 : Nat.Prime 10729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p18749 : Nat.Prime 18749 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (109, 1)]) (.cons p2 (.cons p43 (.cons p109 .nil))) (by decide +kernel)
private theorem p7644004799 : Nat.Prime 7644004799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (19, 1), (10729, 1), (18749, 1)]) (.cons p2 (.cons p19 (.cons p10729 (.cons p18749 .nil)))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p1017031 : Nat.Prime 1017031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p7644004997 : Nat.Prime 7644004997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1879, 1), (1017031, 1)]) (.cons p2 (.cons p1879 (.cons p1017031 .nil))) (by decide +kernel)
private theorem row21856 : Covered 21856 21857 :=
  one (certified_pair (j:=21856) (d:=99) p7644004799 p7644004997 (by decide +kernel))
private theorem p2021339 : Nat.Prime 2021339 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (139, 1), (661, 1)]) (.cons p2 (.cons p11 (.cons p139 (.cons p661 .nil)))) (by decide +kernel)
private theorem p7644704099 : Nat.Prime 7644704099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (61, 1), (2021339, 1)]) (.cons p2 (.cons p31 (.cons p61 (.cons p2021339 .nil)))) (by decide +kernel)
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p31151 : Nat.Prime 31151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p7644704609 : Nat.Prime 7644704609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7669, 1), (31151, 1)]) (.cons p2 (.cons p7669 (.cons p31151 .nil))) (by decide +kernel)
private theorem row21857 : Covered 21857 21858 :=
  one (certified_pair (j:=21857) (d:=255) p7644704099 p7644704609 (by decide +kernel))
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p183713 : Nat.Prime 183713 :=
  certified_prime (a:=3) (f:=[(2, 5), (5741, 1)]) (.cons p2 (.cons p5741 .nil)) (by decide +kernel)
private theorem p2204557 : Nat.Prime 2204557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (183713, 1)]) (.cons p2 (.cons p3 (.cons p183713 .nil))) (by decide +kernel)
private theorem p7645403677 : Nat.Prime 7645403677 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (17, 2), (2204557, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2204557 .nil)))) (by decide +kernel)
private theorem p437881 : Nat.Prime 437881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p89 .nil))))) (by decide +kernel)
private theorem p4378811 : Nat.Prime 4378811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (437881, 1)]) (.cons p2 (.cons p5 (.cons p437881 .nil))) (by decide +kernel)
private theorem p7645404007 : Nat.Prime 7645404007 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (97, 1), (4378811, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p4378811 .nil)))) (by decide +kernel)
private theorem row21858 : Covered 21858 21859 :=
  one (certified_pair (j:=21858) (d:=165) p7645403677 p7645404007 (by decide +kernel))
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p19843 : Nat.Prime 19843 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (3307, 1)]) (.cons p2 (.cons p3 (.cons p3307 .nil))) (by decide +kernel)
private theorem p7646103191 : Nat.Prime 7646103191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (113, 1), (19843, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p113 (.cons p19843 .nil)))))) (by decide +kernel)
private theorem p407401 : Nat.Prime 407401 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p97 .nil))))) (by decide +kernel)
private theorem p4888813 : Nat.Prime 4888813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (407401, 1)]) (.cons p2 (.cons p3 (.cons p407401 .nil))) (by decide +kernel)
private theorem p7646103533 : Nat.Prime 7646103533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (23, 1), (4888813, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p4888813 .nil)))) (by decide +kernel)
private theorem row21859 : Covered 21859 21860 :=
  one (certified_pair (j:=21859) (d:=171) p7646103191 p7646103533 (by decide +kernel))
private theorem p6481 : Nat.Prime 6481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7646802281 : Nat.Prime 7646802281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (2269, 1), (6481, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2269 (.cons p6481 .nil))))) (by decide +kernel)
private theorem p1700801 : Nat.Prime 1700801 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (1063, 1)]) (.cons p2 (.cons p5 (.cons p1063 .nil))) (by decide +kernel)
private theorem p3401603 : Nat.Prime 3401603 :=
  certified_prime (a:=2) (f:=[(2, 1), (1700801, 1)]) (.cons p2 (.cons p1700801 .nil)) (by decide +kernel)
private theorem p3823401773 : Nat.Prime 3823401773 :=
  certified_prime (a:=2) (f:=[(2, 2), (281, 1), (3401603, 1)]) (.cons p2 (.cons p281 (.cons p3401603 .nil))) (by decide +kernel)
private theorem p7646803547 : Nat.Prime 7646803547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3823401773, 1)]) (.cons p2 (.cons p3823401773 .nil)) (by decide +kernel)
private theorem row21860 : Covered 21860 21861 :=
  one (certified_pair (j:=21860) (d:=633) p7646802281 p7646803547 (by decide +kernel))
private theorem p43951163 : Nat.Prime 43951163 :=
  certified_prime (a:=2) (f:=[(2, 1), (2833, 1), (7757, 1)]) (.cons p2 (.cons p2833 (.cons p7757 .nil))) (by decide +kernel)
private theorem p7647502363 : Nat.Prime 7647502363 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (43951163, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43951163 .nil)))) (by decide +kernel)
private theorem p7647502633 : Nat.Prime 7647502633 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (17, 1), (229, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p229 (.cons p1063 .nil))))))) (by decide +kernel)
private theorem row21861 : Covered 21861 21862 :=
  one (certified_pair (j:=21861) (d:=135) p7647502363 p7647502633 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p166265263 : Nat.Prime 166265263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (113, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p113 (.cons p1901 .nil))))) (by decide +kernel)
private theorem p7648202099 : Nat.Prime 7648202099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (166265263, 1)]) (.cons p2 (.cons p23 (.cons p166265263 .nil))) (by decide +kernel)
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p7648202129 : Nat.Prime 7648202129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (109, 1), (127, 1), (4933, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p127 (.cons p4933 .nil))))) (by decide +kernel)
private theorem row21862 : Covered 21862 21863 :=
  one (certified_pair (j:=21862) (d:=15) p7648202099 p7648202129 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1912225429 : Nat.Prime 1912225429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (23, 1), (251, 1), (3067, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p251 (.cons p3067 .nil))))) (by decide +kernel)
private theorem p7648901717 : Nat.Prime 7648901717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1912225429, 1)]) (.cons p2 (.cons p1912225429 .nil)) (by decide +kernel)
private theorem p7648901807 : Nat.Prime 7648901807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 2), (53, 1), (181, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p53 (.cons p181 (.cons p337 .nil)))))) (by decide +kernel)
private theorem row21863 : Covered 21863 21864 :=
  one (certified_pair (j:=21863) (d:=45) p7648901717 p7648901807 (by decide +kernel))
private theorem p23623 : Nat.Prime 23623 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127 .nil)))) (by decide +kernel)
private theorem p4960831 : Nat.Prime 4960831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23623, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23623 .nil))))) (by decide +kernel)
private theorem p7649601403 : Nat.Prime 7649601403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (257, 1), (4960831, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p4960831 .nil)))) (by decide +kernel)
private theorem p21248893 : Nat.Prime 21248893 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 7), (7, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p347 .nil)))) (by decide +kernel)
private theorem p7649601481 : Nat.Prime 7649601481 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (21248893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21248893 .nil)))) (by decide +kernel)
private theorem row21864 : Covered 21864 21865 :=
  one (certified_pair (j:=21864) (d:=39) p7649601403 p7649601481 (by decide +kernel))
private theorem p33013 : Nat.Prime 33013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p7650300569 : Nat.Prime 7650300569 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (83, 1), (349, 1), (33013, 1)]) (.cons p2 (.cons p83 (.cons p349 (.cons p33013 .nil)))) (by decide +kernel)
private theorem p9173 : Nat.Prime 9173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2293, 1)]) (.cons p2 (.cons p2293 .nil)) (by decide +kernel)
private theorem p458651 : Nat.Prime 458651 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (9173, 1)]) (.cons p2 (.cons p5 (.cons p9173 .nil))) (by decide +kernel)
private theorem p2751907 : Nat.Prime 2751907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (458651, 1)]) (.cons p2 (.cons p3 (.cons p458651 .nil))) (by decide +kernel)
private theorem p27519071 : Nat.Prime 27519071 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2751907, 1)]) (.cons p2 (.cons p5 (.cons p2751907 .nil))) (by decide +kernel)
private theorem p7650301739 : Nat.Prime 7650301739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (139, 1), (27519071, 1)]) (.cons p2 (.cons p139 (.cons p27519071 .nil))) (by decide +kernel)
private theorem row21865 : Covered 21865 21866 :=
  one (certified_pair (j:=21865) (d:=585) p7650300569 p7650301739 (by decide +kernel))
private theorem p8635441 : Nat.Prime 8635441 :=
  certified_prime (a:=28) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (3271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3271 .nil))))) (by decide +kernel)
private theorem p7651000727 : Nat.Prime 7651000727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (443, 1), (8635441, 1)]) (.cons p2 (.cons p443 (.cons p8635441 .nil))) (by decide +kernel)
private theorem p10663 : Nat.Prime 10663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p1912750267 : Nat.Prime 1912750267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (4271, 1), (10663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4271 (.cons p10663 .nil))))) (by decide +kernel)
private theorem p7651001069 : Nat.Prime 7651001069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1912750267, 1)]) (.cons p2 (.cons p1912750267 .nil)) (by decide +kernel)
private theorem row21866 : Covered 21866 21867 :=
  one (certified_pair (j:=21866) (d:=171) p7651000727 p7651001069 (by decide +kernel))
private theorem p10139 : Nat.Prime 10139 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (137, 1)]) (.cons p2 (.cons p37 (.cons p137 .nil))) (by decide +kernel)
private theorem p7651700521 : Nat.Prime 7651700521 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (331, 1), (10139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p331 (.cons p10139 .nil)))))) (by decide +kernel)
private theorem p26713 : Nat.Prime 26713 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p267131 : Nat.Prime 267131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (26713, 1)]) (.cons p2 (.cons p5 (.cons p26713 .nil))) (by decide +kernel)
private theorem p16562123 : Nat.Prime 16562123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (267131, 1)]) (.cons p2 (.cons p31 (.cons p267131 .nil))) (by decide +kernel)
private theorem p7651700827 : Nat.Prime 7651700827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (16562123, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p16562123 .nil))))) (by decide +kernel)
private theorem row21867 : Covered 21867 21868 :=
  one (certified_pair (j:=21867) (d:=153) p7651700521 p7651700827 (by decide +kernel))
private theorem p129491 : Nat.Prime 129491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p563 .nil)))) (by decide +kernel)
private theorem p7652400137 : Nat.Prime 7652400137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (83, 1), (89, 1), (129491, 1)]) (.cons p2 (.cons p83 (.cons p89 (.cons p129491 .nil)))) (by decide +kernel)
private theorem p2345923 : Nat.Prime 2345923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 6), (1609, 1)]) (.cons p2 (.cons p3 (.cons p1609 .nil))) (by decide +kernel)
private theorem p7652400827 : Nat.Prime 7652400827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (233, 1), (2345923, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p2345923 .nil)))) (by decide +kernel)
private theorem row21868 : Covered 21868 21869 :=
  one (certified_pair (j:=21868) (d:=345) p7652400137 p7652400827 (by decide +kernel))
private theorem p21141161 : Nat.Prime 21141161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (727, 2)]) (.cons p2 (.cons p5 (.cons p727 .nil))) (by decide +kernel)
private theorem p7653100283 : Nat.Prime 7653100283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (181, 1), (21141161, 1)]) (.cons p2 (.cons p181 (.cons p21141161 .nil))) (by decide +kernel)
private theorem p3609953 : Nat.Prime 3609953 :=
  certified_prime (a:=3) (f:=[(2, 5), (97, 1), (1163, 1)]) (.cons p2 (.cons p97 (.cons p1163 .nil))) (by decide +kernel)
private theorem p7653100361 : Nat.Prime 7653100361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (53, 1), (3609953, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p3609953 .nil)))) (by decide +kernel)
private theorem row21869 : Covered 21869 21870 :=
  one (certified_pair (j:=21869) (d:=39) p7653100283 p7653100361 (by decide +kernel))
private theorem p27967 : Nat.Prime 27967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p79 .nil)))) (by decide +kernel)
private theorem p503407 : Nat.Prime 503407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (27967, 1)]) (.cons p2 (.cons p3 (.cons p27967 .nil))) (by decide +kernel)
private theorem p7653800029 : Nat.Prime 7653800029 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (181, 1), (503407, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p503407 .nil))))) (by decide +kernel)
private theorem p15329 : Nat.Prime 15329 :=
  certified_prime (a:=3) (f:=[(2, 5), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p27739 : Nat.Prime 27739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7653800359 : Nat.Prime 7653800359 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (15329, 1), (27739, 1)]) (.cons p2 (.cons p3 (.cons p15329 (.cons p27739 .nil)))) (by decide +kernel)
private theorem row21870 : Covered 21870 21871 :=
  one (certified_pair (j:=21870) (d:=165) p7653800029 p7653800359 (by decide +kernel))
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p49463 : Nat.Prime 49463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3533, 1)]) (.cons p2 (.cons p7 (.cons p3533 .nil))) (by decide +kernel)
private theorem p9200119 : Nat.Prime 9200119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (49463, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p49463 .nil)))) (by decide +kernel)
private theorem p7654499009 : Nat.Prime 7654499009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (13, 1), (9200119, 1)]) (.cons p2 (.cons p13 (.cons p9200119 .nil))) (by decide +kernel)
private theorem p373463 : Nat.Prime 373463 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (47, 1), (137, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p137 .nil)))) (by decide +kernel)
private theorem p2240779 : Nat.Prime 2240779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (373463, 1)]) (.cons p2 (.cons p3 (.cons p373463 .nil))) (by decide +kernel)
private theorem p62741813 : Nat.Prime 62741813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2240779, 1)]) (.cons p2 (.cons p7 (.cons p2240779 .nil))) (by decide +kernel)
private theorem p7654501187 : Nat.Prime 7654501187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (62741813, 1)]) (.cons p2 (.cons p61 (.cons p62741813 .nil))) (by decide +kernel)
private theorem row21871 : Covered 21871 21872 :=
  one (certified_pair (j:=21871) (d:=1089) p7654499009 p7654501187 (by decide +kernel))
private theorem p41604337 : Nat.Prime 41604337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (311, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p929 .nil)))) (by decide +kernel)
private theorem p7655198009 : Nat.Prime 7655198009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (41604337, 1)]) (.cons p2 (.cons p23 (.cons p41604337 .nil))) (by decide +kernel)
private theorem p22871 : Nat.Prime 22871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2287, 1)]) (.cons p2 (.cons p5 (.cons p2287 .nil))) (by decide +kernel)
private theorem p1966907 : Nat.Prime 1966907 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (22871, 1)]) (.cons p2 (.cons p43 (.cons p22871 .nil))) (by decide +kernel)
private theorem p546800147 : Nat.Prime 546800147 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (1966907, 1)]) (.cons p2 (.cons p139 (.cons p1966907 .nil))) (by decide +kernel)
private theorem p7655202059 : Nat.Prime 7655202059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (546800147, 1)]) (.cons p2 (.cons p7 (.cons p546800147 .nil))) (by decide +kernel)
private theorem row21872 : Covered 21872 21873 :=
  one (certified_pair (j:=21872) (d:=2025) p7655198009 p7655202059 (by decide +kernel))
private theorem p1357429 : Nat.Prime 1357429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p89 .nil))))) (by decide +kernel)
private theorem p127598327 : Nat.Prime 127598327 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (1357429, 1)]) (.cons p2 (.cons p47 (.cons p1357429 .nil))) (by decide +kernel)
private theorem p7655899621 : Nat.Prime 7655899621 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (127598327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127598327 .nil)))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p7655900383 : Nat.Prime 7655900383 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (23, 1), (163, 1), (2909, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p163 (.cons p2909 .nil)))))) (by decide +kernel)
private theorem row21873 : Covered 21873 21874 :=
  one (certified_pair (j:=21873) (d:=381) p7655899621 p7655900383 (by decide +kernel))
private theorem p54421 : Nat.Prime 54421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p907 .nil)))) (by decide +kernel)
private theorem p7656599333 : Nat.Prime 7656599333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (2069, 1), (54421, 1)]) (.cons p2 (.cons p17 (.cons p2069 (.cons p54421 .nil)))) (by decide +kernel)
private theorem p402767 : Nat.Prime 402767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (2213, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2213 .nil)))) (by decide +kernel)
private theorem p7656600671 : Nat.Prime 7656600671 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (1901, 1), (402767, 1)]) (.cons p2 (.cons p5 (.cons p1901 (.cons p402767 .nil)))) (by decide +kernel)
private theorem row21874 : Covered 21874 21875 :=
  one (certified_pair (j:=21874) (d:=669) p7656599333 p7656600671 (by decide +kernel))
private theorem p30403 : Nat.Prime 30403 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p7657299581 : Nat.Prime 7657299581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (257, 1), (30403, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p257 (.cons p30403 .nil))))) (by decide +kernel)
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5899307 : Nat.Prime 5899307 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (3541, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p3541 .nil)))) (by decide +kernel)
private theorem p7657300487 : Nat.Prime 7657300487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (59, 1), (5899307, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p5899307 .nil)))) (by decide +kernel)
private theorem row21875 : Covered 21875 21876 :=
  one (certified_pair (j:=21875) (d:=453) p7657299581 p7657300487 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p7658000059 : Nat.Prime 7658000059 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (107, 1), (3307, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p3307 (.cons p3607 .nil))))) (by decide +kernel)
private theorem p106361113 : Nat.Prime 106361113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (17, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 (.cons p1823 .nil)))))) (by decide +kernel)
private theorem p7658000137 : Nat.Prime 7658000137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (106361113, 1)]) (.cons p2 (.cons p3 (.cons p106361113 .nil))) (by decide +kernel)
private theorem row21876 : Covered 21876 21877 :=
  one (certified_pair (j:=21876) (d:=39) p7658000059 p7658000137 (by decide +kernel))
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p25183 : Nat.Prime 25183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p251831 : Nat.Prime 251831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (25183, 1)]) (.cons p2 (.cons p5 (.cons p25183 .nil))) (by decide +kernel)
private theorem p503663 : Nat.Prime 503663 :=
  certified_prime (a:=5) (f:=[(2, 1), (251831, 1)]) (.cons p2 (.cons p251831 .nil)) (by decide +kernel)
private theorem p7658699579 : Nat.Prime 7658699579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7603, 1), (503663, 1)]) (.cons p2 (.cons p7603 (.cons p503663 .nil))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p7911881 : Nat.Prime 7911881 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (139, 1), (1423, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p1423 .nil)))) (by decide +kernel)
private theorem p7658700809 : Nat.Prime 7658700809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 2), (7911881, 1)]) (.cons p2 (.cons p11 (.cons p7911881 .nil))) (by decide +kernel)
private theorem row21877 : Covered 21877 21878 :=
  one (certified_pair (j:=21877) (d:=615) p7658699579 p7658700809 (by decide +kernel))
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p872369 : Nat.Prime 872369 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (7789, 1)]) (.cons p2 (.cons p7 (.cons p7789 .nil))) (by decide +kernel)
private theorem p7659399821 : Nat.Prime 7659399821 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (5, 1), (439, 1), (872369, 1)]) (.cons p2 (.cons p5 (.cons p439 (.cons p872369 .nil)))) (by decide +kernel)
private theorem p28901 : Nat.Prime 28901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 2)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p132511 : Nat.Prime 132511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p631 .nil))))) (by decide +kernel)
private theorem p7659400823 : Nat.Prime 7659400823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (28901, 1), (132511, 1)]) (.cons p2 (.cons p28901 (.cons p132511 .nil))) (by decide +kernel)
private theorem row21878 : Covered 21878 21879 :=
  one (certified_pair (j:=21878) (d:=501) p7659399821 p7659400823 (by decide +kernel))
private theorem p38567 : Nat.Prime 38567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1753, 1)]) (.cons p2 (.cons p11 (.cons p1753 .nil))) (by decide +kernel)
private theorem p7660100407 : Nat.Prime 7660100407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (4729, 1), (38567, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4729 (.cons p38567 .nil))))) (by decide +kernel)
private theorem p155201 : Nat.Prime 155201 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p7660100557 : Nat.Prime 7660100557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (457, 1), (155201, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p155201 .nil)))) (by decide +kernel)
private theorem row21879 : Covered 21879 21880 :=
  one (certified_pair (j:=21879) (d:=75) p7660100407 p7660100557 (by decide +kernel))
private theorem p273600001 : Nat.Prime 273600001 :=
  certified_prime (a:=23) (f:=[(2, 9), (3, 2), (5, 5), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7660800029 : Nat.Prime 7660800029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (273600001, 1)]) (.cons p2 (.cons p7 (.cons p273600001 .nil))) (by decide +kernel)
private theorem p7660801319 : Nat.Prime 7660801319 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (101, 1), (107, 1), (239, 1), (1483, 1)]) (.cons p2 (.cons p101 (.cons p107 (.cons p239 (.cons p1483 .nil))))) (by decide +kernel)
private theorem row21880 : Covered 21880 21881 :=
  one (certified_pair (j:=21880) (d:=645) p7660800029 p7660801319 (by decide +kernel))
private theorem p13633 : Nat.Prime 13633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p7661500607 : Nat.Prime 7661500607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (23, 1), (643, 1), (13633, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p643 (.cons p13633 .nil))))) (by decide +kernel)
private theorem p7661501189 : Nat.Prime 7661501189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (67, 1), (401, 1), (6481, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p401 (.cons p6481 .nil))))) (by decide +kernel)
private theorem row21881 : Covered 21881 21882 :=
  one (certified_pair (j:=21881) (d:=291) p7661500607 p7661501189 (by decide +kernel))
private theorem p7662200437 : Nat.Prime 7662200437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (31, 1), (59, 1), (71, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p59 (.cons p71 (.cons p149 .nil))))))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p7662201871 : Nat.Prime 7662201871 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (109, 1), (691, 1), (3391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p691 (.cons p3391 .nil)))))) (by decide +kernel)
private theorem row21882 : Covered 21882 21883 :=
  one (certified_pair (j:=21882) (d:=717) p7662200437 p7662201871 (by decide +kernel))
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p7662901331 : Nat.Prime 7662901331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (131, 2), (6379, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p131 (.cons p6379 .nil))))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p104593 : Nat.Prime 104593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p2179 .nil))) (by decide +kernel)
private theorem p7662901553 : Nat.Prime 7662901553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (241, 1), (104593, 1)]) (.cons p2 (.cons p19 (.cons p241 (.cons p104593 .nil)))) (by decide +kernel)
private theorem row21883 : Covered 21883 21884 :=
  one (certified_pair (j:=21883) (d:=111) p7662901331 p7662901553 (by decide +kernel))
private theorem p3756667 : Nat.Prime 3756667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (15271, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p15271 .nil)))) (by decide +kernel)
private theorem p22540003 : Nat.Prime 22540003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3756667, 1)]) (.cons p2 (.cons p3 (.cons p3756667 .nil))) (by decide +kernel)
private theorem p7663601021 : Nat.Prime 7663601021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (22540003, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p22540003 .nil)))) (by decide +kernel)
private theorem p210169 : Nat.Prime 210169 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p89111657 : Nat.Prime 89111657 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (210169, 1)]) (.cons p2 (.cons p53 (.cons p210169 .nil))) (by decide +kernel)
private theorem p7663602503 : Nat.Prime 7663602503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (89111657, 1)]) (.cons p2 (.cons p43 (.cons p89111657 .nil))) (by decide +kernel)
private theorem row21884 : Covered 21884 21885 :=
  one (certified_pair (j:=21884) (d:=741) p7663601021 p7663602503 (by decide +kernel))
private theorem p12281 : Nat.Prime 12281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p307 .nil))) (by decide +kernel)
private theorem p7664301919 : Nat.Prime 7664301919 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (127, 1), (12281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p127 (.cons p12281 .nil)))))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p5387 : Nat.Prime 5387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2693, 1)]) (.cons p2 (.cons p2693 .nil)) (by decide +kernel)
private theorem p107741 : Nat.Prime 107741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (5387, 1)]) (.cons p2 (.cons p5 (.cons p5387 .nil))) (by decide +kernel)
private theorem p215483 : Nat.Prime 215483 :=
  certified_prime (a:=2) (f:=[(2, 1), (107741, 1)]) (.cons p2 (.cons p107741 .nil)) (by decide +kernel)
private theorem p2585797 : Nat.Prime 2585797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (215483, 1)]) (.cons p2 (.cons p3 (.cons p215483 .nil))) (by decide +kernel)
private theorem p7664302309 : Nat.Prime 7664302309 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (2585797, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p2585797 .nil))))) (by decide +kernel)
private theorem row21885 : Covered 21885 21886 :=
  one (certified_pair (j:=21885) (d:=195) p7664301919 p7664302309 (by decide +kernel))
private theorem p134417 : Nat.Prime 134417 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (271, 1)]) (.cons p2 (.cons p31 (.cons p271 .nil))) (by decide +kernel)
private theorem p1075337 : Nat.Prime 1075337 :=
  certified_prime (a:=3) (f:=[(2, 3), (134417, 1)]) (.cons p2 (.cons p134417 .nil)) (by decide +kernel)
private theorem p348409189 : Nat.Prime 348409189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (1075337, 1)]) (.cons p2 (.cons p3 (.cons p1075337 .nil))) (by decide +kernel)
private theorem p7665002159 : Nat.Prime 7665002159 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (348409189, 1)]) (.cons p2 (.cons p11 (.cons p348409189 .nil))) (by decide +kernel)
private theorem p18229 : Nat.Prime 18229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7665002837 : Nat.Prime 7665002837 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (31, 1), (3391, 1), (18229, 1)]) (.cons p2 (.cons p31 (.cons p3391 (.cons p18229 .nil)))) (by decide +kernel)
private theorem row21886 : Covered 21886 21887 :=
  one (certified_pair (j:=21886) (d:=339) p7665002159 p7665002837 (by decide +kernel))
private theorem p95821283 : Nat.Prime 95821283 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (107, 1), (26339, 1)]) (.cons p2 (.cons p17 (.cons p107 (.cons p26339 .nil)))) (by decide +kernel)
private theorem p7665702641 : Nat.Prime 7665702641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (95821283, 1)]) (.cons p2 (.cons p5 (.cons p95821283 .nil))) (by decide +kernel)
private theorem p9257 : Nat.Prime 9257 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (89, 1)]) (.cons p2 (.cons p13 (.cons p89 .nil))) (by decide +kernel)
private theorem p414049 : Nat.Prime 414049 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p227 .nil)))) (by decide +kernel)
private theorem p7665703187 : Nat.Prime 7665703187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (9257, 1), (414049, 1)]) (.cons p2 (.cons p9257 (.cons p414049 .nil))) (by decide +kernel)
private theorem row21887 : Covered 21887 21888 :=
  one (certified_pair (j:=21887) (d:=273) p7665702641 p7665703187 (by decide +kernel))
private theorem p33629 : Nat.Prime 33629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1201, 1)]) (.cons p2 (.cons p7 (.cons p1201 .nil))) (by decide +kernel)
private theorem p7666403131 : Nat.Prime 7666403131 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (149, 1), (33629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p149 (.cons p33629 .nil)))))) (by decide +kernel)
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p72221 : Nat.Prime 72221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p157 .nil)))) (by decide +kernel)
private theorem p7666403593 : Nat.Prime 7666403593 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (4423, 1), (72221, 1)]) (.cons p2 (.cons p3 (.cons p4423 (.cons p72221 .nil)))) (by decide +kernel)
private theorem row21888 : Covered 21888 21889 :=
  one (certified_pair (j:=21888) (d:=231) p7666403131 p7666403593 (by decide +kernel))
private theorem p9419 : Nat.Prime 9419 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (277, 1)]) (.cons p2 (.cons p17 (.cons p277 .nil))) (by decide +kernel)
private theorem p7667103677 : Nat.Prime 7667103677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (197, 1), (1033, 1), (9419, 1)]) (.cons p2 (.cons p197 (.cons p1033 (.cons p9419 .nil)))) (by decide +kernel)
private theorem p514847 : Nat.Prime 514847 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (1879, 1)]) (.cons p2 (.cons p137 (.cons p1879 .nil))) (by decide +kernel)
private theorem p3089083 : Nat.Prime 3089083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (514847, 1)]) (.cons p2 (.cons p3 (.cons p514847 .nil))) (by decide +kernel)
private theorem p7667104007 : Nat.Prime 7667104007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (73, 1), (3089083, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p3089083 .nil)))) (by decide +kernel)
private theorem row21889 : Covered 21889 21890 :=
  one (certified_pair (j:=21889) (d:=165) p7667103677 p7667104007 (by decide +kernel))
private theorem p7667802509 : Nat.Prime 7667802509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (109, 1), (397, 1), (1429, 1)]) (.cons p2 (.cons p31 (.cons p109 (.cons p397 (.cons p1429 .nil))))) (by decide +kernel)
private theorem p201997 : Nat.Prime 201997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (31, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p181 .nil)))) (by decide +kernel)
private theorem p147457811 : Nat.Prime 147457811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (201997, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p201997 .nil)))) (by decide +kernel)
private theorem p294915623 : Nat.Prime 294915623 :=
  certified_prime (a:=5) (f:=[(2, 1), (147457811, 1)]) (.cons p2 (.cons p147457811 .nil)) (by decide +kernel)
private theorem p7667806199 : Nat.Prime 7667806199 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (13, 1), (294915623, 1)]) (.cons p2 (.cons p13 (.cons p294915623 .nil))) (by decide +kernel)
private theorem row21890 : Covered 21890 21891 :=
  one (certified_pair (j:=21890) (d:=1845) p7667802509 p7667806199 (by decide +kernel))
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p11807 : Nat.Prime 11807 :=
  certified_prime (a:=5) (f:=[(2, 1), (5903, 1)]) (.cons p2 (.cons p5903 .nil)) (by decide +kernel)
private theorem p7668504817 : Nat.Prime 7668504817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (1933, 1), (11807, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1933 (.cons p11807 .nil))))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p501013 : Nat.Prime 501013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (4639, 1)]) (.cons p2 (.cons p3 (.cons p4639 .nil))) (by decide +kernel)
private theorem p7668504979 : Nat.Prime 7668504979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (2551, 1), (501013, 1)]) (.cons p2 (.cons p3 (.cons p2551 (.cons p501013 .nil)))) (by decide +kernel)
private theorem row21891 : Covered 21891 21892 :=
  one (certified_pair (j:=21891) (d:=81) p7668504817 p7668504979 (by decide +kernel))
private theorem p25367 : Nat.Prime 25367 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1153, 1)]) (.cons p2 (.cons p11 (.cons p1153 .nil))) (by decide +kernel)
private theorem p152203 : Nat.Prime 152203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (25367, 1)]) (.cons p2 (.cons p3 (.cons p25367 .nil))) (by decide +kernel)
private theorem p17351143 : Nat.Prime 17351143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (152203, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p152203 .nil)))) (by decide +kernel)
private theorem p7669205207 : Nat.Prime 7669205207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (17351143, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p17351143 .nil)))) (by decide +kernel)
private theorem p511963 : Nat.Prime 511963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (7757, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7757 .nil)))) (by decide +kernel)
private theorem p7669205741 : Nat.Prime 7669205741 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (107, 1), (511963, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 (.cons p511963 .nil))))) (by decide +kernel)
private theorem row21892 : Covered 21892 21893 :=
  one (certified_pair (j:=21892) (d:=267) p7669205207 p7669205741 (by decide +kernel))
private theorem p26447951 : Nat.Prime 26447951 :=
  certified_prime (a:=37) (f:=[(2, 1), (5, 2), (83, 1), (6373, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p6373 .nil)))) (by decide +kernel)
private theorem p7669905791 : Nat.Prime 7669905791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (26447951, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p26447951 .nil)))) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p530129 : Nat.Prime 530129 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (1949, 1)]) (.cons p2 (.cons p17 (.cons p1949 .nil))) (by decide +kernel)
private theorem p7669906373 : Nat.Prime 7669906373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3617, 1), (530129, 1)]) (.cons p2 (.cons p3617 (.cons p530129 .nil))) (by decide +kernel)
private theorem row21893 : Covered 21893 21894 :=
  one (certified_pair (j:=21893) (d:=291) p7669905791 p7669906373 (by decide +kernel))
private theorem p123401 : Nat.Prime 123401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (617, 1)]) (.cons p2 (.cons p5 (.cons p617 .nil))) (by decide +kernel)
private theorem p7670606161 : Nat.Prime 7670606161 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (37, 1), (123401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p123401 .nil)))))) (by decide +kernel)
private theorem p10926791 : Nat.Prime 10926791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (139, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p139 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p7670607283 : Nat.Prime 7670607283 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (13, 1), (10926791, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p10926791 .nil)))) (by decide +kernel)
private theorem row21894 : Covered 21894 21895 :=
  one (certified_pair (j:=21894) (d:=561) p7670606161 p7670607283 (by decide +kernel))
private theorem p15263 : Nat.Prime 15263 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (587, 1)]) (.cons p2 (.cons p13 (.cons p587 .nil))) (by decide +kernel)
private theorem p6776773 : Nat.Prime 6776773 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (37, 1), (15263, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p15263 .nil)))) (by decide +kernel)
private theorem p7671307037 : Nat.Prime 7671307037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (283, 1), (6776773, 1)]) (.cons p2 (.cons p283 (.cons p6776773 .nil))) (by decide +kernel)
private theorem p86927 : Nat.Prime 86927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (887, 1)]) (.cons p2 (.cons p7 (.cons p887 .nil))) (by decide +kernel)
private theorem p7671307751 : Nat.Prime 7671307751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (353, 1), (86927, 1)]) (.cons p2 (.cons p5 (.cons p353 (.cons p86927 .nil)))) (by decide +kernel)
private theorem row21895 : Covered 21895 21896 :=
  one (certified_pair (j:=21895) (d:=357) p7671307037 p7671307751 (by decide +kernel))
private theorem p8718191 : Nat.Prime 8718191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (199, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p199 (.cons p337 .nil))))) (by decide +kernel)
private theorem p959001011 : Nat.Prime 959001011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (8718191, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p8718191 .nil)))) (by decide +kernel)
private theorem p7672008089 : Nat.Prime 7672008089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (959001011, 1)]) (.cons p2 (.cons p959001011 .nil)) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p17939 : Nat.Prime 17939 :=
  certified_prime (a:=2) (f:=[(2, 1), (8969, 1)]) (.cons p2 (.cons p8969 .nil)) (by decide +kernel)
private theorem p78285797 : Nat.Prime 78285797 :=
  certified_prime (a:=2) (f:=[(2, 2), (1091, 1), (17939, 1)]) (.cons p2 (.cons p1091 (.cons p17939 .nil))) (by decide +kernel)
private theorem p7672008107 : Nat.Prime 7672008107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (78285797, 1)]) (.cons p2 (.cons p7 (.cons p78285797 .nil))) (by decide +kernel)
private theorem row21896 : Covered 21896 21897 :=
  one (certified_pair (j:=21896) (d:=9) p7672008089 p7672008107 (by decide +kernel))
private theorem p7672708831 : Nat.Prime 7672708831 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (499, 1), (547, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p499 (.cons p547 (.cons p937 .nil)))))) (by decide +kernel)
private theorem p7672708837 : Nat.Prime 7672708837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (1123, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1123 .nil)))) (by decide +kernel)
private theorem row21897 : Covered 21897 21898 :=
  one (certified_pair (j:=21897) (d:=3) p7672708831 p7672708837 (by decide +kernel))
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p34267 : Nat.Prime 34267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5711, 1)]) (.cons p2 (.cons p3 (.cons p5711 .nil))) (by decide +kernel)
private theorem p7673409311 : Nat.Prime 7673409311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (457, 1), (34267, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p457 (.cons p34267 .nil))))) (by decide +kernel)
private theorem p26278801 : Nat.Prime 26278801 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (61, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p359 .nil))))) (by decide +kernel)
private theorem p7673409893 : Nat.Prime 7673409893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (73, 1), (26278801, 1)]) (.cons p2 (.cons p73 (.cons p26278801 .nil))) (by decide +kernel)
private theorem row21898 : Covered 21898 21899 :=
  one (certified_pair (j:=21898) (d:=291) p7673409311 p7673409893 (by decide +kernel))
private theorem p9883 : Nat.Prime 9883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p1918527493 : Nat.Prime 1918527493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (2311, 1), (9883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2311 (.cons p9883 .nil))))) (by decide +kernel)
private theorem p7674109973 : Nat.Prime 7674109973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1918527493, 1)]) (.cons p2 (.cons p1918527493 .nil)) (by decide +kernel)
private theorem p12401 : Nat.Prime 12401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p7674110831 : Nat.Prime 7674110831 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (3257, 1), (12401, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3257 (.cons p12401 .nil))))) (by decide +kernel)
private theorem row21899 : Covered 21899 21900 :=
  one (certified_pair (j:=21899) (d:=429) p7674109973 p7674110831 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7674811057 : Nat.Prime 7674811057 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (19, 1), (271, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p271 (.cons p941 .nil)))))) (by decide +kernel)
private theorem p23087 : Nat.Prime 23087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p97 .nil)))) (by decide +kernel)
private theorem p7674811411 : Nat.Prime 7674811411 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1583, 1), (23087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1583 (.cons p23087 .nil)))))) (by decide +kernel)
private theorem row21900 : Covered 21900 21901 :=
  one (certified_pair (j:=21900) (d:=177) p7674811057 p7674811411 (by decide +kernel))
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p92143 : Nat.Prime 92143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (5119, 1)]) (.cons p2 (.cons p3 (.cons p5119 .nil))) (by decide +kernel)
private theorem p3837755951 : Nat.Prime 3837755951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (17, 1), (92143, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p92143 .nil))))) (by decide +kernel)
private theorem p7675511903 : Nat.Prime 7675511903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3837755951, 1)]) (.cons p2 (.cons p3837755951 .nil)) (by decide +kernel)
private theorem p536449 : Nat.Prime 536449 :=
  certified_prime (a:=17) (f:=[(2, 7), (3, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p7675512293 : Nat.Prime 7675512293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (73, 1), (536449, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p536449 .nil)))) (by decide +kernel)
private theorem row21901 : Covered 21901 21902 :=
  one (certified_pair (j:=21901) (d:=195) p7675511903 p7675512293 (by decide +kernel))
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p767161 : Nat.Prime 767161 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2131 .nil)))) (by decide +kernel)
private theorem p7676212967 : Nat.Prime 7676212967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (5003, 1), (767161, 1)]) (.cons p2 (.cons p5003 (.cons p767161 .nil))) (by decide +kernel)
private theorem p53233 : Nat.Prime 53233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p532331 : Nat.Prime 532331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53233, 1)]) (.cons p2 (.cons p5 (.cons p53233 .nil))) (by decide +kernel)
private theorem p7676213021 : Nat.Prime 7676213021 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (103, 1), (532331, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 (.cons p532331 .nil))))) (by decide +kernel)
private theorem row21902 : Covered 21902 21903 :=
  one (certified_pair (j:=21902) (d:=27) p7676212967 p7676213021 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p487423 : Nat.Prime 487423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (2083, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2083 .nil)))) (by decide +kernel)
private theorem p7676912251 : Nat.Prime 7676912251 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (5, 3), (7, 1), (487423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p487423 .nil))))) (by decide +kernel)
private theorem p6035311 : Nat.Prime 6035311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (7451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7451 .nil)))) (by decide +kernel)
private theorem p7676915593 : Nat.Prime 7676915593 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (53, 1), (6035311, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p6035311 .nil)))) (by decide +kernel)
private theorem row21903 : Covered 21903 21904 :=
  one (certified_pair (j:=21903) (d:=1671) p7676912251 p7676915593 (by decide +kernel))
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p1919403701 : Nat.Prime 1919403701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 1), (211, 1), (5351, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p211 (.cons p5351 .nil))))) (by decide +kernel)
private theorem p3838807403 : Nat.Prime 3838807403 :=
  certified_prime (a:=2) (f:=[(2, 1), (1919403701, 1)]) (.cons p2 (.cons p1919403701 .nil)) (by decide +kernel)
private theorem p7677614807 : Nat.Prime 7677614807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3838807403, 1)]) (.cons p2 (.cons p3838807403 .nil)) (by decide +kernel)
private theorem p325543 : Nat.Prime 325543 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p337 .nil))))) (by decide +kernel)
private theorem p1302173 : Nat.Prime 1302173 :=
  certified_prime (a:=2) (f:=[(2, 2), (325543, 1)]) (.cons p2 (.cons p325543 .nil)) (by decide +kernel)
private theorem p2604347 : Nat.Prime 2604347 :=
  certified_prime (a:=2) (f:=[(2, 1), (1302173, 1)]) (.cons p2 (.cons p1302173 .nil)) (by decide +kernel)
private theorem p7677614957 : Nat.Prime 7677614957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (67, 1), (2604347, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p2604347 .nil)))) (by decide +kernel)
private theorem row21904 : Covered 21904 21905 :=
  one (certified_pair (j:=21904) (d:=75) p7677614807 p7677614957 (by decide +kernel))
private theorem p7678315499 : Nat.Prime 7678315499 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (229, 1), (257, 1), (9319, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p257 (.cons p9319 .nil))))) (by decide +kernel)
private theorem p13421 : Nat.Prime 13421 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p7005763 : Nat.Prime 7005763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (13421, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p13421 .nil)))) (by decide +kernel)
private theorem p7678316249 : Nat.Prime 7678316249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (137, 1), (7005763, 1)]) (.cons p2 (.cons p137 (.cons p7005763 .nil))) (by decide +kernel)
private theorem row21905 : Covered 21905 21906 :=
  one (certified_pair (j:=21905) (d:=375) p7678315499 p7678316249 (by decide +kernel))
private theorem p7679016379 : Nat.Prime 7679016379 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (167, 1), (199, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p167 (.cons p199 (.cons p389 .nil)))))) (by decide +kernel)
private theorem p16249 : Nat.Prime 16249 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p7679017417 : Nat.Prime 7679017417 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (29, 1), (97, 1), (16249, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p97 (.cons p16249 .nil)))))) (by decide +kernel)
private theorem row21906 : Covered 21906 21907 :=
  one (certified_pair (j:=21906) (d:=519) p7679016379 p7679017417 (by decide +kernel))
private theorem p409891 : Nat.Prime 409891 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1051 .nil))))) (by decide +kernel)
private theorem p7679717777 : Nat.Prime 7679717777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (1171, 1), (409891, 1)]) (.cons p2 (.cons p1171 (.cons p409891 .nil))) (by decide +kernel)
private theorem p17299 : Nat.Prime 17299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 2)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p109710259 : Nat.Prime 109710259 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (151, 1), (17299, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 (.cons p17299 .nil))))) (by decide +kernel)
private theorem p7679718131 : Nat.Prime 7679718131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (109710259, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p109710259 .nil)))) (by decide +kernel)
private theorem row21907 : Covered 21907 21908 :=
  one (certified_pair (j:=21907) (d:=177) p7679717777 p7679718131 (by decide +kernel))
private theorem p44651 : Nat.Prime 44651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (19, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p7680418511 : Nat.Prime 7680418511 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (103, 1), (167, 1), (44651, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p167 (.cons p44651 .nil))))) (by decide +kernel)
private theorem p9103 : Nat.Prime 9103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p30133 : Nat.Prime 30133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 5), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p7680419573 : Nat.Prime 7680419573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (9103, 1), (30133, 1)]) (.cons p2 (.cons p7 (.cons p9103 (.cons p30133 .nil)))) (by decide +kernel)
private theorem row21908 : Covered 21908 21909 :=
  one (certified_pair (j:=21908) (d:=531) p7680418511 p7680419573 (by decide +kernel))
private theorem p7681119757 : Nat.Prime 7681119757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (61, 1), (79, 1), (3089, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 (.cons p79 (.cons p3089 .nil)))))) (by decide +kernel)
private theorem p8443 : Nat.Prime 8443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7681120567 : Nat.Prime 7681120567 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (8443, 1), (21661, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8443 (.cons p21661 .nil))))) (by decide +kernel)
private theorem row21909 : Covered 21909 21910 :=
  one (certified_pair (j:=21909) (d:=405) p7681119757 p7681120567 (by decide +kernel))
private theorem p225935917 : Nat.Prime 225935917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (71, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p71 (.cons p821 .nil)))))) (by decide +kernel)
private theorem p7681821179 : Nat.Prime 7681821179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (225935917, 1)]) (.cons p2 (.cons p17 (.cons p225935917 .nil))) (by decide +kernel)
private theorem p300823 : Nat.Prime 300823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p277 .nil)))) (by decide +kernel)
private theorem p1804939 : Nat.Prime 1804939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (300823, 1)]) (.cons p2 (.cons p3 (.cons p300823 .nil))) (by decide +kernel)
private theorem p7219757 : Nat.Prime 7219757 :=
  certified_prime (a:=2) (f:=[(2, 2), (1804939, 1)]) (.cons p2 (.cons p1804939 .nil)) (by decide +kernel)
private theorem p7681821449 : Nat.Prime 7681821449 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (7, 1), (19, 1), (7219757, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p7219757 .nil)))) (by decide +kernel)
private theorem row21910 : Covered 21910 21911 :=
  one (certified_pair (j:=21910) (d:=135) p7681821179 p7681821449 (by decide +kernel))
private theorem p92623 : Nat.Prime 92623 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (43, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p359 .nil)))) (by decide +kernel)
private theorem p480157633 : Nat.Prime 480157633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 4), (92623, 1)]) (.cons p2 (.cons p3 (.cons p92623 .nil))) (by decide +kernel)
private theorem p7682522129 : Nat.Prime 7682522129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (480157633, 1)]) (.cons p2 (.cons p480157633 .nil)) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p19498789 : Nat.Prime 19498789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (29, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p983 .nil))))) (by decide +kernel)
private theorem p7682522867 : Nat.Prime 7682522867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (197, 1), (19498789, 1)]) (.cons p2 (.cons p197 (.cons p19498789 .nil))) (by decide +kernel)
private theorem row21911 : Covered 21911 21912 :=
  one (certified_pair (j:=21911) (d:=369) p7682522129 p7682522867 (by decide +kernel))
private theorem p37537 : Nat.Prime 37537 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7683223309 : Nat.Prime 7683223309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (461, 1), (37537, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p461 (.cons p37537 .nil))))) (by decide +kernel)
private theorem p221393 : Nat.Prime 221393 :=
  certified_prime (a:=3) (f:=[(2, 4), (101, 1), (137, 1)]) (.cons p2 (.cons p101 (.cons p137 .nil))) (by decide +kernel)
private theorem p5313433 : Nat.Prime 5313433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (221393, 1)]) (.cons p2 (.cons p3 (.cons p221393 .nil))) (by decide +kernel)
private theorem p7683224119 : Nat.Prime 7683224119 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (241, 1), (5313433, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p5313433 .nil)))) (by decide +kernel)
private theorem row21912 : Covered 21912 21913 :=
  one (certified_pair (j:=21912) (d:=405) p7683223309 p7683224119 (by decide +kernel))
private theorem p60317 : Nat.Prime 60317 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (887, 1)]) (.cons p2 (.cons p17 (.cons p887 .nil))) (by decide +kernel)
private theorem p361903 : Nat.Prime 361903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (60317, 1)]) (.cons p2 (.cons p3 (.cons p60317 .nil))) (by decide +kernel)
private theorem p7683924497 : Nat.Prime 7683924497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (1327, 1), (361903, 1)]) (.cons p2 (.cons p1327 (.cons p361903 .nil))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p5198867 : Nat.Prime 5198867 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (19843, 1)]) (.cons p2 (.cons p131 (.cons p19843 .nil))) (by decide +kernel)
private theorem p7683925427 : Nat.Prime 7683925427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (739, 1), (5198867, 1)]) (.cons p2 (.cons p739 (.cons p5198867 .nil))) (by decide +kernel)
private theorem row21913 : Covered 21913 21914 :=
  one (certified_pair (j:=21913) (d:=465) p7683924497 p7683925427 (by decide +kernel))
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p24953 : Nat.Prime 24953 :=
  certified_prime (a:=3) (f:=[(2, 3), (3119, 1)]) (.cons p2 (.cons p3119 .nil)) (by decide +kernel)
private theorem p7699 : Nat.Prime 7699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p76991 : Nat.Prime 76991 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7699, 1)]) (.cons p2 (.cons p5 (.cons p7699 .nil))) (by decide +kernel)
private theorem p7684625693 : Nat.Prime 7684625693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (24953, 1), (76991, 1)]) (.cons p2 (.cons p24953 (.cons p76991 .nil))) (by decide +kernel)
private theorem p2054713 : Nat.Prime 2054713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (43, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p181 .nil))))) (by decide +kernel)
private theorem p45203687 : Nat.Prime 45203687 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2054713, 1)]) (.cons p2 (.cons p11 (.cons p2054713 .nil))) (by decide +kernel)
private theorem p7684626791 : Nat.Prime 7684626791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (45203687, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p45203687 .nil)))) (by decide +kernel)
private theorem row21914 : Covered 21914 21915 :=
  one (certified_pair (j:=21914) (d:=549) p7684625693 p7684626791 (by decide +kernel))
private theorem p90631 : Nat.Prime 90631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p53 .nil))))) (by decide +kernel)
private theorem p7685327539 : Nat.Prime 7685327539 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (673, 1), (90631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p673 (.cons p90631 .nil))))) (by decide +kernel)
private theorem p9343 : Nat.Prime 9343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7685327569 : Nat.Prime 7685327569 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (9343, 1), (17137, 1)]) (.cons p2 (.cons p3 (.cons p9343 (.cons p17137 .nil)))) (by decide +kernel)
private theorem row21915 : Covered 21915 21916 :=
  one (certified_pair (j:=21915) (d:=15) p7685327539 p7685327569 (by decide +kernel))
private theorem p1921507039 : Nat.Prime 1921507039 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 1), (31, 1), (367, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p367 (.cons p853 .nil)))))) (by decide +kernel)
private theorem p7686028157 : Nat.Prime 7686028157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1921507039, 1)]) (.cons p2 (.cons p1921507039 .nil)) (by decide +kernel)
private theorem p549002117 : Nat.Prime 549002117 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1949, 1), (5417, 1)]) (.cons p2 (.cons p13 (.cons p1949 (.cons p5417 .nil)))) (by decide +kernel)
private theorem p7686029639 : Nat.Prime 7686029639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (549002117, 1)]) (.cons p2 (.cons p7 (.cons p549002117 .nil))) (by decide +kernel)
private theorem row21916 : Covered 21916 21917 :=
  one (certified_pair (j:=21916) (d:=741) p7686028157 p7686029639 (by decide +kernel))
private theorem p108631 : Nat.Prime 108631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p71 .nil))))) (by decide +kernel)
private theorem p384336479 : Nat.Prime 384336479 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (61, 1), (108631, 1)]) (.cons p2 (.cons p29 (.cons p61 (.cons p108631 .nil)))) (by decide +kernel)
private theorem p7686729581 : Nat.Prime 7686729581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (384336479, 1)]) (.cons p2 (.cons p5 (.cons p384336479 .nil))) (by decide +kernel)
private theorem p23899 : Nat.Prime 23899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p569 .nil)))) (by decide +kernel)
private theorem p160817 : Nat.Prime 160817 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (23, 2)]) (.cons p2 (.cons p19 (.cons p23 .nil))) (by decide +kernel)
private theorem p7686730967 : Nat.Prime 7686730967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23899, 1), (160817, 1)]) (.cons p2 (.cons p23899 (.cons p160817 .nil))) (by decide +kernel)
private theorem row21917 : Covered 21917 21918 :=
  one (certified_pair (j:=21917) (d:=693) p7686729581 p7686730967 (by decide +kernel))
private theorem p1076671 : Nat.Prime 1076671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1709 .nil))))) (by decide +kernel)
private theorem p75366971 : Nat.Prime 75366971 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (1076671, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1076671 .nil)))) (by decide +kernel)
private theorem p7687431043 : Nat.Prime 7687431043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (75366971, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p75366971 .nil)))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4003871 : Nat.Prime 4003871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (1621, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p1621 .nil))))) (by decide +kernel)
private theorem p7687432321 : Nat.Prime 7687432321 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 7), (3, 1), (5, 1), (4003871, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4003871 .nil)))) (by decide +kernel)
private theorem row21918 : Covered 21918 21919 :=
  one (certified_pair (j:=21918) (d:=639) p7687431043 p7687432321 (by decide +kernel))
private theorem p355307 : Nat.Prime 355307 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (619, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p619 .nil)))) (by decide +kernel)
private theorem p7688132867 : Nat.Prime 7688132867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (349, 1), (355307, 1)]) (.cons p2 (.cons p31 (.cons p349 (.cons p355307 .nil)))) (by decide +kernel)
private theorem p7688133377 : Nat.Prime 7688133377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (7, 1), (11, 1), (79, 1), (4937, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p79 (.cons p4937 .nil))))) (by decide +kernel)
private theorem row21919 : Covered 21919 21920 :=
  one (certified_pair (j:=21919) (d:=255) p7688132867 p7688133377 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p7688834561 : Nat.Prime 7688834561 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 9), (5, 1), (11, 1), (137, 1), (1993, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p137 (.cons p1993 .nil))))) (by decide +kernel)
private theorem p16519 : Nat.Prime 16519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p21157 : Nat.Prime 21157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p7688834627 : Nat.Prime 7688834627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (16519, 1), (21157, 1)]) (.cons p2 (.cons p11 (.cons p16519 (.cons p21157 .nil)))) (by decide +kernel)
private theorem row21920 : Covered 21920 21921 :=
  one (certified_pair (j:=21920) (d:=33) p7688834561 p7688834627 (by decide +kernel))
private theorem p3482579 : Nat.Prime 3482579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (311, 1), (509, 1)]) (.cons p2 (.cons p11 (.cons p311 (.cons p509 .nil)))) (by decide +kernel)
private theorem p27860633 : Nat.Prime 27860633 :=
  certified_prime (a:=3) (f:=[(2, 3), (3482579, 1)]) (.cons p2 (.cons p3482579 .nil)) (by decide +kernel)
private theorem p7689534709 : Nat.Prime 7689534709 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (27860633, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p27860633 .nil)))) (by decide +kernel)
private theorem p1145299 : Nat.Prime 1145299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (37, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p37 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p7689537487 : Nat.Prime 7689537487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (373, 1), (1145299, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p1145299 .nil)))) (by decide +kernel)
private theorem row21921 : Covered 21921 21922 :=
  one (certified_pair (j:=21921) (d:=1389) p7689534709 p7689537487 (by decide +kernel))
private theorem p11491 : Nat.Prime 11491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p26888941 : Nat.Prime 26888941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (11491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p11491 .nil))))) (by decide +kernel)
private theorem p7690237127 : Nat.Prime 7690237127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (26888941, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p26888941 .nil)))) (by decide +kernel)
private theorem p1285993 : Nat.Prime 1285993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (53, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p337 .nil)))) (by decide +kernel)
private theorem p7690238141 : Nat.Prime 7690238141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (23, 1), (1285993, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p1285993 .nil))))) (by decide +kernel)
private theorem row21922 : Covered 21922 21923 :=
  one (certified_pair (j:=21922) (d:=507) p7690237127 p7690238141 (by decide +kernel))
private theorem p7690938863 : Nat.Prime 7690938863 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (53, 1), (83, 1), (163, 1), (173, 1)]) (.cons p2 (.cons p31 (.cons p53 (.cons p83 (.cons p163 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p1092463 : Nat.Prime 1092463 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (37, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p384546977 : Nat.Prime 384546977 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (1092463, 1)]) (.cons p2 (.cons p11 (.cons p1092463 .nil))) (by decide +kernel)
private theorem p7690939541 : Nat.Prime 7690939541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (384546977, 1)]) (.cons p2 (.cons p5 (.cons p384546977 .nil))) (by decide +kernel)
private theorem row21923 : Covered 21923 21924 :=
  one (certified_pair (j:=21923) (d:=339) p7690938863 p7690939541 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p7691640421 : Nat.Prime 7691640421 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (29, 1), (197, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p197 (.cons p1181 .nil))))))) (by decide +kernel)
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p427313399 : Nat.Prime 427313399 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (1201, 1), (4339, 1)]) (.cons p2 (.cons p41 (.cons p1201 (.cons p4339 .nil)))) (by decide +kernel)
private theorem p7691641183 : Nat.Prime 7691641183 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (427313399, 1)]) (.cons p2 (.cons p3 (.cons p427313399 .nil))) (by decide +kernel)
private theorem row21924 : Covered 21924 21925 :=
  one (certified_pair (j:=21924) (d:=381) p7691640421 p7691641183 (by decide +kernel))
private theorem p13259 : Nat.Prime 13259 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (947, 1)]) (.cons p2 (.cons p7 (.cons p947 .nil))) (by decide +kernel)
private theorem p12993821 : Nat.Prime 12993821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (13259, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13259 .nil)))) (by decide +kernel)
private theorem p103950569 : Nat.Prime 103950569 :=
  certified_prime (a:=3) (f:=[(2, 3), (12993821, 1)]) (.cons p2 (.cons p12993821 .nil)) (by decide +kernel)
private theorem p7692342107 : Nat.Prime 7692342107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (103950569, 1)]) (.cons p2 (.cons p37 (.cons p103950569 .nil))) (by decide +kernel)
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p8012857 : Nat.Prime 8012857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (137, 1), (2437, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p2437 .nil)))) (by decide +kernel)
private theorem p192308569 : Nat.Prime 192308569 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (8012857, 1)]) (.cons p2 (.cons p3 (.cons p8012857 .nil))) (by decide +kernel)
private theorem p7692342761 : Nat.Prime 7692342761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (192308569, 1)]) (.cons p2 (.cons p5 (.cons p192308569 .nil))) (by decide +kernel)
private theorem row21925 : Covered 21925 21926 :=
  one (certified_pair (j:=21925) (d:=327) p7692342107 p7692342761 (by decide +kernel))
private theorem p23454401 : Nat.Prime 23454401 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (107, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p137 .nil)))) (by decide +kernel)
private theorem p46908803 : Nat.Prime 46908803 :=
  certified_prime (a:=2) (f:=[(2, 1), (23454401, 1)]) (.cons p2 (.cons p23454401 .nil)) (by decide +kernel)
private theorem p7693043693 : Nat.Prime 7693043693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (46908803, 1)]) (.cons p2 (.cons p41 (.cons p46908803 .nil))) (by decide +kernel)
private theorem p14747 : Nat.Prime 14747 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (101, 1)]) (.cons p2 (.cons p73 (.cons p101 .nil))) (by decide +kernel)
private theorem p117977 : Nat.Prime 117977 :=
  certified_prime (a:=3) (f:=[(2, 3), (14747, 1)]) (.cons p2 (.cons p14747 .nil)) (by decide +kernel)
private theorem p26898757 : Nat.Prime 26898757 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (19, 1), (117977, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p117977 .nil)))) (by decide +kernel)
private theorem p7693044503 : Nat.Prime 7693044503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (26898757, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p26898757 .nil)))) (by decide +kernel)
private theorem row21926 : Covered 21926 21927 :=
  one (certified_pair (j:=21926) (d:=405) p7693043693 p7693044503 (by decide +kernel))
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p183184409 : Nat.Prime 183184409 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (353, 1), (5897, 1)]) (.cons p2 (.cons p11 (.cons p353 (.cons p5897 .nil)))) (by decide +kernel)
private theorem p7693745179 : Nat.Prime 7693745179 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (183184409, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p183184409 .nil)))) (by decide +kernel)
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p10079 : Nat.Prime 10079 :=
  certified_prime (a:=11) (f:=[(2, 1), (5039, 1)]) (.cons p2 (.cons p5039 .nil)) (by decide +kernel)
private theorem p3447019 : Nat.Prime 3447019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (10079, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p10079 .nil)))) (by decide +kernel)
private theorem p7693746409 : Nat.Prime 7693746409 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (31, 1), (3447019, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3447019 .nil)))) (by decide +kernel)
private theorem row21927 : Covered 21927 21928 :=
  one (certified_pair (j:=21927) (d:=615) p7693745179 p7693746409 (by decide +kernel))
private theorem p29429 : Nat.Prime 29429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1051, 1)]) (.cons p2 (.cons p7 (.cons p1051 .nil))) (by decide +kernel)
private theorem p130729 : Nat.Prime 130729 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (13, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p419 .nil)))) (by decide +kernel)
private theorem p7694447483 : Nat.Prime 7694447483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29429, 1), (130729, 1)]) (.cons p2 (.cons p29429 (.cons p130729 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p7694447561 : Nat.Prime 7694447561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (181, 1), (397, 1), (2677, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p397 (.cons p2677 .nil))))) (by decide +kernel)
private theorem row21928 : Covered 21928 21929 :=
  one (certified_pair (j:=21928) (d:=39) p7694447483 p7694447561 (by decide +kernel))
private theorem p147541 : Nat.Prime 147541 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (2459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2459 .nil)))) (by decide +kernel)
private theorem p7695148397 : Nat.Prime 7695148397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (59, 1), (147541, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p59 (.cons p147541 .nil))))) (by decide +kernel)
private theorem p28097 : Nat.Prime 28097 :=
  certified_prime (a:=3) (f:=[(2, 6), (439, 1)]) (.cons p2 (.cons p439 .nil)) (by decide +kernel)
private theorem p7695150167 : Nat.Prime 7695150167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (59, 1), (211, 1), (28097, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p211 (.cons p28097 .nil))))) (by decide +kernel)
private theorem row21929 : Covered 21929 21930 :=
  one (certified_pair (j:=21929) (d:=885) p7695148397 p7695150167 (by decide +kernel))
private theorem p11003 : Nat.Prime 11003 :=
  certified_prime (a:=2) (f:=[(2, 1), (5501, 1)]) (.cons p2 (.cons p5501 .nil)) (by decide +kernel)
private theorem p7695850297 : Nat.Prime 7695850297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (151, 1), (193, 1), (11003, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p193 (.cons p11003 .nil))))) (by decide +kernel)
private theorem p5700631 : Nat.Prime 5700631 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (47, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p7695851851 : Nat.Prime 7695851851 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 3), (5, 2), (5700631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5700631 .nil)))) (by decide +kernel)
private theorem row21930 : Covered 21930 21931 :=
  one (certified_pair (j:=21930) (d:=777) p7695850297 p7695851851 (by decide +kernel))
private theorem p36304493 : Nat.Prime 36304493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (47, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p563 .nil)))) (by decide +kernel)
private theorem p7696552517 : Nat.Prime 7696552517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (53, 1), (36304493, 1)]) (.cons p2 (.cons p53 (.cons p36304493 .nil))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2251771 : Nat.Prime 2251771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p1597 .nil))))) (by decide +kernel)
private theorem p7696553279 : Nat.Prime 7696553279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (1709, 1), (2251771, 1)]) (.cons p2 (.cons p1709 (.cons p2251771 .nil))) (by decide +kernel)
private theorem row21931 : Covered 21931 21932 :=
  one (certified_pair (j:=21931) (d:=381) p7696552517 p7696553279 (by decide +kernel))
private theorem p21943 : Nat.Prime 21943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 .nil)))) (by decide +kernel)
private theorem p9479377 : Nat.Prime 9479377 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (21943, 1)]) (.cons p2 (.cons p3 (.cons p21943 .nil))) (by decide +kernel)
private theorem p3848627063 : Nat.Prime 3848627063 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (9479377, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p9479377 .nil)))) (by decide +kernel)
private theorem p7697254127 : Nat.Prime 7697254127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3848627063, 1)]) (.cons p2 (.cons p3848627063 .nil)) (by decide +kernel)
private theorem p64661 : Nat.Prime 64661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p775933 : Nat.Prime 775933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (64661, 1)]) (.cons p2 (.cons p3 (.cons p64661 .nil))) (by decide +kernel)
private theorem p384862769 : Nat.Prime 384862769 :=
  certified_prime (a:=6) (f:=[(2, 4), (31, 1), (775933, 1)]) (.cons p2 (.cons p31 (.cons p775933 .nil))) (by decide +kernel)
private theorem p7697255381 : Nat.Prime 7697255381 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (384862769, 1)]) (.cons p2 (.cons p5 (.cons p384862769 .nil))) (by decide +kernel)
private theorem row21932 : Covered 21932 21933 :=
  one (certified_pair (j:=21932) (d:=627) p7697254127 p7697255381 (by decide +kernel))
private theorem p706883 : Nat.Prime 706883 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (23, 1), (127, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p127 .nil)))) (by decide +kernel)
private theorem p7697955871 : Nat.Prime 7697955871 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 2), (706883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p706883 .nil))))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p7697957413 : Nat.Prime 7697957413 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 2), (3, 1), (241, 1), (1117, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p1117 (.cons p2383 .nil))))) (by decide +kernel)
private theorem row21933 : Covered 21933 21934 :=
  one (certified_pair (j:=21933) (d:=771) p7697955871 p7697957413 (by decide +kernel))
private theorem p20521 : Nat.Prime 20521 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7698658361 : Nat.Prime 7698658361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (83, 1), (113, 1), (20521, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p113 (.cons p20521 .nil))))) (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p167362147 : Nat.Prime 167362147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (19, 1), (3329, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p3329 .nil))))) (by decide +kernel)
private theorem p7698658763 : Nat.Prime 7698658763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (167362147, 1)]) (.cons p2 (.cons p23 (.cons p167362147 .nil))) (by decide +kernel)
private theorem row21934 : Covered 21934 21935 :=
  one (certified_pair (j:=21934) (d:=201) p7698658361 p7698658763 (by decide +kernel))
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7475107 : Nat.Prime 7475107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (233, 1), (5347, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p5347 .nil)))) (by decide +kernel)
private theorem p7699360211 : Nat.Prime 7699360211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (103, 1), (7475107, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p7475107 .nil)))) (by decide +kernel)
private theorem p203989 : Nat.Prime 203989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p191 .nil)))) (by decide +kernel)
private theorem p7699360817 : Nat.Prime 7699360817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (7, 1), (337, 1), (203989, 1)]) (.cons p2 (.cons p7 (.cons p337 (.cons p203989 .nil)))) (by decide +kernel)
private theorem row21935 : Covered 21935 21936 :=
  one (certified_pair (j:=21935) (d:=303) p7699360211 p7699360817 (by decide +kernel))
private theorem p805109 : Nat.Prime 805109 :=
  certified_prime (a:=2) (f:=[(2, 2), (431, 1), (467, 1)]) (.cons p2 (.cons p431 (.cons p467 .nil))) (by decide +kernel)
private theorem p7700062477 : Nat.Prime 7700062477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (797, 1), (805109, 1)]) (.cons p2 (.cons p3 (.cons p797 (.cons p805109 .nil)))) (by decide +kernel)
private theorem p20147 : Nat.Prime 20147 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (1439, 1)]) (.cons p2 (.cons p7 (.cons p1439 .nil))) (by decide +kernel)
private theorem p7700062519 : Nat.Prime 7700062519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (17, 1), (1249, 1), (20147, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1249 (.cons p20147 .nil))))) (by decide +kernel)
private theorem row21936 : Covered 21936 21937 :=
  one (certified_pair (j:=21936) (d:=21) p7700062477 p7700062519 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7700764259 : Nat.Prime 7700764259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (3301, 1), (5581, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p3301 (.cons p5581 .nil))))) (by decide +kernel)
private theorem p13339 : Nat.Prime 13339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7700764769 : Nat.Prime 7700764769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (13339, 1), (18041, 1)]) (.cons p2 (.cons p13339 (.cons p18041 .nil))) (by decide +kernel)
private theorem row21937 : Covered 21937 21938 :=
  one (certified_pair (j:=21937) (d:=255) p7700764259 p7700764769 (by decide +kernel))
private theorem p132001 : Nat.Prime 132001 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p148105123 : Nat.Prime 148105123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (132001, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p132001 .nil))))) (by decide +kernel)
private theorem p7701466397 : Nat.Prime 7701466397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (148105123, 1)]) (.cons p2 (.cons p13 (.cons p148105123 .nil))) (by decide +kernel)
private theorem p7701466727 : Nat.Prime 7701466727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (89, 1), (1129, 1), (2017, 1)]) (.cons p2 (.cons p19 (.cons p89 (.cons p1129 (.cons p2017 .nil))))) (by decide +kernel)
private theorem row21938 : Covered 21938 21939 :=
  one (certified_pair (j:=21938) (d:=165) p7701466397 p7701466727 (by decide +kernel))
private theorem p10909 : Nat.Prime 10909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p4903 : Nat.Prime 4903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p117673 : Nat.Prime 117673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4903, 1)]) (.cons p2 (.cons p3 (.cons p4903 .nil))) (by decide +kernel)
private theorem p7702168543 : Nat.Prime 7702168543 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (10909, 1), (117673, 1)]) (.cons p2 (.cons p3 (.cons p10909 (.cons p117673 .nil)))) (by decide +kernel)
private theorem p121447 : Nat.Prime 121447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (13, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p173 .nil)))) (by decide +kernel)
private theorem p7702168741 : Nat.Prime 7702168741 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (151, 1), (121447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p151 (.cons p121447 .nil)))))) (by decide +kernel)
private theorem row21939 : Covered 21939 21940 :=
  one (certified_pair (j:=21939) (d:=99) p7702168543 p7702168741 (by decide +kernel))
private theorem p2407147 : Nat.Prime 2407147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p38514353 : Nat.Prime 38514353 :=
  certified_prime (a:=3) (f:=[(2, 4), (2407147, 1)]) (.cons p2 (.cons p2407147 .nil)) (by decide +kernel)
private theorem p7702870601 : Nat.Prime 7702870601 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 2), (38514353, 1)]) (.cons p2 (.cons p5 (.cons p38514353 .nil))) (by decide +kernel)
private theorem p7702870907 : Nat.Prime 7702870907 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (199, 1), (223, 1), (1471, 1)]) (.cons p2 (.cons p59 (.cons p199 (.cons p223 (.cons p1471 .nil))))) (by decide +kernel)
private theorem row21940 : Covered 21940 21941 :=
  one (certified_pair (j:=21940) (d:=153) p7702870601 p7702870907 (by decide +kernel))
private theorem p30593 : Nat.Prime 30593 :=
  certified_prime (a:=3) (f:=[(2, 7), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p734233 : Nat.Prime 734233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (30593, 1)]) (.cons p2 (.cons p3 (.cons p30593 .nil))) (by decide +kernel)
private theorem p7703572637 : Nat.Prime 7703572637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (61, 1), (734233, 1)]) (.cons p2 (.cons p43 (.cons p61 (.cons p734233 .nil)))) (by decide +kernel)
private theorem p7703573159 : Nat.Prime 7703573159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (467, 1), (587, 1), (14051, 1)]) (.cons p2 (.cons p467 (.cons p587 (.cons p14051 .nil)))) (by decide +kernel)
private theorem row21941 : Covered 21941 21942 :=
  one (certified_pair (j:=21941) (d:=261) p7703572637 p7703573159 (by decide +kernel))
private theorem p7704274951 : Nat.Prime 7704274951 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (101, 1), (337, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p337 (.cons p503 .nil)))))) (by decide +kernel)
private theorem p131293 : Nat.Prime 131293 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (7, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p521 .nil)))) (by decide +kernel)
private theorem p3938791 : Nat.Prime 3938791 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (5, 1), (131293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131293 .nil)))) (by decide +kernel)
private theorem p7704275197 : Nat.Prime 7704275197 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (163, 1), (3938791, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p3938791 .nil)))) (by decide +kernel)
private theorem row21942 : Covered 21942 21943 :=
  one (certified_pair (j:=21942) (d:=123) p7704274951 p7704275197 (by decide +kernel))
private theorem p679691 : Nat.Prime 679691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (37, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p167 .nil))))) (by decide +kernel)
private theorem p7704977177 : Nat.Prime 7704977177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (109, 1), (679691, 1)]) (.cons p2 (.cons p13 (.cons p109 (.cons p679691 .nil)))) (by decide +kernel)
private theorem p25057 : Nat.Prime 25057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p153749 : Nat.Prime 153749 :=
  certified_prime (a:=10) (f:=[(2, 2), (7, 1), (17, 2), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p7704977387 : Nat.Prime 7704977387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (25057, 1), (153749, 1)]) (.cons p2 (.cons p25057 (.cons p153749 .nil))) (by decide +kernel)
private theorem row21943 : Covered 21943 21944 :=
  one (certified_pair (j:=21943) (d:=105) p7704977177 p7704977387 (by decide +kernel))
private theorem p631613 : Nat.Prime 631613 :=
  certified_prime (a:=2) (f:=[(2, 2), (269, 1), (587, 1)]) (.cons p2 (.cons p269 (.cons p587 .nil))) (by decide +kernel)
private theorem p7705678601 : Nat.Prime 7705678601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (61, 1), (631613, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p631613 .nil)))) (by decide +kernel)
private theorem p11331883 : Nat.Prime 11331883 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (599, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p3852840221 : Nat.Prime 3852840221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (11331883, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p11331883 .nil)))) (by decide +kernel)
private theorem p7705680443 : Nat.Prime 7705680443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3852840221, 1)]) (.cons p2 (.cons p3852840221 .nil)) (by decide +kernel)
private theorem row21944 : Covered 21944 21945 :=
  one (certified_pair (j:=21944) (d:=921) p7705678601 p7705680443 (by decide +kernel))
private theorem p29190839 : Nat.Prime 29190839 :=
  certified_prime (a:=13) (f:=[(2, 1), (113, 1), (227, 1), (569, 1)]) (.cons p2 (.cons p113 (.cons p227 (.cons p569 .nil)))) (by decide +kernel)
private theorem p58381679 : Nat.Prime 58381679 :=
  certified_prime (a:=11) (f:=[(2, 1), (29190839, 1)]) (.cons p2 (.cons p29190839 .nil)) (by decide +kernel)
private theorem p7706381629 : Nat.Prime 7706381629 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (58381679, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p58381679 .nil)))) (by decide +kernel)
private theorem p1441523 : Nat.Prime 1441523 :=
  certified_prime (a:=2) (f:=[(2, 1), (443, 1), (1627, 1)]) (.cons p2 (.cons p443 (.cons p1627 .nil))) (by decide +kernel)
private theorem p7706381959 : Nat.Prime 7706381959 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 5), (11, 1), (1441523, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1441523 .nil)))) (by decide +kernel)
private theorem row21945 : Covered 21945 21946 :=
  one (certified_pair (j:=21945) (d:=165) p7706381629 p7706381959 (by decide +kernel))
private theorem p7707083963 : Nat.Prime 7707083963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (101, 1), (131, 1), (15329, 1)]) (.cons p2 (.cons p19 (.cons p101 (.cons p131 (.cons p15329 .nil))))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p101741 : Nat.Prime 101741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5087, 1)]) (.cons p2 (.cons p5 (.cons p5087 .nil))) (by decide +kernel)
private theorem p7707084233 : Nat.Prime 7707084233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (557, 1), (101741, 1)]) (.cons p2 (.cons p17 (.cons p557 (.cons p101741 .nil)))) (by decide +kernel)
private theorem row21946 : Covered 21946 21947 :=
  one (certified_pair (j:=21946) (d:=135) p7707083963 p7707084233 (by decide +kernel))
private theorem p17011 : Nat.Prime 17011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p14159 : Nat.Prime 14159 :=
  certified_prime (a:=13) (f:=[(2, 1), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p28319 : Nat.Prime 28319 :=
  certified_prime (a:=7) (f:=[(2, 1), (14159, 1)]) (.cons p2 (.cons p14159 .nil)) (by decide +kernel)
private theorem p226553 : Nat.Prime 226553 :=
  certified_prime (a:=3) (f:=[(2, 3), (28319, 1)]) (.cons p2 (.cons p28319 .nil)) (by decide +kernel)
private theorem p7707786167 : Nat.Prime 7707786167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17011, 1), (226553, 1)]) (.cons p2 (.cons p17011 (.cons p226553 .nil))) (by decide +kernel)
private theorem p928649 : Nat.Prime 928649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (23, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p7707786701 : Nat.Prime 7707786701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (83, 1), (928649, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p928649 .nil)))) (by decide +kernel)
private theorem row21947 : Covered 21947 21948 :=
  one (certified_pair (j:=21947) (d:=267) p7707786167 p7707786701 (by decide +kernel))
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p183535441 : Nat.Prime 183535441 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (19, 1), (3659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p3659 .nil)))))) (by decide +kernel)
private theorem p7708488523 : Nat.Prime 7708488523 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (183535441, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p183535441 .nil)))) (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p8429 : Nat.Prime 8429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p7708489081 : Nat.Prime 7708489081 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7621, 1), (8429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7621 (.cons p8429 .nil))))) (by decide +kernel)
private theorem row21948 : Covered 21948 21949 :=
  one (certified_pair (j:=21948) (d:=279) p7708488523 p7708489081 (by decide +kernel))
private theorem p71059 : Nat.Prime 71059 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p911 .nil)))) (by decide +kernel)
private theorem p7709190911 : Nat.Prime 7709190911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (571, 1), (71059, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p571 (.cons p71059 .nil))))) (by decide +kernel)
private theorem p9907 : Nat.Prime 9907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p7709191493 : Nat.Prime 7709191493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (227, 1), (857, 1), (9907, 1)]) (.cons p2 (.cons p227 (.cons p857 (.cons p9907 .nil)))) (by decide +kernel)
private theorem row21949 : Covered 21949 21950 :=
  one (certified_pair (j:=21949) (d:=291) p7709190911 p7709191493 (by decide +kernel))
private theorem p12853 : Nat.Prime 12853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p51413 : Nat.Prime 51413 :=
  certified_prime (a:=2) (f:=[(2, 2), (12853, 1)]) (.cons p2 (.cons p12853 .nil)) (by decide +kernel)
private theorem p7709893481 : Nat.Prime 7709893481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (163, 1), (51413, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p163 (.cons p51413 .nil))))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p275767 : Nat.Prime 275767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (41, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p59 .nil))))) (by decide +kernel)
private theorem p7709893787 : Nat.Prime 7709893787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (1997, 1), (275767, 1)]) (.cons p2 (.cons p7 (.cons p1997 (.cons p275767 .nil)))) (by decide +kernel)
private theorem row21950 : Covered 21950 21951 :=
  one (certified_pair (j:=21950) (d:=153) p7709893481 p7709893787 (by decide +kernel))
private theorem p7710595657 : Nat.Prime 7710595657 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (103, 1), (181, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 (.cons p181 (.cons p907 .nil)))))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p214183237 : Nat.Prime 214183237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3727, 1), (4789, 1)]) (.cons p2 (.cons p3 (.cons p3727 (.cons p4789 .nil)))) (by decide +kernel)
private theorem p1285099423 : Nat.Prime 1285099423 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (214183237, 1)]) (.cons p2 (.cons p3 (.cons p214183237 .nil))) (by decide +kernel)
private theorem p7710596539 : Nat.Prime 7710596539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1285099423, 1)]) (.cons p2 (.cons p3 (.cons p1285099423 .nil))) (by decide +kernel)
private theorem row21951 : Covered 21951 21952 :=
  one (certified_pair (j:=21951) (d:=441) p7710595657 p7710596539 (by decide +kernel))
private theorem p22680289 : Nat.Prime 22680289 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (61, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p7711298261 : Nat.Prime 7711298261 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (5, 1), (17, 1), (22680289, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p22680289 .nil)))) (by decide +kernel)
private theorem p3878923 : Nat.Prime 3878923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (83, 1), (7789, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p7789 .nil)))) (by decide +kernel)
private theorem p3855649463 : Nat.Prime 3855649463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (3878923, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p3878923 .nil)))) (by decide +kernel)
private theorem p7711298927 : Nat.Prime 7711298927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3855649463, 1)]) (.cons p2 (.cons p3855649463 .nil)) (by decide +kernel)
private theorem row21952 : Covered 21952 21953 :=
  one (certified_pair (j:=21952) (d:=333) p7711298261 p7711298927 (by decide +kernel))
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p8783 : Nat.Prime 8783 :=
  certified_prime (a:=5) (f:=[(2, 1), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p7712000981 : Nat.Prime 7712000981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (1021, 1), (8783, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1021 (.cons p8783 .nil))))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p18995077 : Nat.Prime 18995077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (79, 1), (6679, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p6679 .nil)))) (by decide +kernel)
private theorem p7712001263 : Nat.Prime 7712001263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (18995077, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p18995077 .nil)))) (by decide +kernel)
private theorem row21953 : Covered 21953 21954 :=
  one (certified_pair (j:=21953) (d:=141) p7712000981 p7712001263 (by decide +kernel))
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p8663 : Nat.Prime 8663 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p7712703553 : Nat.Prime 7712703553 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (4637, 1), (8663, 1)]) (.cons p2 (.cons p3 (.cons p4637 (.cons p8663 .nil)))) (by decide +kernel)
private theorem p46549 : Nat.Prime 46549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p7712703811 : Nat.Prime 7712703811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (263, 1), (46549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p263 (.cons p46549 .nil)))))) (by decide +kernel)
private theorem row21954 : Covered 21954 21955 :=
  one (certified_pair (j:=21954) (d:=129) p7712703553 p7712703811 (by decide +kernel))
private theorem p60077 : Nat.Prime 60077 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (653, 1)]) (.cons p2 (.cons p23 (.cons p653 .nil))) (by decide +kernel)
private theorem p175304687 : Nat.Prime 175304687 :=
  certified_prime (a:=5) (f:=[(2, 1), (1459, 1), (60077, 1)]) (.cons p2 (.cons p1459 (.cons p60077 .nil))) (by decide +kernel)
private theorem p7713406229 : Nat.Prime 7713406229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (175304687, 1)]) (.cons p2 (.cons p11 (.cons p175304687 .nil))) (by decide +kernel)
private theorem p2161829 : Nat.Prime 2161829 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (5051, 1)]) (.cons p2 (.cons p107 (.cons p5051 .nil))) (by decide +kernel)
private theorem p17294633 : Nat.Prime 17294633 :=
  certified_prime (a:=3) (f:=[(2, 3), (2161829, 1)]) (.cons p2 (.cons p2161829 .nil)) (by decide +kernel)
private theorem p7713406319 : Nat.Prime 7713406319 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (223, 1), (17294633, 1)]) (.cons p2 (.cons p223 (.cons p17294633 .nil))) (by decide +kernel)
private theorem row21955 : Covered 21955 21956 :=
  one (certified_pair (j:=21955) (d:=45) p7713406229 p7713406319 (by decide +kernel))
private theorem p27091 : Nat.Prime 27091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p9915307 : Nat.Prime 9915307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (27091, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p27091 .nil)))) (by decide +kernel)
private theorem p7714108847 : Nat.Prime 7714108847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (389, 1), (9915307, 1)]) (.cons p2 (.cons p389 (.cons p9915307 .nil))) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p21192607 : Nat.Prime 21192607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (331, 1), (3557, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p3557 .nil)))) (by decide +kernel)
private theorem p7714108949 : Nat.Prime 7714108949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (21192607, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p21192607 .nil)))) (by decide +kernel)
private theorem row21956 : Covered 21956 21957 :=
  one (certified_pair (j:=21956) (d:=51) p7714108847 p7714108949 (by decide +kernel))
private theorem p12689 : Nat.Prime 12689 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (61, 1)]) (.cons p2 (.cons p13 (.cons p61 .nil))) (by decide +kernel)
private theorem p13120427 : Nat.Prime 13120427 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (47, 1), (12689, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p12689 .nil)))) (by decide +kernel)
private theorem p7714811077 : Nat.Prime 7714811077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (13120427, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13120427 .nil)))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p7714812031 : Nat.Prime 7714812031 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (2273, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p2273 (.cons p4919 .nil)))))) (by decide +kernel)
private theorem row21957 : Covered 21957 21958 :=
  one (certified_pair (j:=21957) (d:=477) p7714811077 p7714812031 (by decide +kernel))
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p106207 : Nat.Prime 106207 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p571 .nil)))) (by decide +kernel)
private theorem p7715513723 : Nat.Prime 7715513723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (5189, 1), (106207, 1)]) (.cons p2 (.cons p7 (.cons p5189 (.cons p106207 .nil)))) (by decide +kernel)
private theorem p21751 : Nat.Prime 21751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p192887869 : Nat.Prime 192887869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (739, 1), (21751, 1)]) (.cons p2 (.cons p3 (.cons p739 (.cons p21751 .nil)))) (by decide +kernel)
private theorem p7715514761 : Nat.Prime 7715514761 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (5, 1), (192887869, 1)]) (.cons p2 (.cons p5 (.cons p192887869 .nil))) (by decide +kernel)
private theorem row21958 : Covered 21958 21959 :=
  one (certified_pair (j:=21958) (d:=519) p7715513723 p7715514761 (by decide +kernel))
private theorem p6689 : Nat.Prime 6689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p7716216353 : Nat.Prime 7716216353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (13, 1), (47, 1), (59, 1), (6689, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p59 (.cons p6689 .nil))))) (by decide +kernel)
private theorem p21961 : Nat.Prime 21961 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p12649537 : Nat.Prime 12649537 :=
  certified_prime (a:=15) (f:=[(2, 6), (3, 2), (21961, 1)]) (.cons p2 (.cons p3 (.cons p21961 .nil))) (by decide +kernel)
private theorem p7716217571 : Nat.Prime 7716217571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (12649537, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p12649537 .nil)))) (by decide +kernel)
private theorem row21959 : Covered 21959 21960 :=
  one (certified_pair (j:=21959) (d:=609) p7716216353 p7716217571 (by decide +kernel))
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p428717761 : Nat.Prime 428717761 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (61, 1), (7321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p7321 .nil))))) (by decide +kernel)
private theorem p7716919699 : Nat.Prime 7716919699 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (428717761, 1)]) (.cons p2 (.cons p3 (.cons p428717761 .nil))) (by decide +kernel)
private theorem p7716919729 : Nat.Prime 7716919729 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 4), (3, 1), (7, 1), (1549, 1), (14827, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1549 (.cons p14827 .nil))))) (by decide +kernel)
private theorem row21960 : Covered 21960 21961 :=
  one (certified_pair (j:=21960) (d:=15) p7716919699 p7716919729 (by decide +kernel))
private theorem p7717622309 : Nat.Prime 7717622309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (2269, 1), (3361, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p2269 (.cons p3361 .nil))))) (by decide +kernel)
private theorem p82102369 : Nat.Prime 82102369 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (863, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p863 (.cons p991 .nil)))) (by decide +kernel)
private theorem p7717622687 : Nat.Prime 7717622687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (47, 1), (82102369, 1)]) (.cons p2 (.cons p47 (.cons p82102369 .nil))) (by decide +kernel)
private theorem row21961 : Covered 21961 21962 :=
  one (certified_pair (j:=21961) (d:=189) p7717622309 p7717622687 (by decide +kernel))
private theorem p7718324927 : Nat.Prime 7718324927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (4591, 1), (64661, 1)]) (.cons p2 (.cons p13 (.cons p4591 (.cons p64661 .nil)))) (by decide +kernel)
private theorem p31223 : Nat.Prime 31223 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (233, 1)]) (.cons p2 (.cons p67 (.cons p233 .nil))) (by decide +kernel)
private theorem p77183257 : Nat.Prime 77183257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1), (31223, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p31223 .nil)))) (by decide +kernel)
private theorem p7718325701 : Nat.Prime 7718325701 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 2), (77183257, 1)]) (.cons p2 (.cons p5 (.cons p77183257 .nil))) (by decide +kernel)
private theorem row21962 : Covered 21962 21963 :=
  one (certified_pair (j:=21962) (d:=387) p7718324927 p7718325701 (by decide +kernel))
private theorem p7719027703 : Nat.Prime 7719027703 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (223, 1), (277, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p223 (.cons p277 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p40241 : Nat.Prime 40241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p7719028621 : Nat.Prime 7719028621 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (139, 1), (40241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p139 (.cons p40241 .nil)))))) (by decide +kernel)
private theorem row21963 : Covered 21963 21964 :=
  one (certified_pair (j:=21963) (d:=459) p7719027703 p7719028621 (by decide +kernel))
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p13487 : Nat.Prime 13487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (613, 1)]) (.cons p2 (.cons p11 (.cons p613 .nil))) (by decide +kernel)
private theorem p80923 : Nat.Prime 80923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13487, 1)]) (.cons p2 (.cons p3 (.cons p13487 .nil))) (by decide +kernel)
private theorem p551409323 : Nat.Prime 551409323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3407, 1), (80923, 1)]) (.cons p2 (.cons p3407 (.cons p80923 .nil))) (by decide +kernel)
private theorem p7719730523 : Nat.Prime 7719730523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (551409323, 1)]) (.cons p2 (.cons p7 (.cons p551409323 .nil))) (by decide +kernel)
private theorem p6654941 : Nat.Prime 6654941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (83, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p83 (.cons p211 .nil))))) (by decide +kernel)
private theorem p7719731561 : Nat.Prime 7719731561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (6654941, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p6654941 .nil)))) (by decide +kernel)
private theorem row21964 : Covered 21964 21965 :=
  one (certified_pair (j:=21964) (d:=519) p7719730523 p7719731561 (by decide +kernel))
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p86981 : Nat.Prime 86981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4349, 1)]) (.cons p2 (.cons p5 (.cons p4349 .nil))) (by decide +kernel)
private theorem p7720433561 : Nat.Prime 7720433561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (317, 1), (86981, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p317 (.cons p86981 .nil))))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p10253 : Nat.Prime 10253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p233 .nil))) (by decide +kernel)
private theorem p20507 : Nat.Prime 20507 :=
  certified_prime (a:=2) (f:=[(2, 1), (10253, 1)]) (.cons p2 (.cons p10253 .nil)) (by decide +kernel)
private theorem p7720434347 : Nat.Prime 7720434347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (6491, 1), (20507, 1)]) (.cons p2 (.cons p29 (.cons p6491 (.cons p20507 .nil)))) (by decide +kernel)
private theorem row21965 : Covered 21965 21966 :=
  one (certified_pair (j:=21965) (d:=393) p7720433561 p7720434347 (by decide +kernel))
private theorem p11159 : Nat.Prime 11159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (797, 1)]) (.cons p2 (.cons p7 (.cons p797 .nil))) (by decide +kernel)
private theorem p6918581 : Nat.Prime 6918581 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (31, 1), (11159, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p11159 .nil)))) (by decide +kernel)
private theorem p41511487 : Nat.Prime 41511487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6918581, 1)]) (.cons p2 (.cons p3 (.cons p6918581 .nil))) (by decide +kernel)
private theorem p7721136583 : Nat.Prime 7721136583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (41511487, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41511487 .nil)))) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p5066363 : Nat.Prime 5066363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (101, 1), (3583, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p3583 .nil)))) (by decide +kernel)
private theorem p7721137213 : Nat.Prime 7721137213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (127, 1), (5066363, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p5066363 .nil)))) (by decide +kernel)
private theorem row21966 : Covered 21966 21967 :=
  one (certified_pair (j:=21966) (d:=315) p7721136583 p7721137213 (by decide +kernel))
private theorem p303293 : Nat.Prime 303293 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (61, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p113 .nil)))) (by decide +kernel)
private theorem p7721839781 : Nat.Prime 7721839781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (67, 1), (303293, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p67 (.cons p303293 .nil))))) (by decide +kernel)
private theorem p1771877 : Nat.Prime 1771877 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (71, 1), (367, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p367 .nil)))) (by decide +kernel)
private theorem p7721839967 : Nat.Prime 7721839967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2179, 1), (1771877, 1)]) (.cons p2 (.cons p2179 (.cons p1771877 .nil))) (by decide +kernel)
private theorem row21967 : Covered 21967 21968 :=
  one (certified_pair (j:=21967) (d:=93) p7721839781 p7721839967 (by decide +kernel))
private theorem p65445277 : Nat.Prime 65445277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (443, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p443 (.cons p947 .nil))))) (by decide +kernel)
private theorem p7722542687 : Nat.Prime 7722542687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (65445277, 1)]) (.cons p2 (.cons p59 (.cons p65445277 .nil))) (by decide +kernel)
private theorem p6043 : Nat.Prime 6043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p17749 : Nat.Prime 17749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p319483 : Nat.Prime 319483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17749, 1)]) (.cons p2 (.cons p3 (.cons p17749 .nil))) (by decide +kernel)
private theorem p7722543077 : Nat.Prime 7722543077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (6043, 1), (319483, 1)]) (.cons p2 (.cons p6043 (.cons p319483 .nil))) (by decide +kernel)
private theorem row21968 : Covered 21968 21969 :=
  one (certified_pair (j:=21968) (d:=195) p7722542687 p7722543077 (by decide +kernel))
private theorem p19267 : Nat.Prime 19267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p77069 : Nat.Prime 77069 :=
  certified_prime (a:=2) (f:=[(2, 2), (19267, 1)]) (.cons p2 (.cons p19267 .nil)) (by decide +kernel)
private theorem p1078967 : Nat.Prime 1078967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (77069, 1)]) (.cons p2 (.cons p7 (.cons p77069 .nil))) (by decide +kernel)
private theorem p7723245787 : Nat.Prime 7723245787 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (1193, 1), (1078967, 1)]) (.cons p2 (.cons p3 (.cons p1193 (.cons p1078967 .nil)))) (by decide +kernel)
private theorem p37717 : Nat.Prime 37717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p449 .nil)))) (by decide +kernel)
private theorem p678907 : Nat.Prime 678907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37717, 1)]) (.cons p2 (.cons p3 (.cons p37717 .nil))) (by decide +kernel)
private theorem p321801919 : Nat.Prime 321801919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (678907, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p678907 .nil)))) (by decide +kernel)
private theorem p7723246057 : Nat.Prime 7723246057 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (321801919, 1)]) (.cons p2 (.cons p3 (.cons p321801919 .nil))) (by decide +kernel)
private theorem row21969 : Covered 21969 21970 :=
  one (certified_pair (j:=21969) (d:=135) p7723245787 p7723246057 (by decide +kernel))
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p7723948577 : Nat.Prime 7723948577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (103, 1), (313, 1), (7487, 1)]) (.cons p2 (.cons p103 (.cons p313 (.cons p7487 .nil)))) (by decide +kernel)
private theorem p119993 : Nat.Prime 119993 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (283, 1)]) (.cons p2 (.cons p53 (.cons p283 .nil))) (by decide +kernel)
private theorem p7723949411 : Nat.Prime 7723949411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (157, 1), (119993, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p157 (.cons p119993 .nil))))) (by decide +kernel)
private theorem row21970 : Covered 21970 21971 :=
  one (certified_pair (j:=21970) (d:=417) p7723948577 p7723949411 (by decide +kernel))
private theorem p188351 : Nat.Prime 188351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (3767, 1)]) (.cons p2 (.cons p5 (.cons p3767 .nil))) (by decide +kernel)
private theorem p7724651213 : Nat.Prime 7724651213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (10253, 1), (188351, 1)]) (.cons p2 (.cons p10253 (.cons p188351 .nil))) (by decide +kernel)
private theorem p16026251 : Nat.Prime 16026251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (12821, 1)]) (.cons p2 (.cons p5 (.cons p12821 .nil))) (by decide +kernel)
private theorem p7724652983 : Nat.Prime 7724652983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (241, 1), (16026251, 1)]) (.cons p2 (.cons p241 (.cons p16026251 .nil))) (by decide +kernel)
private theorem row21971 : Covered 21971 21972 :=
  one (certified_pair (j:=21971) (d:=885) p7724651213 p7724652983 (by decide +kernel))
private theorem p6257 : Nat.Prime 6257 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (23, 1)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p7725355219 : Nat.Prime 7725355219 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (239, 1), (6257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p239 (.cons p6257 .nil)))))) (by decide +kernel)
private theorem p6547 : Nat.Prime 6547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p7725355249 : Nat.Prime 7725355249 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 1), (13, 1), (31, 1), (61, 1), (6547, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p61 (.cons p6547 .nil)))))) (by decide +kernel)
private theorem row21972 : Covered 21972 21973 :=
  one (certified_pair (j:=21972) (d:=15) p7725355219 p7725355249 (by decide +kernel))
private theorem p290497 : Nat.Prime 290497 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p7726058213 : Nat.Prime 7726058213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (109, 1), (290497, 1)]) (.cons p2 (.cons p61 (.cons p109 (.cons p290497 .nil)))) (by decide +kernel)
private theorem p22691 : Nat.Prime 22691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2269, 1)]) (.cons p2 (.cons p5 (.cons p2269 .nil))) (by decide +kernel)
private theorem p7726058591 : Nat.Prime 7726058591 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (5, 1), (79, 1), (431, 1), (22691, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p431 (.cons p22691 .nil))))) (by decide +kernel)
private theorem row21973 : Covered 21973 21974 :=
  one (certified_pair (j:=21973) (d:=189) p7726058213 p7726058591 (by decide +kernel))
private theorem p765329 : Nat.Prime 765329 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (1543, 1)]) (.cons p2 (.cons p31 (.cons p1543 .nil))) (by decide +kernel)
private theorem p3863380793 : Nat.Prime 3863380793 :=
  certified_prime (a:=3) (f:=[(2, 3), (631, 1), (765329, 1)]) (.cons p2 (.cons p631 (.cons p765329 .nil))) (by decide +kernel)
private theorem p7726761587 : Nat.Prime 7726761587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3863380793, 1)]) (.cons p2 (.cons p3863380793 .nil)) (by decide +kernel)
private theorem p3630997 : Nat.Prime 3630997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (17, 2), (349, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p349 .nil)))) (by decide +kernel)
private theorem p7726761617 : Nat.Prime 7726761617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (3630997, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p3630997 .nil)))) (by decide +kernel)
private theorem row21974 : Covered 21974 21975 :=
  one (certified_pair (j:=21974) (d:=15) p7726761587 p7726761617 (by decide +kernel))
private theorem p23201 : Nat.Prime 23201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p55511 : Nat.Prime 55511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p61 .nil))))) (by decide +kernel)
private theorem p7727464267 : Nat.Prime 7727464267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23201, 1), (55511, 1)]) (.cons p2 (.cons p3 (.cons p23201 (.cons p55511 .nil)))) (by decide +kernel)
private theorem p12879109 : Nat.Prime 12879109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (11, 1), (37, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p293 .nil))))) (by decide +kernel)
private theorem p7727465401 : Nat.Prime 7727465401 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 1), (5, 2), (12879109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12879109 .nil)))) (by decide +kernel)
private theorem row21975 : Covered 21975 21976 :=
  one (certified_pair (j:=21975) (d:=567) p7727464267 p7727465401 (by decide +kernel))
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p7728167639 : Nat.Prime 7728167639 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (941, 1), (971, 1), (4229, 1)]) (.cons p2 (.cons p941 (.cons p971 (.cons p4229 .nil)))) (by decide +kernel)
private theorem p90971 : Nat.Prime 90971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p827 .nil)))) (by decide +kernel)
private theorem p47122979 : Nat.Prime 47122979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (37, 1), (90971, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p90971 .nil)))) (by decide +kernel)
private theorem p7728168557 : Nat.Prime 7728168557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (47122979, 1)]) (.cons p2 (.cons p41 (.cons p47122979 .nil))) (by decide +kernel)
private theorem row21976 : Covered 21976 21977 :=
  one (certified_pair (j:=21976) (d:=459) p7728167639 p7728168557 (by decide +kernel))
private theorem p1613543 : Nat.Prime 1613543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (5011, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p5011 .nil)))) (by decide +kernel)
private theorem p7728870971 : Nat.Prime 7728870971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (479, 1), (1613543, 1)]) (.cons p2 (.cons p5 (.cons p479 (.cons p1613543 .nil)))) (by decide +kernel)
private theorem p1898053 : Nat.Prime 1898053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (23, 3)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7728871817 : Nat.Prime 7728871817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (509, 1), (1898053, 1)]) (.cons p2 (.cons p509 (.cons p1898053 .nil))) (by decide +kernel)
private theorem row21977 : Covered 21977 21978 :=
  one (certified_pair (j:=21977) (d:=423) p7728870971 p7728871817 (by decide +kernel))
private theorem p323359 : Nat.Prime 323359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (7699, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7699 .nil)))) (by decide +kernel)
private theorem p7760617 : Nat.Prime 7760617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (323359, 1)]) (.cons p2 (.cons p3 (.cons p323359 .nil))) (by decide +kernel)
private theorem p7729574533 : Nat.Prime 7729574533 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (83, 1), (7760617, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p7760617 .nil)))) (by decide +kernel)
private theorem p11863 : Nat.Prime 11863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (659, 1)]) (.cons p2 (.cons p3 (.cons p659 .nil))) (by decide +kernel)
private theorem p7729574911 : Nat.Prime 7729574911 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (587, 1), (11863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p587 (.cons p11863 .nil)))))) (by decide +kernel)
private theorem row21978 : Covered 21978 21979 :=
  one (certified_pair (j:=21978) (d:=189) p7729574533 p7729574911 (by decide +kernel))
private theorem p647861 : Nat.Prime 647861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p24618719 : Nat.Prime 24618719 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (647861, 1)]) (.cons p2 (.cons p19 (.cons p647861 .nil))) (by decide +kernel)
private theorem p7730277767 : Nat.Prime 7730277767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (157, 1), (24618719, 1)]) (.cons p2 (.cons p157 (.cons p24618719 .nil))) (by decide +kernel)
private theorem p66640331 : Nat.Prime 66640331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (233, 1), (773, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p233 (.cons p773 .nil))))) (by decide +kernel)
private theorem p7730278397 : Nat.Prime 7730278397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (66640331, 1)]) (.cons p2 (.cons p29 (.cons p66640331 .nil))) (by decide +kernel)
private theorem row21979 : Covered 21979 21980 :=
  one (certified_pair (j:=21979) (d:=315) p7730277767 p7730278397 (by decide +kernel))
private theorem p7730981009 : Nat.Prime 7730981009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (29, 1), (43, 1), (233, 1), (1663, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p233 (.cons p1663 .nil))))) (by decide +kernel)
private theorem p16661599 : Nat.Prime 16661599 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (17, 1), (379, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p379 (.cons p431 .nil))))) (by decide +kernel)
private theorem p3865490969 : Nat.Prime 3865490969 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (16661599, 1)]) (.cons p2 (.cons p29 (.cons p16661599 .nil))) (by decide +kernel)
private theorem p7730981939 : Nat.Prime 7730981939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3865490969, 1)]) (.cons p2 (.cons p3865490969 .nil)) (by decide +kernel)
private theorem row21980 : Covered 21980 21981 :=
  one (certified_pair (j:=21980) (d:=465) p7730981009 p7730981939 (by decide +kernel))
private theorem p230233 : Nat.Prime 230233 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (53, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p181 .nil)))) (by decide +kernel)
private theorem p7731684607 : Nat.Prime 7731684607 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (193, 1), (230233, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p193 (.cons p230233 .nil))))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p7731685189 : Nat.Prime 7731685189 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (179, 1), (953, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p953 (.cons p1259 .nil))))) (by decide +kernel)
private theorem row21981 : Covered 21981 21982 :=
  one (certified_pair (j:=21981) (d:=291) p7731684607 p7731685189 (by decide +kernel))
private theorem p4967 : Nat.Prime 4967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p191 .nil))) (by decide +kernel)
private theorem p29803 : Nat.Prime 29803 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (4967, 1)]) (.cons p2 (.cons p3 (.cons p4967 .nil))) (by decide +kernel)
private theorem p7732388351 : Nat.Prime 7732388351 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (5189, 1), (29803, 1)]) (.cons p2 (.cons p5 (.cons p5189 (.cons p29803 .nil)))) (by decide +kernel)
private theorem p7732388357 : Nat.Prime 7732388357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (11, 2), (571, 2)]) (.cons p2 (.cons p7 (.cons p11 (.cons p571 .nil)))) (by decide +kernel)
private theorem row21982 : Covered 21982 21983 :=
  one (certified_pair (j:=21982) (d:=3) p7732388351 p7732388357 (by decide +kernel))
private theorem p266291 : Nat.Prime 266291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (859, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p859 .nil)))) (by decide +kernel)
private theorem p35150413 : Nat.Prime 35150413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (266291, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p266291 .nil)))) (by decide +kernel)
private theorem p7733090861 : Nat.Prime 7733090861 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (35150413, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p35150413 .nil)))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p42489521 : Nat.Prime 42489521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (139, 1), (3821, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p3821 .nil)))) (by decide +kernel)
private theorem p7733092823 : Nat.Prime 7733092823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (42489521, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p42489521 .nil)))) (by decide +kernel)
private theorem row21983 : Covered 21983 21984 :=
  one (certified_pair (j:=21983) (d:=981) p7733090861 p7733092823 (by decide +kernel))
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p63671 : Nat.Prime 63671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (6367, 1)]) (.cons p2 (.cons p5 (.cons p6367 .nil))) (by decide +kernel)
private theorem p127343 : Nat.Prime 127343 :=
  certified_prime (a:=5) (f:=[(2, 1), (63671, 1)]) (.cons p2 (.cons p63671 .nil)) (by decide +kernel)
private theorem p7733795077 : Nat.Prime 7733795077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (241, 1), (127343, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 (.cons p127343 .nil))))) (by decide +kernel)
private theorem p38329 : Nat.Prime 38329 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p1597 .nil))) (by decide +kernel)
private theorem p7733795647 : Nat.Prime 7733795647 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (33629, 1), (38329, 1)]) (.cons p2 (.cons p3 (.cons p33629 (.cons p38329 .nil)))) (by decide +kernel)
private theorem row21984 : Covered 21984 21985 :=
  one (certified_pair (j:=21984) (d:=285) p7733795077 p7733795647 (by decide +kernel))
private theorem p23580787 : Nat.Prime 23580787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (131, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p131 (.cons p1579 .nil))))) (by decide +kernel)
private theorem p7734498137 : Nat.Prime 7734498137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (41, 1), (23580787, 1)]) (.cons p2 (.cons p41 (.cons p23580787 .nil))) (by decide +kernel)
private theorem p14249 : Nat.Prime 14249 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (137, 1)]) (.cons p2 (.cons p13 (.cons p137 .nil))) (by decide +kernel)
private theorem p7734499691 : Nat.Prime 7734499691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (31, 1), (103, 1), (14249, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 (.cons p103 (.cons p14249 .nil)))))) (by decide +kernel)
private theorem row21985 : Covered 21985 21986 :=
  one (certified_pair (j:=21985) (d:=777) p7734498137 p7734499691 (by decide +kernel))
private theorem p177739 : Nat.Prime 177739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (2693, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2693 .nil)))) (by decide +kernel)
private theorem p7109561 : Nat.Prime 7109561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (177739, 1)]) (.cons p2 (.cons p5 (.cons p177739 .nil))) (by decide +kernel)
private theorem p7735202369 : Nat.Prime 7735202369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (17, 1), (7109561, 1)]) (.cons p2 (.cons p17 (.cons p7109561 .nil))) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p53479 : Nat.Prime 53479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p120862541 : Nat.Prime 120862541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (113, 1), (53479, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p53479 .nil)))) (by decide +kernel)
private theorem p3867601313 : Nat.Prime 3867601313 :=
  certified_prime (a:=3) (f:=[(2, 5), (120862541, 1)]) (.cons p2 (.cons p120862541 .nil)) (by decide +kernel)
private theorem p7735202627 : Nat.Prime 7735202627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3867601313, 1)]) (.cons p2 (.cons p3867601313 .nil)) (by decide +kernel)
private theorem row21986 : Covered 21986 21987 :=
  one (certified_pair (j:=21986) (d:=129) p7735202369 p7735202627 (by decide +kernel))
private theorem p7735905937 : Nat.Prime 7735905937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (19, 1), (401, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p401 (.cons p641 .nil)))))) (by decide +kernel)
private theorem p36837649 : Nat.Prime 36837649 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (349, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p733 .nil)))) (by decide +kernel)
private theorem p7735906291 : Nat.Prime 7735906291 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (36837649, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p36837649 .nil))))) (by decide +kernel)
private theorem row21987 : Covered 21987 21988 :=
  one (certified_pair (j:=21987) (d:=177) p7735905937 p7735906291 (by decide +kernel))
private theorem p83773 : Nat.Prime 83773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p2010553 : Nat.Prime 2010553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83773, 1)]) (.cons p2 (.cons p3 (.cons p83773 .nil))) (by decide +kernel)
private theorem p8042213 : Nat.Prime 8042213 :=
  certified_prime (a:=2) (f:=[(2, 2), (2010553, 1)]) (.cons p2 (.cons p2010553 .nil)) (by decide +kernel)
private theorem p7736608907 : Nat.Prime 7736608907 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (37, 1), (8042213, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p8042213 .nil)))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p89189 : Nat.Prime 89189 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2027, 1)]) (.cons p2 (.cons p11 (.cons p2027 .nil))) (by decide +kernel)
private theorem p7736610617 : Nat.Prime 7736610617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (1549, 1), (89189, 1)]) (.cons p2 (.cons p7 (.cons p1549 (.cons p89189 .nil)))) (by decide +kernel)
private theorem row21988 : Covered 21988 21989 :=
  one (certified_pair (j:=21988) (d:=855) p7736608907 p7736610617 (by decide +kernel))
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p7737313121 : Nat.Prime 7737313121 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 1), (53, 1), (83, 1), (10993, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p83 (.cons p10993 .nil))))) (by decide +kernel)
private theorem p7737313763 : Nat.Prime 7737313763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (991, 1), (1669, 1), (2339, 1)]) (.cons p2 (.cons p991 (.cons p1669 (.cons p2339 .nil)))) (by decide +kernel)
private theorem row21989 : Covered 21989 21990 :=
  one (certified_pair (j:=21989) (d:=321) p7737313121 p7737313763 (by decide +kernel))
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p429889841 : Nat.Prime 429889841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (733, 1), (7331, 1)]) (.cons p2 (.cons p5 (.cons p733 (.cons p7331 .nil)))) (by decide +kernel)
private theorem p7738017139 : Nat.Prime 7738017139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (429889841, 1)]) (.cons p2 (.cons p3 (.cons p429889841 .nil))) (by decide +kernel)
private theorem p23029813 : Nat.Prime 23029813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (13, 1), (47, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p349 .nil))))) (by decide +kernel)
private theorem p7738017169 : Nat.Prime 7738017169 :=
  certified_prime_with_fuel (fuel:=33) (a:=37) (f:=[(2, 4), (3, 1), (7, 1), (23029813, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23029813 .nil)))) (by decide +kernel)
private theorem row21990 : Covered 21990 21991 :=
  one (certified_pair (j:=21990) (d:=15) p7738017139 p7738017169 (by decide +kernel))
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p8231 : Nat.Prime 8231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p823 .nil))) (by decide +kernel)
private theorem p175880009 : Nat.Prime 175880009 :=
  certified_prime (a:=3) (f:=[(2, 3), (2671, 1), (8231, 1)]) (.cons p2 (.cons p2671 (.cons p8231 .nil))) (by decide +kernel)
private theorem p7738720397 : Nat.Prime 7738720397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (175880009, 1)]) (.cons p2 (.cons p11 (.cons p175880009 .nil))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p635363 : Nat.Prime 635363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (3491, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p3491 .nil)))) (by decide +kernel)
private theorem p133426231 : Nat.Prime 133426231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (635363, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p635363 .nil))))) (by decide +kernel)
private theorem p7738721399 : Nat.Prime 7738721399 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (29, 1), (133426231, 1)]) (.cons p2 (.cons p29 (.cons p133426231 .nil))) (by decide +kernel)
private theorem row21991 : Covered 21991 21992 :=
  one (certified_pair (j:=21991) (d:=501) p7738720397 p7738721399 (by decide +kernel))
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p7739424089 : Nat.Prime 7739424089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (37, 1), (311, 1), (7643, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p311 (.cons p7643 .nil))))) (by decide +kernel)
private theorem p9235591 : Nat.Prime 9235591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (17, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p199 .nil))))))) (by decide +kernel)
private theorem p7739425259 : Nat.Prime 7739425259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (419, 1), (9235591, 1)]) (.cons p2 (.cons p419 (.cons p9235591 .nil))) (by decide +kernel)
private theorem row21992 : Covered 21992 21993 :=
  one (certified_pair (j:=21992) (d:=585) p7739424089 p7739425259 (by decide +kernel))
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p13337 : Nat.Prime 13337 :=
  certified_prime (a:=3) (f:=[(2, 3), (1667, 1)]) (.cons p2 (.cons p1667 .nil)) (by decide +kernel)
private theorem p7740127951 : Nat.Prime 7740127951 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1), (73, 1), (13337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p73 (.cons p13337 .nil)))))) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p7740129013 : Nat.Prime 7740129013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (37, 1), (47, 1), (4817, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p37 (.cons p47 (.cons p4817 .nil))))))) (by decide +kernel)
private theorem row21993 : Covered 21993 21994 :=
  one (certified_pair (j:=21993) (d:=531) p7740127951 p7740129013 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p193763 : Nat.Prime 193763 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (5099, 1)]) (.cons p2 (.cons p19 (.cons p5099 .nil))) (by decide +kernel)
private theorem p7740831851 : Nat.Prime 7740831851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (47, 1), (193763, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p47 (.cons p193763 .nil))))) (by decide +kernel)
private theorem p69427 : Nat.Prime 69427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p7740832793 : Nat.Prime 7740832793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (181, 1), (69427, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p181 (.cons p69427 .nil))))) (by decide +kernel)
private theorem row21994 : Covered 21994 21995 :=
  one (certified_pair (j:=21994) (d:=471) p7740831851 p7740832793 (by decide +kernel))
private theorem p7741536161 : Nat.Prime 7741536161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (17, 1), (53, 1), (83, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 (.cons p83 (.cons p647 .nil)))))) (by decide +kernel)
private theorem p44531 : Nat.Prime 44531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p73 .nil)))) (by decide +kernel)
private theorem p86923 : Nat.Prime 86923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p439 .nil)))) (by decide +kernel)
private theorem p7741536227 : Nat.Prime 7741536227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (44531, 1), (86923, 1)]) (.cons p2 (.cons p44531 (.cons p86923 .nil))) (by decide +kernel)
private theorem row21995 : Covered 21995 21996 :=
  one (certified_pair (j:=21995) (d:=33) p7741536161 p7741536227 (by decide +kernel))
private theorem p26227 : Nat.Prime 26227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p262271 : Nat.Prime 262271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (26227, 1)]) (.cons p2 (.cons p5 (.cons p26227 .nil))) (by decide +kernel)
private theorem p107531111 : Nat.Prime 107531111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41, 1), (262271, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p262271 .nil)))) (by decide +kernel)
private theorem p7742239993 : Nat.Prime 7742239993 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (107531111, 1)]) (.cons p2 (.cons p3 (.cons p107531111 .nil))) (by decide +kernel)
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p337529 : Nat.Prime 337529 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (1361, 1)]) (.cons p2 (.cons p31 (.cons p1361 .nil))) (by decide +kernel)
private theorem p7742240203 : Nat.Prime 7742240203 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 1), (3823, 1), (337529, 1)]) (.cons p2 (.cons p3 (.cons p3823 (.cons p337529 .nil)))) (by decide +kernel)
private theorem row21996 : Covered 21996 21997 :=
  one (certified_pair (j:=21996) (d:=105) p7742239993 p7742240203 (by decide +kernel))
private theorem p79811 : Nat.Prime 79811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p347 .nil)))) (by decide +kernel)
private theorem p7742943977 : Nat.Prime 7742943977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (67, 1), (181, 1), (79811, 1)]) (.cons p2 (.cons p67 (.cons p181 (.cons p79811 .nil)))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p7742944091 : Nat.Prime 7742944091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (1877, 1), (1901, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p1877 (.cons p1901 .nil)))))) (by decide +kernel)
private theorem row21997 : Covered 21997 21998 :=
  one (certified_pair (j:=21997) (d:=57) p7742943977 p7742944091 (by decide +kernel))
private theorem p3770033 : Nat.Prime 3770033 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (41, 1), (821, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p821 .nil)))) (by decide +kernel)
private theorem p7743647783 : Nat.Prime 7743647783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (79, 1), (3770033, 1)]) (.cons p2 (.cons p13 (.cons p79 (.cons p3770033 .nil)))) (by decide +kernel)
private theorem p5028343 : Nat.Prime 5028343 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (47, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p1621 .nil))))) (by decide +kernel)
private theorem p7743648221 : Nat.Prime 7743648221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (5028343, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p5028343 .nil))))) (by decide +kernel)
private theorem row21998 : Covered 21998 21999 :=
  one (certified_pair (j:=21998) (d:=219) p7743647783 p7743648221 (by decide +kernel))
private theorem p58669333 : Nat.Prime 58669333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1), (18041, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p18041 .nil)))) (by decide +kernel)
private theorem p7744351957 : Nat.Prime 7744351957 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (58669333, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p58669333 .nil)))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p1290725341 : Nat.Prime 1290725341 :=
  certified_prime (a:=26) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (389, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p389 (.cons p3253 .nil)))))) (by decide +kernel)
private theorem p7744352047 : Nat.Prime 7744352047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1290725341, 1)]) (.cons p2 (.cons p3 (.cons p1290725341 .nil))) (by decide +kernel)
private theorem row21999 : Covered 21999 22000 :=
  one (certified_pair (j:=21999) (d:=45) p7744351957 p7744352047 (by decide +kernel))
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p28019 : Nat.Prime 28019 :=
  certified_prime (a:=2) (f:=[(2, 1), (14009, 1)]) (.cons p2 (.cons p14009 .nil)) (by decide +kernel)
private theorem p56039 : Nat.Prime 56039 :=
  certified_prime (a:=7) (f:=[(2, 1), (28019, 1)]) (.cons p2 (.cons p28019 .nil)) (by decide +kernel)
private theorem p448313 : Nat.Prime 448313 :=
  certified_prime (a:=3) (f:=[(2, 3), (56039, 1)]) (.cons p2 (.cons p56039 .nil)) (by decide +kernel)
private theorem p7745055389 : Nat.Prime 7745055389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (617, 1), (448313, 1)]) (.cons p2 (.cons p7 (.cons p617 (.cons p448313 .nil)))) (by decide +kernel)
private theorem p6574751 : Nat.Prime 6574751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (13, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p7745056679 : Nat.Prime 7745056679 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (19, 1), (31, 1), (6574751, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p6574751 .nil)))) (by decide +kernel)
private theorem row22000 : Covered 22000 22001 :=
  one (certified_pair (j:=22000) (d:=645) p7745055389 p7745056679 (by decide +kernel))
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p6631643 : Nat.Prime 6631643 :=
  certified_prime (a:=2) (f:=[(2, 1), (557, 1), (5953, 1)]) (.cons p2 (.cons p557 (.cons p5953 .nil))) (by decide +kernel)
private theorem p3872879513 : Nat.Prime 3872879513 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (6631643, 1)]) (.cons p2 (.cons p73 (.cons p6631643 .nil))) (by decide +kernel)
private theorem p7745759027 : Nat.Prime 7745759027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3872879513, 1)]) (.cons p2 (.cons p3872879513 .nil)) (by decide +kernel)
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p484110073 : Nat.Prime 484110073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (23, 1), (37, 1), (7901, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p7901 .nil))))) (by decide +kernel)
private theorem p7745761169 : Nat.Prime 7745761169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (484110073, 1)]) (.cons p2 (.cons p484110073 .nil)) (by decide +kernel)
private theorem row22001 : Covered 22001 22002 :=
  one (certified_pair (j:=22001) (d:=1071) p7745759027 p7745761169 (by decide +kernel))
private theorem p246577 : Nat.Prime 246577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p467 .nil)))) (by decide +kernel)
private theorem p8383619 : Nat.Prime 8383619 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (246577, 1)]) (.cons p2 (.cons p17 (.cons p246577 .nil))) (by decide +kernel)
private theorem p7746463957 : Nat.Prime 7746463957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (8383619, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p8383619 .nil))))) (by decide +kernel)
private theorem p28690609 : Nat.Prime 28690609 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (163, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p163 (.cons p193 .nil))))) (by decide +kernel)
private theorem p7746464431 : Nat.Prime 7746464431 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (28690609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p28690609 .nil)))) (by decide +kernel)
private theorem row22002 : Covered 22002 22003 :=
  one (certified_pair (j:=22002) (d:=237) p7746463957 p7746464431 (by decide +kernel))
private theorem p7747167377 : Nat.Prime 7747167377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (17, 1), (1171, 1), (1871, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p1171 (.cons p1871 .nil))))) (by decide +kernel)
private theorem p124954343 : Nat.Prime 124954343 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (197, 1), (3821, 1)]) (.cons p2 (.cons p83 (.cons p197 (.cons p3821 .nil)))) (by decide +kernel)
private theorem p7747169267 : Nat.Prime 7747169267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (124954343, 1)]) (.cons p2 (.cons p31 (.cons p124954343 .nil))) (by decide +kernel)
private theorem row22003 : Covered 22003 22004 :=
  one (certified_pair (j:=22003) (d:=945) p7747167377 p7747169267 (by decide +kernel))
private theorem p44983 : Nat.Prime 44983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7747871921 : Nat.Prime 7747871921 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (2153, 1), (44983, 1)]) (.cons p2 (.cons p5 (.cons p2153 (.cons p44983 .nil)))) (by decide +kernel)
private theorem p7747873043 : Nat.Prime 7747873043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (13, 1), (43, 1), (233, 1), (607, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p43 (.cons p233 (.cons p607 .nil)))))) (by decide +kernel)
private theorem row22004 : Covered 22004 22005 :=
  one (certified_pair (j:=22004) (d:=561) p7747871921 p7747873043 (by decide +kernel))
private theorem p7748576581 : Nat.Prime 7748576581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (101, 1), (173, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p101 (.cons p173 (.cons p389 .nil))))))) (by decide +kernel)
private theorem p1336883 : Nat.Prime 1336883 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (3359, 1)]) (.cons p2 (.cons p199 (.cons p3359 .nil))) (by decide +kernel)
private theorem p2673767 : Nat.Prime 2673767 :=
  certified_prime (a:=5) (f:=[(2, 1), (1336883, 1)]) (.cons p2 (.cons p1336883 .nil)) (by decide +kernel)
private theorem p7748576767 : Nat.Prime 7748576767 :=
  certified_prime_with_fuel (fuel:=33) (a:=33) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (2673767, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p2673767 .nil))))) (by decide +kernel)
private theorem row22005 : Covered 22005 22006 :=
  one (certified_pair (j:=22005) (d:=93) p7748576581 p7748576767 (by decide +kernel))
private theorem p24359 : Nat.Prime 24359 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (641, 1)]) (.cons p2 (.cons p19 (.cons p641 .nil))) (by decide +kernel)
private theorem p7749279953 : Nat.Prime 7749279953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (59, 1), (337, 1), (24359, 1)]) (.cons p2 (.cons p59 (.cons p337 (.cons p24359 .nil)))) (by decide +kernel)
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p7749281843 : Nat.Prime 7749281843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (461, 1), (1013, 1), (8297, 1)]) (.cons p2 (.cons p461 (.cons p1013 (.cons p8297 .nil)))) (by decide +kernel)
private theorem row22006 : Covered 22006 22007 :=
  one (certified_pair (j:=22006) (d:=945) p7749279953 p7749281843 (by decide +kernel))
private theorem p67349 : Nat.Prime 67349 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (149, 1)]) (.cons p2 (.cons p113 (.cons p149 .nil))) (by decide +kernel)
private theorem p31249937 : Nat.Prime 31249937 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (67349, 1)]) (.cons p2 (.cons p29 (.cons p67349 .nil))) (by decide +kernel)
private theorem p7749984377 : Nat.Prime 7749984377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (31, 1), (31249937, 1)]) (.cons p2 (.cons p31 (.cons p31249937 .nil))) (by decide +kernel)
private theorem p20177 : Nat.Prime 20177 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (97, 1)]) (.cons p2 (.cons p13 (.cons p97 .nil))) (by decide +kernel)
private theorem p33695591 : Nat.Prime 33695591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (167, 1), (20177, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p20177 .nil)))) (by decide +kernel)
private theorem p7749985931 : Nat.Prime 7749985931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (33695591, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p33695591 .nil)))) (by decide +kernel)
private theorem row22007 : Covered 22007 22008 :=
  one (certified_pair (j:=22007) (d:=777) p7749984377 p7749985931 (by decide +kernel))
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p113453 : Nat.Prime 113453 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (251, 1)]) (.cons p2 (.cons p113 (.cons p251 .nil))) (by decide +kernel)
private theorem p226907 : Nat.Prime 226907 :=
  certified_prime (a:=2) (f:=[(2, 1), (113453, 1)]) (.cons p2 (.cons p113453 .nil)) (by decide +kernel)
private theorem p7750689307 : Nat.Prime 7750689307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5693, 1), (226907, 1)]) (.cons p2 (.cons p3 (.cons p5693 (.cons p226907 .nil)))) (by decide +kernel)
private theorem p46135057 : Nat.Prime 46135057 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (11, 1), (23, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p29 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p7750689577 : Nat.Prime 7750689577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (46135057, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p46135057 .nil)))) (by decide +kernel)
private theorem row22008 : Covered 22008 22009 :=
  one (certified_pair (j:=22008) (d:=135) p7750689307 p7750689577 (by decide +kernel))
private theorem p7751393207 : Nat.Prime 7751393207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (233, 1), (283, 1), (1109, 1)]) (.cons p2 (.cons p53 (.cons p233 (.cons p283 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p54581 : Nat.Prime 54581 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (2729, 1)]) (.cons p2 (.cons p5 (.cons p2729 .nil))) (by decide +kernel)
private theorem p436649 : Nat.Prime 436649 :=
  certified_prime (a:=3) (f:=[(2, 3), (54581, 1)]) (.cons p2 (.cons p54581 .nil)) (by decide +kernel)
private theorem p6113087 : Nat.Prime 6113087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (436649, 1)]) (.cons p2 (.cons p7 (.cons p436649 .nil))) (by decide +kernel)
private theorem p7751394317 : Nat.Prime 7751394317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (317, 1), (6113087, 1)]) (.cons p2 (.cons p317 (.cons p6113087 .nil))) (by decide +kernel)
private theorem row22009 : Covered 22009 22010 :=
  one (certified_pair (j:=22009) (d:=555) p7751393207 p7751394317 (by decide +kernel))
private theorem p27631 : Nat.Prime 27631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p307 .nil)))) (by decide +kernel)
private theorem p7752098099 : Nat.Prime 7752098099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (151, 1), (929, 1), (27631, 1)]) (.cons p2 (.cons p151 (.cons p929 (.cons p27631 .nil)))) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p443281 : Nat.Prime 443281 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1847 .nil)))) (by decide +kernel)
private theorem p7752098129 : Nat.Prime 7752098129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (1093, 1), (443281, 1)]) (.cons p2 (.cons p1093 (.cons p443281 .nil))) (by decide +kernel)
private theorem row22010 : Covered 22010 22011 :=
  one (certified_pair (j:=22010) (d:=15) p7752098099 p7752098129 (by decide +kernel))
private theorem p5749 : Nat.Prime 5749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p1292133743 : Nat.Prime 1292133743 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (1031, 1), (5749, 1)]) (.cons p2 (.cons p109 (.cons p1031 (.cons p5749 .nil)))) (by decide +kernel)
private theorem p7752802459 : Nat.Prime 7752802459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1292133743, 1)]) (.cons p2 (.cons p3 (.cons p1292133743 .nil))) (by decide +kernel)
private theorem p7752802537 : Nat.Prime 7752802537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (113, 1), (56053, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 (.cons p56053 .nil))))) (by decide +kernel)
private theorem row22011 : Covered 22011 22012 :=
  one (certified_pair (j:=22011) (d:=39) p7752802459 p7752802537 (by decide +kernel))
private theorem p54497 : Nat.Prime 54497 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p7753506179 : Nat.Prime 7753506179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (223, 1), (54497, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p223 (.cons p54497 .nil))))) (by decide +kernel)
private theorem p7753507649 : Nat.Prime 7753507649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (229, 1), (529033, 1)]) (.cons p2 (.cons p229 (.cons p529033 .nil))) (by decide +kernel)
private theorem row22012 : Covered 22012 22013 :=
  one (certified_pair (j:=22012) (d:=735) p7753506179 p7753507649 (by decide +kernel))
private theorem p7754211221 : Nat.Prime 7754211221 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (331, 1), (8807, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p331 (.cons p8807 .nil)))))) (by decide +kernel)
private theorem p3877105751 : Nat.Prime 3877105751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (43, 1), (67, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p67 (.cons p769 .nil)))))) (by decide +kernel)
private theorem p7754211503 : Nat.Prime 7754211503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3877105751, 1)]) (.cons p2 (.cons p3877105751 .nil)) (by decide +kernel)
private theorem row22013 : Covered 22013 22014 :=
  one (certified_pair (j:=22013) (d:=141) p7754211221 p7754211503 (by decide +kernel))
private theorem p49331 : Nat.Prime 49331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4933, 1)]) (.cons p2 (.cons p5 (.cons p4933 .nil))) (by decide +kernel)
private theorem p98663 : Nat.Prime 98663 :=
  certified_prime (a:=5) (f:=[(2, 1), (49331, 1)]) (.cons p2 (.cons p49331 .nil)) (by decide +kernel)
private theorem p1973261 : Nat.Prime 1973261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (98663, 1)]) (.cons p2 (.cons p5 (.cons p98663 .nil))) (by decide +kernel)
private theorem p7754915731 : Nat.Prime 7754915731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1), (1973261, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p1973261 .nil))))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p7693369 : Nat.Prime 7693369 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (131, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p2447 .nil)))) (by decide +kernel)
private theorem p7754915953 : Nat.Prime 7754915953 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 2), (7, 1), (7693369, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7693369 .nil)))) (by decide +kernel)
private theorem row22014 : Covered 22014 22015 :=
  one (certified_pair (j:=22014) (d:=111) p7754915731 p7754915953 (by decide +kernel))
private theorem p13597 : Nat.Prime 13597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p47290367 : Nat.Prime 47290367 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (47, 1), (13597, 1)]) (.cons p2 (.cons p37 (.cons p47 (.cons p13597 .nil)))) (by decide +kernel)
private theorem p7755620189 : Nat.Prime 7755620189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (47290367, 1)]) (.cons p2 (.cons p41 (.cons p47290367 .nil))) (by decide +kernel)
private theorem p125707 : Nat.Prime 125707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p73 .nil))))) (by decide +kernel)
private theorem p8045249 : Nat.Prime 8045249 :=
  certified_prime (a:=3) (f:=[(2, 6), (125707, 1)]) (.cons p2 (.cons p125707 .nil)) (by decide +kernel)
private theorem p16090499 : Nat.Prime 16090499 :=
  certified_prime (a:=2) (f:=[(2, 1), (8045249, 1)]) (.cons p2 (.cons p8045249 .nil)) (by decide +kernel)
private theorem p7755620519 : Nat.Prime 7755620519 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (241, 1), (16090499, 1)]) (.cons p2 (.cons p241 (.cons p16090499 .nil))) (by decide +kernel)
private theorem row22015 : Covered 22015 22016 :=
  one (certified_pair (j:=22015) (d:=165) p7755620189 p7755620519 (by decide +kernel))

theorem block21504 : Covered 21504 22016 :=
  (join (join (join (join (join (join (join (join (join row21504 row21505) (join row21506 row21507)) (join (join row21508 row21509) (join row21510 row21511))) (join (join (join row21512 row21513) (join row21514 row21515)) (join (join row21516 row21517) (join row21518 row21519)))) (join (join (join (join row21520 row21521) (join row21522 row21523)) (join (join row21524 row21525) (join row21526 row21527))) (join (join (join row21528 row21529) (join row21530 row21531)) (join (join row21532 row21533) (join row21534 row21535))))) (join (join (join (join (join row21536 row21537) (join row21538 row21539)) (join (join row21540 row21541) (join row21542 row21543))) (join (join (join row21544 row21545) (join row21546 row21547)) (join (join row21548 row21549) (join row21550 row21551)))) (join (join (join (join row21552 row21553) (join row21554 row21555)) (join (join row21556 row21557) (join row21558 row21559))) (join (join (join row21560 row21561) (join row21562 row21563)) (join (join row21564 row21565) (join row21566 row21567)))))) (join (join (join (join (join (join row21568 row21569) (join row21570 row21571)) (join (join row21572 row21573) (join row21574 row21575))) (join (join (join row21576 row21577) (join row21578 row21579)) (join (join row21580 row21581) (join row21582 row21583)))) (join (join (join (join row21584 row21585) (join row21586 row21587)) (join (join row21588 row21589) (join row21590 row21591))) (join (join (join row21592 row21593) (join row21594 row21595)) (join (join row21596 row21597) (join row21598 row21599))))) (join (join (join (join (join row21600 row21601) (join row21602 row21603)) (join (join row21604 row21605) (join row21606 row21607))) (join (join (join row21608 row21609) (join row21610 row21611)) (join (join row21612 row21613) (join row21614 row21615)))) (join (join (join (join row21616 row21617) (join row21618 row21619)) (join (join row21620 row21621) (join row21622 row21623))) (join (join (join row21624 row21625) (join row21626 row21627)) (join (join row21628 row21629) (join row21630 row21631))))))) (join (join (join (join (join (join (join row21632 row21633) (join row21634 row21635)) (join (join row21636 row21637) (join row21638 row21639))) (join (join (join row21640 row21641) (join row21642 row21643)) (join (join row21644 row21645) (join row21646 row21647)))) (join (join (join (join row21648 row21649) (join row21650 row21651)) (join (join row21652 row21653) (join row21654 row21655))) (join (join (join row21656 row21657) (join row21658 row21659)) (join (join row21660 row21661) (join row21662 row21663))))) (join (join (join (join (join row21664 row21665) (join row21666 row21667)) (join (join row21668 row21669) (join row21670 row21671))) (join (join (join row21672 row21673) (join row21674 row21675)) (join (join row21676 row21677) (join row21678 row21679)))) (join (join (join (join row21680 row21681) (join row21682 row21683)) (join (join row21684 row21685) (join row21686 row21687))) (join (join (join row21688 row21689) (join row21690 row21691)) (join (join row21692 row21693) (join row21694 row21695)))))) (join (join (join (join (join (join row21696 row21697) (join row21698 row21699)) (join (join row21700 row21701) (join row21702 row21703))) (join (join (join row21704 row21705) (join row21706 row21707)) (join (join row21708 row21709) (join row21710 row21711)))) (join (join (join (join row21712 row21713) (join row21714 row21715)) (join (join row21716 row21717) (join row21718 row21719))) (join (join (join row21720 row21721) (join row21722 row21723)) (join (join row21724 row21725) (join row21726 row21727))))) (join (join (join (join (join row21728 row21729) (join row21730 row21731)) (join (join row21732 row21733) (join row21734 row21735))) (join (join (join row21736 row21737) (join row21738 row21739)) (join (join row21740 row21741) (join row21742 row21743)))) (join (join (join (join row21744 row21745) (join row21746 row21747)) (join (join row21748 row21749) (join row21750 row21751))) (join (join (join row21752 row21753) (join row21754 row21755)) (join (join row21756 row21757) (join row21758 row21759)))))))) (join (join (join (join (join (join (join (join row21760 row21761) (join row21762 row21763)) (join (join row21764 row21765) (join row21766 row21767))) (join (join (join row21768 row21769) (join row21770 row21771)) (join (join row21772 row21773) (join row21774 row21775)))) (join (join (join (join row21776 row21777) (join row21778 row21779)) (join (join row21780 row21781) (join row21782 row21783))) (join (join (join row21784 row21785) (join row21786 row21787)) (join (join row21788 row21789) (join row21790 row21791))))) (join (join (join (join (join row21792 row21793) (join row21794 row21795)) (join (join row21796 row21797) (join row21798 row21799))) (join (join (join row21800 row21801) (join row21802 row21803)) (join (join row21804 row21805) (join row21806 row21807)))) (join (join (join (join row21808 row21809) (join row21810 row21811)) (join (join row21812 row21813) (join row21814 row21815))) (join (join (join row21816 row21817) (join row21818 row21819)) (join (join row21820 row21821) (join row21822 row21823)))))) (join (join (join (join (join (join row21824 row21825) (join row21826 row21827)) (join (join row21828 row21829) (join row21830 row21831))) (join (join (join row21832 row21833) (join row21834 row21835)) (join (join row21836 row21837) (join row21838 row21839)))) (join (join (join (join row21840 row21841) (join row21842 row21843)) (join (join row21844 row21845) (join row21846 row21847))) (join (join (join row21848 row21849) (join row21850 row21851)) (join (join row21852 row21853) (join row21854 row21855))))) (join (join (join (join (join row21856 row21857) (join row21858 row21859)) (join (join row21860 row21861) (join row21862 row21863))) (join (join (join row21864 row21865) (join row21866 row21867)) (join (join row21868 row21869) (join row21870 row21871)))) (join (join (join (join row21872 row21873) (join row21874 row21875)) (join (join row21876 row21877) (join row21878 row21879))) (join (join (join row21880 row21881) (join row21882 row21883)) (join (join row21884 row21885) (join row21886 row21887))))))) (join (join (join (join (join (join (join row21888 row21889) (join row21890 row21891)) (join (join row21892 row21893) (join row21894 row21895))) (join (join (join row21896 row21897) (join row21898 row21899)) (join (join row21900 row21901) (join row21902 row21903)))) (join (join (join (join row21904 row21905) (join row21906 row21907)) (join (join row21908 row21909) (join row21910 row21911))) (join (join (join row21912 row21913) (join row21914 row21915)) (join (join row21916 row21917) (join row21918 row21919))))) (join (join (join (join (join row21920 row21921) (join row21922 row21923)) (join (join row21924 row21925) (join row21926 row21927))) (join (join (join row21928 row21929) (join row21930 row21931)) (join (join row21932 row21933) (join row21934 row21935)))) (join (join (join (join row21936 row21937) (join row21938 row21939)) (join (join row21940 row21941) (join row21942 row21943))) (join (join (join row21944 row21945) (join row21946 row21947)) (join (join row21948 row21949) (join row21950 row21951)))))) (join (join (join (join (join (join row21952 row21953) (join row21954 row21955)) (join (join row21956 row21957) (join row21958 row21959))) (join (join (join row21960 row21961) (join row21962 row21963)) (join (join row21964 row21965) (join row21966 row21967)))) (join (join (join (join row21968 row21969) (join row21970 row21971)) (join (join row21972 row21973) (join row21974 row21975))) (join (join (join row21976 row21977) (join row21978 row21979)) (join (join row21980 row21981) (join row21982 row21983))))) (join (join (join (join (join row21984 row21985) (join row21986 row21987)) (join (join row21988 row21989) (join row21990 row21991))) (join (join (join row21992 row21993) (join row21994 row21995)) (join (join row21996 row21997) (join row21998 row21999)))) (join (join (join (join row22000 row22001) (join row22002 row22003)) (join (join row22004 row22005) (join row22006 row22007))) (join (join (join row22008 row22009) (join row22010 row22011)) (join (join row22012 row22013) (join row22014 row22015)))))))))

end Erdos470PrimePairs.Finite
