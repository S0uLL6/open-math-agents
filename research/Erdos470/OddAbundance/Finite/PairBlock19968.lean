module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p11243 : Nat.Prime 11243 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p134917 : Nat.Prime 134917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11243, 1)]) (.cons p2 (.cons p3 (.cons p11243 .nil))) (by decide +kernel)
private theorem p151916543 : Nat.Prime 151916543 :=
  certified_prime (a:=5) (f:=[(2, 1), (563, 1), (134917, 1)]) (.cons p2 (.cons p563 (.cons p134917 .nil))) (by decide +kernel)
private theorem p6380494807 : Nat.Prime 6380494807 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151916543, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151916543 .nil)))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6380494957 : Nat.Prime 6380494957 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (11, 1), (19, 1), (67, 1), (4219, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p67 (.cons p4219 .nil)))))) (by decide +kernel)
private theorem row19968 : Covered 19968 19969 :=
  one (certified_pair (j:=19968) (d:=75) p6380494807 p6380494957 (by decide +kernel))
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p26588057 : Nat.Prime 26588057 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 4), (227, 1)]) (.cons p2 (.cons p11 (.cons p227 .nil))) (by decide +kernel)
private theorem p638113369 : Nat.Prime 638113369 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (26588057, 1)]) (.cons p2 (.cons p3 (.cons p26588057 .nil))) (by decide +kernel)
private theorem p6381133691 : Nat.Prime 6381133691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (638113369, 1)]) (.cons p2 (.cons p5 (.cons p638113369 .nil))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p797641769 : Nat.Prime 797641769 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (11, 1), (17, 1), (59, 1), (1291, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p59 (.cons p1291 .nil)))))) (by decide +kernel)
private theorem p6381134153 : Nat.Prime 6381134153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (797641769, 1)]) (.cons p2 (.cons p797641769 .nil)) (by decide +kernel)
private theorem row19969 : Covered 19969 19970 :=
  one (certified_pair (j:=19969) (d:=231) p6381133691 p6381134153 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p27529 : Nat.Prime 27529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6381772781 : Nat.Prime 6381772781 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (67, 1), (173, 1), (27529, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p173 (.cons p27529 .nil))))) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15101 : Nat.Prime 15101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p6381773207 : Nat.Prime 6381773207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (131, 1), (1613, 1), (15101, 1)]) (.cons p2 (.cons p131 (.cons p1613 (.cons p15101 .nil)))) (by decide +kernel)
private theorem row19970 : Covered 19970 19971 :=
  one (certified_pair (j:=19970) (d:=213) p6381772781 p6381773207 (by decide +kernel))
private theorem p8058601 : Nat.Prime 8058601 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (11, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p6382411993 : Nat.Prime 6382411993 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (8058601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8058601 .nil)))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p18029413 : Nat.Prime 18029413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (139, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p6382412203 : Nat.Prime 6382412203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (18029413, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p18029413 .nil)))) (by decide +kernel)
private theorem row19971 : Covered 19971 19972 :=
  one (certified_pair (j:=19971) (d:=105) p6382411993 p6382412203 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p19979 : Nat.Prime 19979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1427, 1)]) (.cons p2 (.cons p7 (.cons p1427 .nil))) (by decide +kernel)
private theorem p1595762689 : Nat.Prime 1595762689 :=
  certified_prime (a:=7) (f:=[(2, 11), (3, 1), (13, 1), (19979, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19979 .nil)))) (by decide +kernel)
private theorem p6383050757 : Nat.Prime 6383050757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1595762689, 1)]) (.cons p2 (.cons p1595762689 .nil)) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p282311 : Nat.Prime 282311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p109 .nil))))) (by decide +kernel)
private theorem p6383051711 : Nat.Prime 6383051711 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (19, 1), (282311, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p19 (.cons p282311 .nil)))))) (by decide +kernel)
private theorem row19972 : Covered 19972 19973 :=
  one (certified_pair (j:=19972) (d:=477) p6383050757 p6383051711 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p722791 : Nat.Prime 722791 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2677 .nil)))) (by decide +kernel)
private theorem p34693969 : Nat.Prime 34693969 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (722791, 1)]) (.cons p2 (.cons p3 (.cons p722791 .nil))) (by decide +kernel)
private theorem p6383690297 : Nat.Prime 6383690297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (34693969, 1)]) (.cons p2 (.cons p23 (.cons p34693969 .nil))) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p11833 : Nat.Prime 11833 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p13487 : Nat.Prime 13487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (613, 1)]) (.cons p2 (.cons p11 (.cons p613 .nil))) (by decide +kernel)
private theorem p269741 : Nat.Prime 269741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13487, 1)]) (.cons p2 (.cons p5 (.cons p13487 .nil))) (by decide +kernel)
private theorem p6383690507 : Nat.Prime 6383690507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11833, 1), (269741, 1)]) (.cons p2 (.cons p11833 (.cons p269741 .nil))) (by decide +kernel)
private theorem row19973 : Covered 19973 19974 :=
  one (certified_pair (j:=19973) (d:=105) p6383690297 p6383690507 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p895669 : Nat.Prime 895669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p739 .nil)))) (by decide +kernel)
private theorem p6384328633 : Nat.Prime 6384328633 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 4), (11, 1), (895669, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p895669 .nil)))) (by decide +kernel)
private theorem p319057 : Nat.Prime 319057 :=
  certified_prime (a:=35) (f:=[(2, 4), (3, 1), (17, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6384330571 : Nat.Prime 6384330571 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (29, 1), (319057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 (.cons p319057 .nil)))))) (by decide +kernel)
private theorem row19974 : Covered 19974 19975 :=
  one (certified_pair (j:=19974) (d:=969) p6384328633 p6384330571 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p6384967949 : Nat.Prime 6384967949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (179, 1), (347, 1), (829, 1)]) (.cons p2 (.cons p31 (.cons p179 (.cons p347 (.cons p829 .nil))))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2262569 : Nat.Prime 2262569 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (3673, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p3673 .nil)))) (by decide +kernel)
private theorem p6384969719 : Nat.Prime 6384969719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (83, 1), (2262569, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p2262569 .nil)))) (by decide +kernel)
private theorem row19975 : Covered 19975 19976 :=
  one (certified_pair (j:=19975) (d:=885) p6384967949 p6384969719 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p138817561 : Nat.Prime 138817561 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (59, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p2801 .nil)))))) (by decide +kernel)
private theorem p6385607807 : Nat.Prime 6385607807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (138817561, 1)]) (.cons p2 (.cons p23 (.cons p138817561 .nil))) (by decide +kernel)
private theorem p6841 : Nat.Prime 6841 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p84021163 : Nat.Prime 84021163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (89, 1), (6841, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p89 (.cons p6841 .nil))))) (by decide +kernel)
private theorem p6385608389 : Nat.Prime 6385608389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (84021163, 1)]) (.cons p2 (.cons p19 (.cons p84021163 .nil))) (by decide +kernel)
private theorem row19976 : Covered 19976 19977 :=
  one (certified_pair (j:=19976) (d:=291) p6385607807 p6385608389 (by decide +kernel))
private theorem p3225377 : Nat.Prime 3225377 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 2), (11, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1064374411 : Nat.Prime 1064374411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (3225377, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3225377 .nil))))) (by decide +kernel)
private theorem p6386246467 : Nat.Prime 6386246467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1064374411, 1)]) (.cons p2 (.cons p3 (.cons p1064374411 .nil))) (by decide +kernel)
private theorem p13859 : Nat.Prime 13859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (41, 1)]) (.cons p2 (.cons p13 (.cons p41 .nil))) (by decide +kernel)
private theorem p332617 : Nat.Prime 332617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13859, 1)]) (.cons p2 (.cons p3 (.cons p13859 .nil))) (by decide +kernel)
private theorem p3326171 : Nat.Prime 3326171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (332617, 1)]) (.cons p2 (.cons p5 (.cons p332617 .nil))) (by decide +kernel)
private theorem p6386248321 : Nat.Prime 6386248321 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 7), (3, 1), (5, 1), (3326171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3326171 .nil)))) (by decide +kernel)
private theorem row19977 : Covered 19977 19978 :=
  one (certified_pair (j:=19977) (d:=927) p6386246467 p6386248321 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8573 : Nat.Prime 8573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2143, 1)]) (.cons p2 (.cons p2143 .nil)) (by decide +kernel)
private theorem p5109509 : Nat.Prime 5109509 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (8573, 1)]) (.cons p2 (.cons p149 (.cons p8573 .nil))) (by decide +kernel)
private theorem p6386886251 : Nat.Prime 6386886251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 4), (5109509, 1)]) (.cons p2 (.cons p5 (.cons p5109509 .nil))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p13781 : Nat.Prime 13781 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p114051557 : Nat.Prime 114051557 :=
  certified_prime (a:=2) (f:=[(2, 2), (2069, 1), (13781, 1)]) (.cons p2 (.cons p2069 (.cons p13781 .nil))) (by decide +kernel)
private theorem p6386887193 : Nat.Prime 6386887193 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (114051557, 1)]) (.cons p2 (.cons p7 (.cons p114051557 .nil))) (by decide +kernel)
private theorem row19978 : Covered 19978 19979 :=
  one (certified_pair (j:=19978) (d:=471) p6386886251 p6386887193 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3193762703 : Nat.Prime 3193762703 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (73, 1), (293, 1), (5743, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p293 (.cons p5743 .nil))))) (by decide +kernel)
private theorem p6387525407 : Nat.Prime 6387525407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3193762703, 1)]) (.cons p2 (.cons p3193762703 .nil)) (by decide +kernel)
private theorem p258061 : Nat.Prime 258061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p7225709 : Nat.Prime 7225709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (258061, 1)]) (.cons p2 (.cons p7 (.cons p258061 .nil))) (by decide +kernel)
private theorem p6387526757 : Nat.Prime 6387526757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (7225709, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p7225709 .nil)))) (by decide +kernel)
private theorem row19979 : Covered 19979 19980 :=
  one (certified_pair (j:=19979) (d:=675) p6387525407 p6387526757 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p108421 : Nat.Prime 108421 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p139 .nil))))) (by decide +kernel)
private theorem p6388165321 : Nat.Prime 6388165321 :=
  certified_prime_with_fuel (fuel:=33) (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (491, 1), (108421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491 (.cons p108421 .nil))))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p24967 : Nat.Prime 24967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p699077 : Nat.Prime 699077 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (24967, 1)]) (.cons p2 (.cons p7 (.cons p24967 .nil))) (by decide +kernel)
private theorem p6388165627 : Nat.Prime 6388165627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1523, 1), (699077, 1)]) (.cons p2 (.cons p3 (.cons p1523 (.cons p699077 .nil)))) (by decide +kernel)
private theorem row19980 : Covered 19980 19981 :=
  one (certified_pair (j:=19980) (d:=153) p6388165321 p6388165627 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p6388804577 : Nat.Prime 6388804577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (23, 1), (79, 1), (1427, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p79 (.cons p1427 .nil)))))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p72623 : Nat.Prime 72623 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (3301, 1)]) (.cons p2 (.cons p11 (.cons p3301 .nil))) (by decide +kernel)
private theorem p435739 : Nat.Prime 435739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (72623, 1)]) (.cons p2 (.cons p3 (.cons p72623 .nil))) (by decide +kernel)
private theorem p6388805219 : Nat.Prime 6388805219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7331, 1), (435739, 1)]) (.cons p2 (.cons p7331 (.cons p435739 .nil))) (by decide +kernel)
private theorem row19981 : Covered 19981 19982 :=
  one (certified_pair (j:=19981) (d:=321) p6388804577 p6388805219 (by decide +kernel))
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1657013 : Nat.Prime 1657013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p31 (.cons p83 .nil))))) (by decide +kernel)
private theorem p3314027 : Nat.Prime 3314027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1657013, 1)]) (.cons p2 (.cons p1657013 .nil)) (by decide +kernel)
private theorem p6389444057 : Nat.Prime 6389444057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (241, 1), (3314027, 1)]) (.cons p2 (.cons p241 (.cons p3314027 .nil))) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p30203 : Nat.Prime 30203 :=
  certified_prime (a:=2) (f:=[(2, 1), (15101, 1)]) (.cons p2 (.cons p15101 .nil)) (by decide +kernel)
private theorem p6389444651 : Nat.Prime 6389444651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (4231, 1), (30203, 1)]) (.cons p2 (.cons p5 (.cons p4231 (.cons p30203 .nil)))) (by decide +kernel)
private theorem row19982 : Covered 19982 19983 :=
  one (certified_pair (j:=19982) (d:=297) p6389444057 p6389444651 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p6390083611 : Nat.Prime 6390083611 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (1669, 1), (2239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1669 (.cons p2239 .nil)))))) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5023651 : Nat.Prime 5023651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (107, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p313 .nil))))) (by decide +kernel)
private theorem p6390084073 : Nat.Prime 6390084073 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (53, 1), (5023651, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p5023651 .nil)))) (by decide +kernel)
private theorem row19983 : Covered 19983 19984 :=
  one (certified_pair (j:=19983) (d:=231) p6390083611 p6390084073 (by decide +kernel))
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p213337 : Nat.Prime 213337 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (2963, 1)]) (.cons p2 (.cons p3 (.cons p2963 .nil))) (by decide +kernel)
private theorem p6390723173 : Nat.Prime 6390723173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7489, 1), (213337, 1)]) (.cons p2 (.cons p7489 (.cons p213337 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p509221 : Nat.Prime 509221 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 3), (5, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p6390723551 : Nat.Prime 6390723551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (251, 1), (509221, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p509221 .nil)))) (by decide +kernel)
private theorem row19984 : Covered 19984 19985 :=
  one (certified_pair (j:=19984) (d:=189) p6390723173 p6390723551 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p3311587 : Nat.Prime 3311587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (23, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p421 .nil))))) (by decide +kernel)
private theorem p6391362911 : Nat.Prime 6391362911 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (193, 1), (3311587, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p3311587 .nil)))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p6391362917 : Nat.Prime 6391362917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (71, 2), (563, 2)]) (.cons p2 (.cons p71 (.cons p563 .nil))) (by decide +kernel)
private theorem row19985 : Covered 19985 19986 :=
  one (certified_pair (j:=19985) (d:=3) p6391362911 p6391362917 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p47147 : Nat.Prime 47147 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2143, 1)]) (.cons p2 (.cons p11 (.cons p2143 .nil))) (by decide +kernel)
private theorem p76095259 : Nat.Prime 76095259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (269, 1), (47147, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p47147 .nil)))) (by decide +kernel)
private theorem p6392001757 : Nat.Prime 6392001757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (76095259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p76095259 .nil)))) (by decide +kernel)
private theorem p8661251 : Nat.Prime 8661251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (13, 2), (41, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6392003239 : Nat.Prime 6392003239 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (8661251, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p8661251 .nil)))) (by decide +kernel)
private theorem row19986 : Covered 19986 19987 :=
  one (certified_pair (j:=19986) (d:=741) p6392001757 p6392003239 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p203393 : Nat.Prime 203393 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p227 .nil))) (by decide +kernel)
private theorem p6392641991 : Nat.Prime 6392641991 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (449, 1), (203393, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p449 (.cons p203393 .nil))))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p1598160559 : Nat.Prime 1598160559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (163, 1), (929, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p929 (.cons p1759 .nil))))) (by decide +kernel)
private theorem p6392642237 : Nat.Prime 6392642237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1598160559, 1)]) (.cons p2 (.cons p1598160559 .nil)) (by decide +kernel)
private theorem row19987 : Covered 19987 19988 :=
  one (certified_pair (j:=19987) (d:=123) p6392641991 p6392642237 (by decide +kernel))
private theorem p66403 : Nat.Prime 66403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p6393280841 : Nat.Prime 6393280841 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (29, 1), (83, 1), (66403, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p83 (.cons p66403 .nil))))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p9661 : Nat.Prime 9661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p6393282683 : Nat.Prime 6393282683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (409, 1), (809, 1), (9661, 1)]) (.cons p2 (.cons p409 (.cons p809 (.cons p9661 .nil)))) (by decide +kernel)
private theorem row19988 : Covered 19988 19989 :=
  one (certified_pair (j:=19988) (d:=921) p6393280841 p6393282683 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p6393921433 : Nat.Prime 6393921433 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (23, 2), (313, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p313 (.cons p1609 .nil))))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p6393921451 : Nat.Prime 6393921451 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (29, 1), (59, 1), (3559, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p59 (.cons p3559 .nil))))))) (by decide +kernel)
private theorem row19989 : Covered 19989 19990 :=
  one (certified_pair (j:=19989) (d:=9) p6393921433 p6393921451 (by decide +kernel))
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p1288187 : Nat.Prime 1288187 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (7237, 1)]) (.cons p2 (.cons p89 (.cons p7237 .nil))) (by decide +kernel)
private theorem p6394560269 : Nat.Prime 6394560269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (73, 1), (1288187, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p1288187 .nil)))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p541361 : Nat.Prime 541361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (67, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1082723 : Nat.Prime 1082723 :=
  certified_prime (a:=2) (f:=[(2, 1), (541361, 1)]) (.cons p2 (.cons p541361 .nil)) (by decide +kernel)
private theorem p6394562039 : Nat.Prime 6394562039 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (2953, 1), (1082723, 1)]) (.cons p2 (.cons p2953 (.cons p1082723 .nil))) (by decide +kernel)
private theorem row19990 : Covered 19990 19991 :=
  one (certified_pair (j:=19990) (d:=885) p6394560269 p6394562039 (by decide +kernel))
private theorem p13693 : Nat.Prime 13693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p328633 : Nat.Prime 328633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13693, 1)]) (.cons p2 (.cons p3 (.cons p13693 .nil))) (by decide +kernel)
private theorem p3286331 : Nat.Prime 3286331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (328633, 1)]) (.cons p2 (.cons p5 (.cons p328633 .nil))) (by decide +kernel)
private theorem p6395200127 : Nat.Prime 6395200127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (139, 1), (3286331, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p3286331 .nil)))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p43633 : Nat.Prime 43633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p51574207 : Nat.Prime 51574207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (197, 1), (43633, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p43633 .nil)))) (by decide +kernel)
private theorem p6395201669 : Nat.Prime 6395201669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (51574207, 1)]) (.cons p2 (.cons p31 (.cons p51574207 .nil))) (by decide +kernel)
private theorem row19991 : Covered 19991 19992 :=
  one (certified_pair (j:=19991) (d:=771) p6395200127 p6395201669 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p314261 : Nat.Prime 314261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p827 .nil)))) (by decide +kernel)
private theorem p10056353 : Nat.Prime 10056353 :=
  certified_prime (a:=3) (f:=[(2, 5), (314261, 1)]) (.cons p2 (.cons p314261 .nil)) (by decide +kernel)
private theorem p6395840509 : Nat.Prime 6395840509 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (53, 1), (10056353, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p10056353 .nil)))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6395840839 : Nat.Prime 6395840839 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 4), (19, 1), (41, 1), (59, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p59 (.cons p859 .nil)))))) (by decide +kernel)
private theorem row19992 : Covered 19992 19993 :=
  one (certified_pair (j:=19992) (d:=165) p6395840509 p6395840839 (by decide +kernel))
private theorem p24169 : Nat.Prime 24169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p676733 : Nat.Prime 676733 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (24169, 1)]) (.cons p2 (.cons p7 (.cons p24169 .nil))) (by decide +kernel)
private theorem p6396480317 : Nat.Prime 6396480317 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (17, 1), (139, 1), (676733, 1)]) (.cons p2 (.cons p17 (.cons p139 (.cons p676733 .nil)))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p137867 : Nat.Prime 137867 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (2377, 1)]) (.cons p2 (.cons p29 (.cons p2377 .nil))) (by decide +kernel)
private theorem p1930139 : Nat.Prime 1930139 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (137867, 1)]) (.cons p2 (.cons p7 (.cons p137867 .nil))) (by decide +kernel)
private theorem p6396480647 : Nat.Prime 6396480647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1657, 1), (1930139, 1)]) (.cons p2 (.cons p1657 (.cons p1930139 .nil))) (by decide +kernel)
private theorem row19993 : Covered 19993 19994 :=
  one (certified_pair (j:=19993) (d:=165) p6396480317 p6396480647 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p13147 : Nat.Prime 13147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p456937133 : Nat.Prime 456937133 :=
  certified_prime (a:=2) (f:=[(2, 2), (8689, 1), (13147, 1)]) (.cons p2 (.cons p8689 (.cons p13147 .nil))) (by decide +kernel)
private theorem p6397119863 : Nat.Prime 6397119863 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (456937133, 1)]) (.cons p2 (.cons p7 (.cons p456937133 .nil))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p129287 : Nat.Prime 129287 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (509, 1)]) (.cons p2 (.cons p127 (.cons p509 .nil))) (by decide +kernel)
private theorem p319856039 : Nat.Prime 319856039 :=
  certified_prime (a:=19) (f:=[(2, 1), (1237, 1), (129287, 1)]) (.cons p2 (.cons p1237 (.cons p129287 .nil))) (by decide +kernel)
private theorem p6397120781 : Nat.Prime 6397120781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (319856039, 1)]) (.cons p2 (.cons p5 (.cons p319856039 .nil))) (by decide +kernel)
private theorem row19994 : Covered 19994 19995 :=
  one (certified_pair (j:=19994) (d:=459) p6397119863 p6397120781 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p6397759981 : Nat.Prime 6397759981 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (167, 1), (331, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p331 (.cons p643 .nil)))))) (by decide +kernel)
private theorem p23801 : Nat.Prime 23801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p190409 : Nat.Prime 190409 :=
  certified_prime (a:=3) (f:=[(2, 3), (23801, 1)]) (.cons p2 (.cons p23801 .nil)) (by decide +kernel)
private theorem p380819 : Nat.Prime 380819 :=
  certified_prime (a:=2) (f:=[(2, 1), (190409, 1)]) (.cons p2 (.cons p190409 .nil)) (by decide +kernel)
private theorem p5331467 : Nat.Prime 5331467 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (380819, 1)]) (.cons p2 (.cons p7 (.cons p380819 .nil))) (by decide +kernel)
private theorem p1066293401 : Nat.Prime 1066293401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (5331467, 1)]) (.cons p2 (.cons p5 (.cons p5331467 .nil))) (by decide +kernel)
private theorem p6397760407 : Nat.Prime 6397760407 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1066293401, 1)]) (.cons p2 (.cons p3 (.cons p1066293401 .nil))) (by decide +kernel)
private theorem row19995 : Covered 19995 19996 :=
  one (certified_pair (j:=19995) (d:=213) p6397759981 p6397760407 (by decide +kernel))
private theorem p18217 : Nat.Prime 18217 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1165889 : Nat.Prime 1165889 :=
  certified_prime (a:=3) (f:=[(2, 6), (18217, 1)]) (.cons p2 (.cons p18217 .nil)) (by decide +kernel)
private theorem p9327113 : Nat.Prime 9327113 :=
  certified_prime (a:=3) (f:=[(2, 3), (1165889, 1)]) (.cons p2 (.cons p1165889 .nil)) (by decide +kernel)
private theorem p6398399519 : Nat.Prime 6398399519 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 3), (9327113, 1)]) (.cons p2 (.cons p7 (.cons p9327113 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p41213 : Nat.Prime 41213 :=
  certified_prime (a:=2) (f:=[(2, 2), (10303, 1)]) (.cons p2 (.cons p10303 .nil)) (by decide +kernel)
private theorem p6398400677 : Nat.Prime 6398400677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (1049, 1), (41213, 1)]) (.cons p2 (.cons p37 (.cons p1049 (.cons p41213 .nil)))) (by decide +kernel)
private theorem row19996 : Covered 19996 19997 :=
  one (certified_pair (j:=19996) (d:=579) p6398399519 p6398400677 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p6659 : Nat.Prime 6659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3329, 1)]) (.cons p2 (.cons p3329 .nil)) (by decide +kernel)
private theorem p878989 : Nat.Prime 878989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (6659, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6659 .nil)))) (by decide +kernel)
private theorem p799879991 : Nat.Prime 799879991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (878989, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p878989 .nil))))) (by decide +kernel)
private theorem p6399039929 : Nat.Prime 6399039929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (799879991, 1)]) (.cons p2 (.cons p799879991 .nil)) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1188529 : Nat.Prime 1188529 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p3199520069 : Nat.Prime 3199520069 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1), (1188529, 1)]) (.cons p2 (.cons p673 (.cons p1188529 .nil))) (by decide +kernel)
private theorem p6399040139 : Nat.Prime 6399040139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3199520069, 1)]) (.cons p2 (.cons p3199520069 .nil)) (by decide +kernel)
private theorem row19997 : Covered 19997 19998 :=
  one (certified_pair (j:=19997) (d:=105) p6399039929 p6399040139 (by decide +kernel))
private theorem p665801 : Nat.Prime 665801 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 2), (3329, 1)]) (.cons p2 (.cons p5 (.cons p3329 .nil))) (by decide +kernel)
private theorem p11984419 : Nat.Prime 11984419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (665801, 1)]) (.cons p2 (.cons p3 (.cons p665801 .nil))) (by decide +kernel)
private theorem p6399679747 : Nat.Prime 6399679747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (11984419, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p11984419 .nil)))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p6399680257 : Nat.Prime 6399680257 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 8), (3, 2), (911, 1), (3049, 1)]) (.cons p2 (.cons p3 (.cons p911 (.cons p3049 .nil)))) (by decide +kernel)
private theorem row19998 : Covered 19998 19999 :=
  one (certified_pair (j:=19998) (d:=255) p6399679747 p6399680257 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p2976893 : Nat.Prime 2976893 :=
  certified_prime (a:=2) (f:=[(2, 2), (311, 1), (2393, 1)]) (.cons p2 (.cons p311 (.cons p2393 .nil))) (by decide +kernel)
private theorem p6400319951 : Nat.Prime 6400319951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (43, 1), (2976893, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p2976893 .nil)))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p6400320053 : Nat.Prime 6400320053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (139, 1), (379, 1), (4339, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p379 (.cons p4339 .nil))))) (by decide +kernel)
private theorem row19999 : Covered 19999 20000 :=
  one (certified_pair (j:=19999) (d:=51) p6400319951 p6400320053 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p188563 : Nat.Prime 188563 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (2857, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2857 .nil)))) (by decide +kernel)
private theorem p6400959599 : Nat.Prime 6400959599 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (1543, 1), (188563, 1)]) (.cons p2 (.cons p11 (.cons p1543 (.cons p188563 .nil)))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p6991 : Nat.Prime 6991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p7620191 : Nat.Prime 7620191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (109, 1), (6991, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p6991 .nil)))) (by decide +kernel)
private theorem p228605731 : Nat.Prime 228605731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7620191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7620191 .nil)))) (by decide +kernel)
private theorem p6400960469 : Nat.Prime 6400960469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (228605731, 1)]) (.cons p2 (.cons p7 (.cons p228605731 .nil))) (by decide +kernel)
private theorem row20000 : Covered 20000 20001 :=
  one (certified_pair (j:=20000) (d:=435) p6400959599 p6400960469 (by decide +kernel))
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p191791 : Nat.Prime 191791 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2131 .nil)))) (by decide +kernel)
private theorem p6401599999 : Nat.Prime 6401599999 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5563, 1), (191791, 1)]) (.cons p2 (.cons p3 (.cons p5563 (.cons p191791 .nil)))) (by decide +kernel)
private theorem p13469 : Nat.Prime 13469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p39607 : Nat.Prime 39607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p6401600197 : Nat.Prime 6401600197 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (13469, 1), (39607, 1)]) (.cons p2 (.cons p3 (.cons p13469 (.cons p39607 .nil)))) (by decide +kernel)
private theorem row20001 : Covered 20001 20002 :=
  one (certified_pair (j:=20001) (d:=99) p6401599999 p6401600197 (by decide +kernel))
private theorem p10627 : Nat.Prime 10627 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p255049 : Nat.Prime 255049 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (10627, 1)]) (.cons p2 (.cons p3 (.cons p10627 .nil))) (by decide +kernel)
private theorem p6402239999 : Nat.Prime 6402239999 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (163, 1), (255049, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p163 (.cons p255049 .nil))))) (by decide +kernel)
private theorem p50359 : Nat.Prime 50359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p109 .nil))))) (by decide +kernel)
private theorem p6402240389 : Nat.Prime 6402240389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (859, 1), (50359, 1)]) (.cons p2 (.cons p37 (.cons p859 (.cons p50359 .nil)))) (by decide +kernel)
private theorem row20002 : Covered 20002 20003 :=
  one (certified_pair (j:=20002) (d:=195) p6402239999 p6402240389 (by decide +kernel))
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p133649 : Nat.Prime 133649 :=
  certified_prime (a:=3) (f:=[(2, 4), (8353, 1)]) (.cons p2 (.cons p8353 .nil)) (by decide +kernel)
private theorem p267299 : Nat.Prime 267299 :=
  certified_prime (a:=2) (f:=[(2, 1), (133649, 1)]) (.cons p2 (.cons p133649 .nil)) (by decide +kernel)
private theorem p6402880247 : Nat.Prime 6402880247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (59, 1), (267299, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p59 (.cons p267299 .nil))))) (by decide +kernel)
private theorem p18190001 : Nat.Prime 18190001 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 4), (17, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p107 .nil)))) (by decide +kernel)
private theorem p145520009 : Nat.Prime 145520009 :=
  certified_prime (a:=3) (f:=[(2, 3), (18190001, 1)]) (.cons p2 (.cons p18190001 .nil)) (by decide +kernel)
private theorem p6402880397 : Nat.Prime 6402880397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (145520009, 1)]) (.cons p2 (.cons p11 (.cons p145520009 .nil))) (by decide +kernel)
private theorem row20003 : Covered 20003 20004 :=
  one (certified_pair (j:=20003) (d:=75) p6402880247 p6402880397 (by decide +kernel))
private theorem p11197 : Nat.Prime 11197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p11353759 : Nat.Prime 11353759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (11197, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p11197 .nil)))) (by decide +kernel)
private theorem p1067253347 : Nat.Prime 1067253347 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (11353759, 1)]) (.cons p2 (.cons p47 (.cons p11353759 .nil))) (by decide +kernel)
private theorem p6403520083 : Nat.Prime 6403520083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1067253347, 1)]) (.cons p2 (.cons p3 (.cons p1067253347 .nil))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p7393 : Nat.Prime 7393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p6403520881 : Nat.Prime 6403520881 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 4), (3, 3), (5, 1), (401, 1), (7393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p401 (.cons p7393 .nil))))) (by decide +kernel)
private theorem row20004 : Covered 20004 20005 :=
  one (certified_pair (j:=20004) (d:=399) p6403520083 p6403520881 (by decide +kernel))
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p13337 : Nat.Prime 13337 :=
  certified_prime (a:=3) (f:=[(2, 3), (1667, 1)]) (.cons p2 (.cons p1667 .nil)) (by decide +kernel)
private theorem p640416067 : Nat.Prime 640416067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (151, 1), (13337, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p151 (.cons p13337 .nil))))) (by decide +kernel)
private theorem p6404160671 : Nat.Prime 6404160671 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (5, 1), (640416067, 1)]) (.cons p2 (.cons p5 (.cons p640416067 .nil))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p40013 : Nat.Prime 40013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1429, 1)]) (.cons p2 (.cons p7 (.cons p1429 .nil))) (by decide +kernel)
private theorem p6404160677 : Nat.Prime 6404160677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (40013, 2)]) (.cons p2 (.cons p40013 .nil)) (by decide +kernel)
private theorem row20005 : Covered 20005 20006 :=
  one (certified_pair (j:=20005) (d:=3) p6404160671 p6404160677 (by decide +kernel))
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p318203 : Nat.Prime 318203 :=
  certified_prime (a:=2) (f:=[(2, 1), (389, 1), (409, 1)]) (.cons p2 (.cons p389 (.cons p409 .nil))) (by decide +kernel)
private theorem p636407 : Nat.Prime 636407 :=
  certified_prime (a:=5) (f:=[(2, 1), (318203, 1)]) (.cons p2 (.cons p318203 .nil)) (by decide +kernel)
private theorem p6404800049 : Nat.Prime 6404800049 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (17, 1), (37, 1), (636407, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p636407 .nil)))) (by decide +kernel)
private theorem p26993 : Nat.Prime 26993 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p241 .nil))) (by decide +kernel)
private theorem p53987 : Nat.Prime 53987 :=
  certified_prime (a:=2) (f:=[(2, 1), (26993, 1)]) (.cons p2 (.cons p26993 .nil)) (by decide +kernel)
private theorem p457485839 : Nat.Prime 457485839 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (223, 1), (53987, 1)]) (.cons p2 (.cons p19 (.cons p223 (.cons p53987 .nil)))) (by decide +kernel)
private theorem p6404801747 : Nat.Prime 6404801747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (457485839, 1)]) (.cons p2 (.cons p7 (.cons p457485839 .nil))) (by decide +kernel)
private theorem row20006 : Covered 20006 20007 :=
  one (certified_pair (j:=20006) (d:=849) p6404800049 p6404801747 (by decide +kernel))
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p622129 : Nat.Prime 622129 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (13, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p997 .nil)))) (by decide +kernel)
private theorem p13686839 : Nat.Prime 13686839 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (622129, 1)]) (.cons p2 (.cons p11 (.cons p622129 .nil))) (by decide +kernel)
private theorem p27373679 : Nat.Prime 27373679 :=
  certified_prime (a:=7) (f:=[(2, 1), (13686839, 1)]) (.cons p2 (.cons p13686839 .nil)) (by decide +kernel)
private theorem p6405440887 : Nat.Prime 6405440887 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (27373679, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p27373679 .nil)))) (by decide +kernel)
private theorem p16741 : Nat.Prime 16741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6405441421 : Nat.Prime 6405441421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (911, 1), (16741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p911 (.cons p16741 .nil)))))) (by decide +kernel)
private theorem row20007 : Covered 20007 20008 :=
  one (certified_pair (j:=20007) (d:=267) p6405440887 p6405441421 (by decide +kernel))
private theorem p190657 : Nat.Prime 190657 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p1143943 : Nat.Prime 1143943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (190657, 1)]) (.cons p2 (.cons p3 (.cons p190657 .nil))) (by decide +kernel)
private theorem p11439431 : Nat.Prime 11439431 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (1143943, 1)]) (.cons p2 (.cons p5 (.cons p1143943 .nil))) (by decide +kernel)
private theorem p6406081361 : Nat.Prime 6406081361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (11439431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11439431 .nil)))) (by decide +kernel)
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p1862233 : Nat.Prime 1862233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (2503, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2503 .nil)))) (by decide +kernel)
private theorem p3203040761 : Nat.Prime 3203040761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (1862233, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1862233 .nil)))) (by decide +kernel)
private theorem p6406081523 : Nat.Prime 6406081523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3203040761, 1)]) (.cons p2 (.cons p3203040761 .nil)) (by decide +kernel)
private theorem row20008 : Covered 20008 20009 :=
  one (certified_pair (j:=20008) (d:=81) p6406081361 p6406081523 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p942719 : Nat.Prime 942719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 2), (233, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p233 .nil)))) (by decide +kernel)
private theorem p1885439 : Nat.Prime 1885439 :=
  certified_prime (a:=17) (f:=[(2, 1), (942719, 1)]) (.cons p2 (.cons p942719 .nil)) (by decide +kernel)
private theorem p6406721723 : Nat.Prime 6406721723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1699, 1), (1885439, 1)]) (.cons p2 (.cons p1699 (.cons p1885439 .nil))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p47317 : Nat.Prime 47317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (3943, 1)]) (.cons p2 (.cons p3 (.cons p3943 .nil))) (by decide +kernel)
private theorem p6406721801 : Nat.Prime 6406721801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (677, 1), (47317, 1)]) (.cons p2 (.cons p5 (.cons p677 (.cons p47317 .nil)))) (by decide +kernel)
private theorem row20009 : Covered 20009 20010 :=
  one (certified_pair (j:=20009) (d:=39) p6406721723 p6406721801 (by decide +kernel))
private theorem p2373097 : Nat.Prime 2373097 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (11, 1), (89, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p101 .nil))))) (by decide +kernel)
private theorem p6407361901 : Nat.Prime 6407361901 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 3), (5, 2), (2373097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2373097 .nil)))) (by decide +kernel)
private theorem p3786857 : Nat.Prime 3786857 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (71, 1), (113, 1)]) (.cons p2 (.cons p59 (.cons p71 (.cons p113 .nil)))) (by decide +kernel)
private theorem p22721143 : Nat.Prime 22721143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3786857, 1)]) (.cons p2 (.cons p3 (.cons p3786857 .nil))) (by decide +kernel)
private theorem p6407362327 : Nat.Prime 6407362327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (22721143, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p22721143 .nil)))) (by decide +kernel)
private theorem row20010 : Covered 20010 20011 :=
  one (certified_pair (j:=20010) (d:=213) p6407361901 p6407362327 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p22133 : Nat.Prime 22133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (503, 1)]) (.cons p2 (.cons p11 (.cons p503 .nil))) (by decide +kernel)
private theorem p44267 : Nat.Prime 44267 :=
  certified_prime (a:=2) (f:=[(2, 1), (22133, 1)]) (.cons p2 (.cons p22133 .nil)) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p72379 : Nat.Prime 72379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (4021, 1)]) (.cons p2 (.cons p3 (.cons p4021 .nil))) (by decide +kernel)
private theorem p6408002387 : Nat.Prime 6408002387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (44267, 1), (72379, 1)]) (.cons p2 (.cons p44267 (.cons p72379 .nil))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p57214309 : Nat.Prime 57214309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (953, 1), (5003, 1)]) (.cons p2 (.cons p3 (.cons p953 (.cons p5003 .nil)))) (by decide +kernel)
private theorem p6408002609 : Nat.Prime 6408002609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (57214309, 1)]) (.cons p2 (.cons p7 (.cons p57214309 .nil))) (by decide +kernel)
private theorem row20011 : Covered 20011 20012 :=
  one (certified_pair (j:=20011) (d:=111) p6408002387 p6408002609 (by decide +kernel))
private theorem p27611 : Nat.Prime 27611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p251 .nil)))) (by decide +kernel)
private theorem p331333 : Nat.Prime 331333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (27611, 1)]) (.cons p2 (.cons p3 (.cons p27611 .nil))) (by decide +kernel)
private theorem p6408642887 : Nat.Prime 6408642887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (509, 1), (331333, 1)]) (.cons p2 (.cons p19 (.cons p509 (.cons p331333 .nil)))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p77983 : Nat.Prime 77983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p317 .nil)))) (by decide +kernel)
private theorem p6408642941 : Nat.Prime 6408642941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (587, 1), (77983, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p587 (.cons p77983 .nil))))) (by decide +kernel)
private theorem row20012 : Covered 20012 20013 :=
  one (certified_pair (j:=20012) (d:=27) p6408642887 p6408642941 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p36721 : Nat.Prime 36721 :=
  certified_prime (a:=37) (f:=[(2, 4), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6409283341 : Nat.Prime 6409283341 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (2909, 1), (36721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2909 (.cons p36721 .nil))))) (by decide +kernel)
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p6409283383 : Nat.Prime 6409283383 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (67, 1), (233, 1), (7603, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p233 (.cons p7603 .nil))))) (by decide +kernel)
private theorem row20013 : Covered 20013 20014 :=
  one (certified_pair (j:=20013) (d:=21) p6409283341 p6409283383 (by decide +kernel))
private theorem p6409923503 : Nat.Prime 6409923503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (181, 1), (213337, 1)]) (.cons p2 (.cons p83 (.cons p181 (.cons p213337 .nil)))) (by decide +kernel)
private theorem p29761 : Nat.Prime 29761 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6409924181 : Nat.Prime 6409924181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (89, 1), (29761, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 (.cons p29761 .nil))))) (by decide +kernel)
private theorem row20014 : Covered 20014 20015 :=
  one (certified_pair (j:=20014) (d:=339) p6409923503 p6409924181 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1417639 : Nat.Prime 1417639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (349, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p677 .nil)))) (by decide +kernel)
private theorem p6410563559 : Nat.Prime 6410563559 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (19, 1), (1417639, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p1417639 .nil))))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p20546683 : Nat.Prime 20546683 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (13, 2), (23, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p881 .nil))))) (by decide +kernel)
private theorem p123280099 : Nat.Prime 123280099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20546683, 1)]) (.cons p2 (.cons p3 (.cons p20546683 .nil))) (by decide +kernel)
private theorem p6410565149 : Nat.Prime 6410565149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (123280099, 1)]) (.cons p2 (.cons p13 (.cons p123280099 .nil))) (by decide +kernel)
private theorem row20015 : Covered 20015 20016 :=
  one (certified_pair (j:=20015) (d:=795) p6410563559 p6410565149 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p25367 : Nat.Prime 25367 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1153, 1)]) (.cons p2 (.cons p11 (.cons p1153 .nil))) (by decide +kernel)
private theorem p6411204847 : Nat.Prime 6411204847 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (19, 1), (739, 1), (25367, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p739 (.cons p25367 .nil))))) (by decide +kernel)
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p89044513 : Nat.Prime 89044513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (139, 1), (6673, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p6673 .nil)))) (by decide +kernel)
private theorem p534267079 : Nat.Prime 534267079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (89044513, 1)]) (.cons p2 (.cons p3 (.cons p89044513 .nil))) (by decide +kernel)
private theorem p6411204949 : Nat.Prime 6411204949 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (534267079, 1)]) (.cons p2 (.cons p3 (.cons p534267079 .nil))) (by decide +kernel)
private theorem row20016 : Covered 20016 20017 :=
  one (certified_pair (j:=20016) (d:=51) p6411204847 p6411204949 (by decide +kernel))
private theorem p42773 : Nat.Prime 42773 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 2), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p9238969 : Nat.Prime 9238969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (42773, 1)]) (.cons p2 (.cons p3 (.cons p42773 .nil))) (by decide +kernel)
private theorem p6411844487 : Nat.Prime 6411844487 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (347, 1), (9238969, 1)]) (.cons p2 (.cons p347 (.cons p9238969 .nil))) (by decide +kernel)
private theorem p2524349 : Nat.Prime 2524349 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1), (1543, 1)]) (.cons p2 (.cons p409 (.cons p1543 .nil))) (by decide +kernel)
private theorem p6411846461 : Nat.Prime 6411846461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (127, 1), (2524349, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p2524349 .nil)))) (by decide +kernel)
private theorem row20017 : Covered 20017 20018 :=
  one (certified_pair (j:=20017) (d:=987) p6411844487 p6411846461 (by decide +kernel))
private theorem p11317 : Nat.Prime 11317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p17707 : Nat.Prime 17707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p801560477 : Nat.Prime 801560477 :=
  certified_prime (a:=2) (f:=[(2, 2), (11317, 1), (17707, 1)]) (.cons p2 (.cons p11317 (.cons p17707 .nil))) (by decide +kernel)
private theorem p6412483817 : Nat.Prime 6412483817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (801560477, 1)]) (.cons p2 (.cons p801560477 .nil)) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p505159 : Nat.Prime 505159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1427 .nil)))) (by decide +kernel)
private theorem p6412488347 : Nat.Prime 6412488347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (577, 1), (505159, 1)]) (.cons p2 (.cons p11 (.cons p577 (.cons p505159 .nil)))) (by decide +kernel)
private theorem row20018 : Covered 20018 20019 :=
  one (certified_pair (j:=20018) (d:=2265) p6412483817 p6412488347 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p4647193 : Nat.Prime 4647193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (29, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p607 .nil))))) (by decide +kernel)
private theorem p6413126341 : Nat.Prime 6413126341 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (4647193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p4647193 .nil))))) (by decide +kernel)
private theorem p28439 : Nat.Prime 28439 :=
  certified_prime (a:=11) (f:=[(2, 1), (59, 1), (241, 1)]) (.cons p2 (.cons p59 (.cons p241 .nil))) (by decide +kernel)
private theorem p341269 : Nat.Prime 341269 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (28439, 1)]) (.cons p2 (.cons p3 (.cons p28439 .nil))) (by decide +kernel)
private theorem p118761613 : Nat.Prime 118761613 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (29, 1), (341269, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p341269 .nil)))) (by decide +kernel)
private theorem p6413127103 : Nat.Prime 6413127103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (118761613, 1)]) (.cons p2 (.cons p3 (.cons p118761613 .nil))) (by decide +kernel)
private theorem row20019 : Covered 20019 20020 :=
  one (certified_pair (j:=20019) (d:=381) p6413126341 p6413127103 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p10639 : Nat.Prime 10639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p42557 : Nat.Prime 42557 :=
  certified_prime (a:=2) (f:=[(2, 2), (10639, 1)]) (.cons p2 (.cons p10639 .nil)) (by decide +kernel)
private theorem p6413765471 : Nat.Prime 6413765471 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (2153, 1), (42557, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2153 (.cons p42557 .nil))))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p252869 : Nat.Prime 252869 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (821, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p821 .nil)))) (by decide +kernel)
private theorem p6413769317 : Nat.Prime 6413769317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (373, 1), (252869, 1)]) (.cons p2 (.cons p17 (.cons p373 (.cons p252869 .nil)))) (by decide +kernel)
private theorem row20020 : Covered 20020 20021 :=
  one (certified_pair (j:=20020) (d:=1923) p6413765471 p6413769317 (by decide +kernel))
private theorem p41887 : Nat.Prime 41887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p6414407633 : Nat.Prime 6414407633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17, 1), (563, 1), (41887, 1)]) (.cons p2 (.cons p17 (.cons p563 (.cons p41887 .nil)))) (by decide +kernel)
private theorem p3365377 : Nat.Prime 3365377 :=
  certified_prime (a:=10) (f:=[(2, 9), (3, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p6414408563 : Nat.Prime 6414408563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (953, 1), (3365377, 1)]) (.cons p2 (.cons p953 (.cons p3365377 .nil))) (by decide +kernel)
private theorem row20021 : Covered 20021 20022 :=
  one (certified_pair (j:=20021) (d:=465) p6414407633 p6414408563 (by decide +kernel))
private theorem p1531769 : Nat.Prime 1531769 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (1609, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p1069174763 : Nat.Prime 1069174763 :=
  certified_prime (a:=2) (f:=[(2, 1), (349, 1), (1531769, 1)]) (.cons p2 (.cons p349 (.cons p1531769 .nil))) (by decide +kernel)
private theorem p6415048579 : Nat.Prime 6415048579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (1069174763, 1)]) (.cons p2 (.cons p3 (.cons p1069174763 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p16573 : Nat.Prime 16573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p66293 : Nat.Prime 66293 :=
  certified_prime (a:=2) (f:=[(2, 2), (16573, 1)]) (.cons p2 (.cons p16573 .nil)) (by decide +kernel)
private theorem p795517 : Nat.Prime 795517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (66293, 1)]) (.cons p2 (.cons p3 (.cons p66293 .nil))) (by decide +kernel)
private theorem p6415049089 : Nat.Prime 6415049089 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 7), (3, 2), (7, 1), (795517, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p795517 .nil)))) (by decide +kernel)
private theorem row20022 : Covered 20022 20023 :=
  one (certified_pair (j:=20022) (d:=255) p6415048579 p6415049089 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p43093 : Nat.Prime 43093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1723721 : Nat.Prime 1723721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43093, 1)]) (.cons p2 (.cons p5 (.cons p43093 .nil))) (by decide +kernel)
private theorem p6415689563 : Nat.Prime 6415689563 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1861, 1), (1723721, 1)]) (.cons p2 (.cons p1861 (.cons p1723721 .nil))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p2629381 : Nat.Prime 2629381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (3371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p3371 .nil))))) (by decide +kernel)
private theorem p6415689641 : Nat.Prime 6415689641 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 3), (5, 1), (61, 1), (2629381, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p2629381 .nil)))) (by decide +kernel)
private theorem row20023 : Covered 20023 20024 :=
  one (certified_pair (j:=20023) (d:=39) p6415689563 p6415689641 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p173021 : Nat.Prime 173021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p211 .nil)))) (by decide +kernel)
private theorem p346043 : Nat.Prime 346043 :=
  certified_prime (a:=2) (f:=[(2, 1), (173021, 1)]) (.cons p2 (.cons p173021 .nil)) (by decide +kernel)
private theorem p6416329307 : Nat.Prime 6416329307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (73, 1), (127, 1), (346043, 1)]) (.cons p2 (.cons p73 (.cons p127 (.cons p346043 .nil)))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p31481 : Nat.Prime 31481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p787 .nil))) (by decide +kernel)
private theorem p6416331497 : Nat.Prime 6416331497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (73, 1), (349, 1), (31481, 1)]) (.cons p2 (.cons p73 (.cons p349 (.cons p31481 .nil)))) (by decide +kernel)
private theorem row20024 : Covered 20024 20025 :=
  one (certified_pair (j:=20024) (d:=1095) p6416329307 p6416331497 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p227407 : Nat.Prime 227407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p251 .nil)))) (by decide +kernel)
private theorem p6416970727 : Nat.Prime 6416970727 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (4703, 1), (227407, 1)]) (.cons p2 (.cons p3 (.cons p4703 (.cons p227407 .nil)))) (by decide +kernel)
private theorem p11883281 : Nat.Prime 11883281 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1), (1669, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p6416971741 : Nat.Prime 6416971741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (11883281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11883281 .nil)))) (by decide +kernel)
private theorem row20025 : Covered 20025 20026 :=
  one (certified_pair (j:=20025) (d:=507) p6416970727 p6416971741 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p458400809 : Nat.Prime 458400809 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (521, 1), (1009, 1)]) (.cons p2 (.cons p109 (.cons p521 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p6417611327 : Nat.Prime 6417611327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (458400809, 1)]) (.cons p2 (.cons p7 (.cons p458400809 .nil))) (by decide +kernel)
private theorem p14107 : Nat.Prime 14107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2351, 1)]) (.cons p2 (.cons p3 (.cons p2351 .nil))) (by decide +kernel)
private theorem p113731 : Nat.Prime 113731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p223 .nil))))) (by decide +kernel)
private theorem p6417612869 : Nat.Prime 6417612869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (14107, 1), (113731, 1)]) (.cons p2 (.cons p14107 (.cons p113731 .nil))) (by decide +kernel)
private theorem row20026 : Covered 20026 20027 :=
  one (certified_pair (j:=20026) (d:=771) p6417611327 p6417612869 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6418252961 : Nat.Prime 6418252961 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (2003, 1), (2861, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2003 (.cons p2861 .nil))))) (by decide +kernel)
private theorem p11927 : Nat.Prime 11927 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p67 (.cons p89 .nil))) (by decide +kernel)
private theorem p21683287 : Nat.Prime 21683287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (101, 1), (11927, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p11927 .nil)))) (by decide +kernel)
private theorem p86733149 : Nat.Prime 86733149 :=
  certified_prime (a:=2) (f:=[(2, 2), (21683287, 1)]) (.cons p2 (.cons p21683287 .nil)) (by decide +kernel)
private theorem p6418253027 : Nat.Prime 6418253027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (86733149, 1)]) (.cons p2 (.cons p37 (.cons p86733149 .nil))) (by decide +kernel)
private theorem row20027 : Covered 20027 20028 :=
  one (certified_pair (j:=20027) (d:=33) p6418252961 p6418253027 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p23269 : Nat.Prime 23269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p38207699 : Nat.Prime 38207699 :=
  certified_prime (a:=2) (f:=[(2, 1), (821, 1), (23269, 1)]) (.cons p2 (.cons p821 (.cons p23269 .nil))) (by decide +kernel)
private theorem p6418893433 : Nat.Prime 6418893433 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (38207699, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p38207699 .nil)))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6418894411 : Nat.Prime 6418894411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (31, 1), (101, 1), (2531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p101 (.cons p2531 .nil)))))) (by decide +kernel)
private theorem row20028 : Covered 20028 20029 :=
  one (certified_pair (j:=20028) (d:=489) p6418893433 p6418894411 (by decide +kernel))
private theorem p176419 : Nat.Prime 176419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 6), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6419534573 : Nat.Prime 6419534573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (827, 1), (176419, 1)]) (.cons p2 (.cons p11 (.cons p827 (.cons p176419 .nil)))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3451363 : Nat.Prime 3451363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p3529 .nil)))) (by decide +kernel)
private theorem p641953519 : Nat.Prime 641953519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (3451363, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3451363 .nil)))) (by decide +kernel)
private theorem p6419535191 : Nat.Prime 6419535191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (641953519, 1)]) (.cons p2 (.cons p5 (.cons p641953519 .nil))) (by decide +kernel)
private theorem row20029 : Covered 20029 20030 :=
  one (certified_pair (j:=20029) (d:=309) p6419534573 p6419535191 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p9877193 : Nat.Prime 9877193 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (73, 1), (1301, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p1301 .nil)))) (by decide +kernel)
private theorem p6420175451 : Nat.Prime 6420175451 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (13, 1), (9877193, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p9877193 .nil)))) (by decide +kernel)
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p1286093 : Nat.Prime 1286093 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (11087, 1)]) (.cons p2 (.cons p29 (.cons p11087 .nil))) (by decide +kernel)
private theorem p200630509 : Nat.Prime 200630509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (1286093, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1286093 .nil)))) (by decide +kernel)
private theorem p802522037 : Nat.Prime 802522037 :=
  certified_prime (a:=2) (f:=[(2, 2), (200630509, 1)]) (.cons p2 (.cons p200630509 .nil)) (by decide +kernel)
private theorem p6420176297 : Nat.Prime 6420176297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (802522037, 1)]) (.cons p2 (.cons p802522037 .nil)) (by decide +kernel)
private theorem row20030 : Covered 20030 20031 :=
  one (certified_pair (j:=20030) (d:=423) p6420175451 p6420176297 (by decide +kernel))
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p38219147 : Nat.Prime 38219147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (23, 1), (6247, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 (.cons p6247 .nil))))) (by decide +kernel)
private theorem p6420816697 : Nat.Prime 6420816697 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (38219147, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p38219147 .nil)))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p18774319 : Nat.Prime 18774319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (37, 1), (4451, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p4451 .nil))))) (by decide +kernel)
private theorem p6420817099 : Nat.Prime 6420817099 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (19, 1), (18774319, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p18774319 .nil)))) (by decide +kernel)
private theorem row20031 : Covered 20031 20032 :=
  one (certified_pair (j:=20031) (d:=201) p6420816697 p6420817099 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p78310459 : Nat.Prime 78310459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (61, 1), (73, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 (.cons p977 .nil))))) (by decide +kernel)
private theorem p6421457639 : Nat.Prime 6421457639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (41, 1), (78310459, 1)]) (.cons p2 (.cons p41 (.cons p78310459 .nil))) (by decide +kernel)
private theorem p12421 : Nat.Prime 12421 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1605364567 : Nat.Prime 1605364567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (1657, 1), (12421, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1657 (.cons p12421 .nil))))) (by decide +kernel)
private theorem p6421458269 : Nat.Prime 6421458269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1605364567, 1)]) (.cons p2 (.cons p1605364567 .nil)) (by decide +kernel)
private theorem row20032 : Covered 20032 20033 :=
  one (certified_pair (j:=20032) (d:=315) p6421457639 p6421458269 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p12277 : Nat.Prime 12277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3211049351 : Nat.Prime 3211049351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (5231, 1), (12277, 1)]) (.cons p2 (.cons p5 (.cons p5231 (.cons p12277 .nil)))) (by decide +kernel)
private theorem p6422098703 : Nat.Prime 6422098703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3211049351, 1)]) (.cons p2 (.cons p3211049351 .nil)) (by decide +kernel)
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p3607921 : Nat.Prime 3607921 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (5011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5011 .nil)))) (by decide +kernel)
private theorem p6422099381 : Nat.Prime 6422099381 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (89, 1), (3607921, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p3607921 .nil)))) (by decide +kernel)
private theorem row20033 : Covered 20033 20034 :=
  one (certified_pair (j:=20033) (d:=339) p6422098703 p6422099381 (by decide +kernel))
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p6422740003 : Nat.Prime 6422740003 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (89, 1), (151, 1), (3793, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p151 (.cons p3793 .nil)))))) (by decide +kernel)
private theorem p13380709 : Nat.Prime 13380709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (167, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p167 (.cons p607 .nil))))) (by decide +kernel)
private theorem p6422740321 : Nat.Prime 6422740321 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (13380709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13380709 .nil)))) (by decide +kernel)
private theorem row20034 : Covered 20034 20035 :=
  one (certified_pair (j:=20034) (d:=159) p6422740003 p6422740321 (by decide +kernel))
private theorem p321169061 : Nat.Prime 321169061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1), (223, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p223 (.cons p673 .nil))))) (by decide +kernel)
private theorem p6423381221 : Nat.Prime 6423381221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (321169061, 1)]) (.cons p2 (.cons p5 (.cons p321169061 .nil))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p431911 : Nat.Prime 431911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (4799, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4799 .nil)))) (by decide +kernel)
private theorem p9502043 : Nat.Prime 9502043 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (431911, 1)]) (.cons p2 (.cons p11 (.cons p431911 .nil))) (by decide +kernel)
private theorem p19004087 : Nat.Prime 19004087 :=
  certified_prime (a:=5) (f:=[(2, 1), (9502043, 1)]) (.cons p2 (.cons p9502043 .nil)) (by decide +kernel)
private theorem p6423381407 : Nat.Prime 6423381407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 2), (19004087, 1)]) (.cons p2 (.cons p13 (.cons p19004087 .nil))) (by decide +kernel)
private theorem row20035 : Covered 20035 20036 :=
  one (certified_pair (j:=20035) (d:=93) p6423381221 p6423381407 (by decide +kernel))
private theorem p38238229 : Nat.Prime 38238229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 2), (53, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p409 .nil))))) (by decide +kernel)
private theorem p1606005619 : Nat.Prime 1606005619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (38238229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p38238229 .nil)))) (by decide +kernel)
private theorem p6424022477 : Nat.Prime 6424022477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1606005619, 1)]) (.cons p2 (.cons p1606005619 .nil)) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p26881 : Nat.Prime 26881 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p5645011 : Nat.Prime 5645011 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (26881, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p26881 .nil))))) (by decide +kernel)
private theorem p6424022519 : Nat.Prime 6424022519 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (569, 1), (5645011, 1)]) (.cons p2 (.cons p569 (.cons p5645011 .nil))) (by decide +kernel)
private theorem row20036 : Covered 20036 20037 :=
  one (certified_pair (j:=20036) (d:=21) p6424022477 p6424022519 (by decide +kernel))
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p1010167 : Nat.Prime 1010167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (5431, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p5431 .nil)))) (by decide +kernel)
private theorem p4040669 : Nat.Prime 4040669 :=
  certified_prime (a:=2) (f:=[(2, 2), (1010167, 1)]) (.cons p2 (.cons p1010167 .nil)) (by decide +kernel)
private theorem p6424663711 : Nat.Prime 6424663711 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (4040669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p4040669 .nil))))) (by decide +kernel)
private theorem p6424663717 : Nat.Prime 6424663717 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 4), (61, 2), (73, 2)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 .nil)))) (by decide +kernel)
private theorem row20037 : Covered 20037 20038 :=
  one (certified_pair (j:=20037) (d:=3) p6424663711 p6424663717 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p12611 : Nat.Prime 12611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p3212652251 : Nat.Prime 3212652251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (1019, 1), (12611, 1)]) (.cons p2 (.cons p5 (.cons p1019 (.cons p12611 .nil)))) (by decide +kernel)
private theorem p6425304503 : Nat.Prime 6425304503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3212652251, 1)]) (.cons p2 (.cons p3212652251 .nil)) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p6425305421 : Nat.Prime 6425305421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (877, 1), (4637, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p877 (.cons p4637 .nil))))) (by decide +kernel)
private theorem row20038 : Covered 20038 20039 :=
  one (certified_pair (j:=20038) (d:=459) p6425304503 p6425305421 (by decide +kernel))
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p69847223 : Nat.Prime 69847223 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (139, 1), (5843, 1)]) (.cons p2 (.cons p43 (.cons p139 (.cons p5843 .nil)))) (by decide +kernel)
private theorem p6425944517 : Nat.Prime 6425944517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (69847223, 1)]) (.cons p2 (.cons p23 (.cons p69847223 .nil))) (by decide +kernel)
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p166303 : Nat.Prime 166303 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (9239, 1)]) (.cons p2 (.cons p3 (.cons p9239 .nil))) (by decide +kernel)
private theorem p139694521 : Nat.Prime 139694521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (166303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p166303 .nil))))) (by decide +kernel)
private theorem p6425947967 : Nat.Prime 6425947967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (139694521, 1)]) (.cons p2 (.cons p23 (.cons p139694521 .nil))) (by decide +kernel)
private theorem row20039 : Covered 20039 20040 :=
  one (certified_pair (j:=20039) (d:=1725) p6425944517 p6425947967 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p1071097901 : Nat.Prime 1071097901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1867, 1), (5737, 1)]) (.cons p2 (.cons p5 (.cons p1867 (.cons p5737 .nil)))) (by decide +kernel)
private theorem p6426587407 : Nat.Prime 6426587407 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1071097901, 1)]) (.cons p2 (.cons p3 (.cons p1071097901 .nil))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p549281 : Nat.Prime 549281 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (3433, 1)]) (.cons p2 (.cons p5 (.cons p3433 .nil))) (by decide +kernel)
private theorem p6426587701 : Nat.Prime 6426587701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (13, 1), (549281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p549281 .nil))))) (by decide +kernel)
private theorem row20040 : Covered 20040 20041 :=
  one (certified_pair (j:=20040) (d:=147) p6426587407 p6426587701 (by decide +kernel))
private theorem p27773 : Nat.Prime 27773 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (131, 1)]) (.cons p2 (.cons p53 (.cons p131 .nil))) (by decide +kernel)
private theorem p5832331 : Nat.Prime 5832331 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (27773, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p27773 .nil))))) (by decide +kernel)
private theorem p6427228763 : Nat.Prime 6427228763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (5832331, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p5832331 .nil)))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p6751291 : Nat.Prime 6751291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p2473 .nil)))))) (by decide +kernel)
private theorem p6427229033 : Nat.Prime 6427229033 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (7, 1), (17, 1), (6751291, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p6751291 .nil)))) (by decide +kernel)
private theorem row20041 : Covered 20041 20042 :=
  one (certified_pair (j:=20041) (d:=135) p6427228763 p6427229033 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p10667 : Nat.Prime 10667 :=
  certified_prime (a:=2) (f:=[(2, 1), (5333, 1)]) (.cons p2 (.cons p5333 .nil)) (by decide +kernel)
private theorem p6427870199 : Nat.Prime 6427870199 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (503, 1), (599, 1), (10667, 1)]) (.cons p2 (.cons p503 (.cons p599 (.cons p10667 .nil)))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p1606967587 : Nat.Prime 1606967587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (199, 1), (7121, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p199 (.cons p7121 .nil))))) (by decide +kernel)
private theorem p6427870349 : Nat.Prime 6427870349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1606967587, 1)]) (.cons p2 (.cons p1606967587 .nil)) (by decide +kernel)
private theorem row20042 : Covered 20042 20043 :=
  one (certified_pair (j:=20042) (d:=75) p6427870199 p6427870349 (by decide +kernel))
private theorem p6428510353 : Nat.Prime 6428510353 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 3), (11, 1), (47, 1), (107, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p107 (.cons p269 .nil)))))) (by decide +kernel)
private theorem p9689 : Nat.Prime 9689 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p116269 : Nat.Prime 116269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (9689, 1)]) (.cons p2 (.cons p3 (.cons p9689 .nil))) (by decide +kernel)
private theorem p6428513011 : Nat.Prime 6428513011 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (97, 1), (116269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p97 (.cons p116269 .nil)))))) (by decide +kernel)
private theorem row20043 : Covered 20043 20044 :=
  one (certified_pair (j:=20043) (d:=1329) p6428510353 p6428513011 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p127979 : Nat.Prime 127979 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (1049, 1)]) (.cons p2 (.cons p61 (.cons p1049 .nil))) (by decide +kernel)
private theorem p3214576523 : Nat.Prime 3214576523 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (661, 1), (127979, 1)]) (.cons p2 (.cons p19 (.cons p661 (.cons p127979 .nil)))) (by decide +kernel)
private theorem p6429153047 : Nat.Prime 6429153047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3214576523, 1)]) (.cons p2 (.cons p3214576523 .nil)) (by decide +kernel)
private theorem p7297 : Nat.Prime 7297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p11593 : Nat.Prime 11593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6429153197 : Nat.Prime 6429153197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (7297, 1), (11593, 1)]) (.cons p2 (.cons p19 (.cons p7297 (.cons p11593 .nil)))) (by decide +kernel)
private theorem row20044 : Covered 20044 20045 :=
  one (certified_pair (j:=20044) (d:=75) p6429153047 p6429153197 (by decide +kernel))
private theorem p121721 : Nat.Prime 121721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p179 .nil)))) (by decide +kernel)
private theorem p1460653 : Nat.Prime 1460653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (121721, 1)]) (.cons p2 (.cons p3 (.cons p121721 .nil))) (by decide +kernel)
private theorem p6429794507 : Nat.Prime 6429794507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (71, 1), (1460653, 1)]) (.cons p2 (.cons p31 (.cons p71 (.cons p1460653 .nil)))) (by decide +kernel)
private theorem p20023 : Nat.Prime 20023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p71 .nil)))) (by decide +kernel)
private theorem p720829 : Nat.Prime 720829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (20023, 1)]) (.cons p2 (.cons p3 (.cons p20023 .nil))) (by decide +kernel)
private theorem p6429794681 : Nat.Prime 6429794681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (223, 1), (720829, 1)]) (.cons p2 (.cons p5 (.cons p223 (.cons p720829 .nil)))) (by decide +kernel)
private theorem row20045 : Covered 20045 20046 :=
  one (certified_pair (j:=20045) (d:=87) p6429794507 p6429794681 (by decide +kernel))
private theorem p16963 : Nat.Prime 16963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p257 .nil)))) (by decide +kernel)
private theorem p6430435819 : Nat.Prime 6430435819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1), (67, 1), (16963, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p67 (.cons p16963 .nil)))))) (by decide +kernel)
private theorem p68473 : Nat.Prime 68473 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p6430436377 : Nat.Prime 6430436377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (43, 1), (68473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p43 (.cons p68473 .nil)))))) (by decide +kernel)
private theorem row20046 : Covered 20046 20047 :=
  one (certified_pair (j:=20046) (d:=279) p6430435819 p6430436377 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6431077409 : Nat.Prime 6431077409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (59, 1), (463, 1), (1051, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p463 (.cons p1051 .nil))))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p441877 : Nat.Prime 441877 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (23, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p6431077859 : Nat.Prime 6431077859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (383, 1), (441877, 1)]) (.cons p2 (.cons p19 (.cons p383 (.cons p441877 .nil)))) (by decide +kernel)
private theorem row20047 : Covered 20047 20048 :=
  one (certified_pair (j:=20047) (d:=225) p6431077409 p6431077859 (by decide +kernel))
private theorem p37847 : Nat.Prime 37847 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (149, 1)]) (.cons p2 (.cons p127 (.cons p149 .nil))) (by decide +kernel)
private theorem p6431719181 : Nat.Prime 6431719181 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (293, 1), (37847, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p293 (.cons p37847 .nil))))) (by decide +kernel)
private theorem p174851 : Nat.Prime 174851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p269 .nil)))) (by decide +kernel)
private theorem p169255769 : Nat.Prime 169255769 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (174851, 1)]) (.cons p2 (.cons p11 (.cons p174851 .nil))) (by decide +kernel)
private theorem p6431719223 : Nat.Prime 6431719223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (169255769, 1)]) (.cons p2 (.cons p19 (.cons p169255769 .nil))) (by decide +kernel)
private theorem row20048 : Covered 20048 20049 :=
  one (certified_pair (j:=20048) (d:=21) p6431719181 p6431719223 (by decide +kernel))
private theorem p2858827 : Nat.Prime 2858827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (73, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 (.cons p107 .nil))))) (by decide +kernel)
private theorem p6432360751 : Nat.Prime 6432360751 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 3), (2858827, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2858827 .nil)))) (by decide +kernel)
private theorem p28297 : Nat.Prime 28297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p6432360853 : Nat.Prime 6432360853 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (997, 1), (28297, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p997 (.cons p28297 .nil))))) (by decide +kernel)
private theorem row20049 : Covered 20049 20050 :=
  one (certified_pair (j:=20049) (d:=51) p6432360751 p6432360853 (by decide +kernel))
private theorem p380651 : Nat.Prime 380651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (23, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p331 .nil)))) (by decide +kernel)
private theorem p19032551 : Nat.Prime 19032551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (380651, 1)]) (.cons p2 (.cons p5 (.cons p380651 .nil))) (by decide +kernel)
private theorem p6433002239 : Nat.Prime 6433002239 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (13, 2), (19032551, 1)]) (.cons p2 (.cons p13 (.cons p19032551 .nil))) (by decide +kernel)
private theorem p974107 : Nat.Prime 974107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p859 .nil)))) (by decide +kernel)
private theorem p6433002629 : Nat.Prime 6433002629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (127, 1), (974107, 1)]) (.cons p2 (.cons p13 (.cons p127 (.cons p974107 .nil)))) (by decide +kernel)
private theorem row20050 : Covered 20050 20051 :=
  one (certified_pair (j:=20050) (d:=195) p6433002239 p6433002629 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p22079 : Nat.Prime 22079 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p6433643969 : Nat.Prime 6433643969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (29, 1), (157, 1), (22079, 1)]) (.cons p2 (.cons p29 (.cons p157 (.cons p22079 .nil)))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7361149 : Nat.Prime 7361149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (619, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p619 (.cons p991 .nil)))) (by decide +kernel)
private theorem p6433644227 : Nat.Prime 6433644227 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (23, 1), (7361149, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p7361149 .nil)))) (by decide +kernel)
private theorem row20051 : Covered 20051 20052 :=
  one (certified_pair (j:=20051) (d:=129) p6433643969 p6433644227 (by decide +kernel))
private theorem p188137 : Nat.Prime 188137 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p28220551 : Nat.Prime 28220551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (188137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p188137 .nil)))) (by decide +kernel)
private theorem p6434285629 : Nat.Prime 6434285629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (28220551, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p28220551 .nil)))) (by decide +kernel)
private theorem p966109 : Nat.Prime 966109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p563 .nil))))) (by decide +kernel)
private theorem p357460331 : Nat.Prime 357460331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (966109, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p966109 .nil)))) (by decide +kernel)
private theorem p6434285959 : Nat.Prime 6434285959 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (357460331, 1)]) (.cons p2 (.cons p3 (.cons p357460331 .nil))) (by decide +kernel)
private theorem row20052 : Covered 20052 20053 :=
  one (certified_pair (j:=20052) (d:=165) p6434285629 p6434285959 (by decide +kernel))
private theorem p32497 : Nat.Prime 32497 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p4419593 : Nat.Prime 4419593 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (32497, 1)]) (.cons p2 (.cons p17 (.cons p32497 .nil))) (by decide +kernel)
private theorem p804365927 : Nat.Prime 804365927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (4419593, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p4419593 .nil)))) (by decide +kernel)
private theorem p6434927417 : Nat.Prime 6434927417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (804365927, 1)]) (.cons p2 (.cons p804365927 .nil)) (by decide +kernel)
private theorem p29789 : Nat.Prime 29789 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (677, 1)]) (.cons p2 (.cons p11 (.cons p677 .nil))) (by decide +kernel)
private theorem p238313 : Nat.Prime 238313 :=
  certified_prime (a:=3) (f:=[(2, 3), (29789, 1)]) (.cons p2 (.cons p29789 .nil)) (by decide +kernel)
private theorem p6434927627 : Nat.Prime 6434927627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (587, 1), (238313, 1)]) (.cons p2 (.cons p23 (.cons p587 (.cons p238313 .nil)))) (by decide +kernel)
private theorem row20053 : Covered 20053 20054 :=
  one (certified_pair (j:=20053) (d:=105) p6434927417 p6434927627 (by decide +kernel))
private theorem p353137 : Nat.Prime 353137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p48026633 : Nat.Prime 48026633 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (353137, 1)]) (.cons p2 (.cons p17 (.cons p353137 .nil))) (by decide +kernel)
private theorem p6435568823 : Nat.Prime 6435568823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (67, 1), (48026633, 1)]) (.cons p2 (.cons p67 (.cons p48026633 .nil))) (by decide +kernel)
private theorem p13990369 : Nat.Prime 13990369 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (109, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p191 .nil))))) (by decide +kernel)
private theorem p6435569741 : Nat.Prime 6435569741 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (23, 1), (13990369, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p13990369 .nil)))) (by decide +kernel)
private theorem row20054 : Covered 20054 20055 :=
  one (certified_pair (j:=20054) (d:=459) p6435568823 p6435569741 (by decide +kernel))
private theorem p12197 : Nat.Prime 12197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3049, 1)]) (.cons p2 (.cons p3049 .nil)) (by decide +kernel)
private theorem p25540519 : Nat.Prime 25540519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (349, 1), (12197, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p12197 .nil)))) (by decide +kernel)
private theorem p6436210789 : Nat.Prime 6436210789 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (25540519, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p25540519 .nil)))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6436211359 : Nat.Prime 6436211359 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (227, 1), (631, 1), (7489, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p631 (.cons p7489 .nil))))) (by decide +kernel)
private theorem row20055 : Covered 20055 20056 :=
  one (certified_pair (j:=20055) (d:=285) p6436210789 p6436211359 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p43399 : Nat.Prime 43399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (2411, 1)]) (.cons p2 (.cons p3 (.cons p2411 .nil))) (by decide +kernel)
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p74159 : Nat.Prime 74159 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (5297, 1)]) (.cons p2 (.cons p7 (.cons p5297 .nil))) (by decide +kernel)
private theorem p6436852883 : Nat.Prime 6436852883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43399, 1), (74159, 1)]) (.cons p2 (.cons p43399 (.cons p74159 .nil))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p10457 : Nat.Prime 10457 :=
  certified_prime (a:=3) (f:=[(2, 3), (1307, 1)]) (.cons p2 (.cons p1307 .nil)) (by decide +kernel)
private theorem p250969 : Nat.Prime 250969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (10457, 1)]) (.cons p2 (.cons p3 (.cons p10457 .nil))) (by decide +kernel)
private theorem p6436852913 : Nat.Prime 6436852913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (229, 1), (250969, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p250969 .nil)))) (by decide +kernel)
private theorem row20056 : Covered 20056 20057 :=
  one (certified_pair (j:=20056) (d:=15) p6436852883 p6436852913 (by decide +kernel))
private theorem p46751 : Nat.Prime 46751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p93503 : Nat.Prime 93503 :=
  certified_prime (a:=5) (f:=[(2, 1), (46751, 1)]) (.cons p2 (.cons p46751 .nil)) (by decide +kernel)
private theorem p61898987 : Nat.Prime 61898987 :=
  certified_prime (a:=2) (f:=[(2, 1), (331, 1), (93503, 1)]) (.cons p2 (.cons p331 (.cons p93503 .nil))) (by decide +kernel)
private theorem p6437494649 : Nat.Prime 6437494649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (61898987, 1)]) (.cons p2 (.cons p13 (.cons p61898987 .nil))) (by decide +kernel)
private theorem p10433 : Nat.Prime 10433 :=
  certified_prime (a:=3) (f:=[(2, 6), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p3218747429 : Nat.Prime 3218747429 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (349, 1), (10433, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p349 (.cons p10433 .nil))))) (by decide +kernel)
private theorem p6437494859 : Nat.Prime 6437494859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3218747429, 1)]) (.cons p2 (.cons p3218747429 .nil)) (by decide +kernel)
private theorem row20057 : Covered 20057 20058 :=
  one (certified_pair (j:=20057) (d:=105) p6437494649 p6437494859 (by decide +kernel))
private theorem p6438136357 : Nat.Prime 6438136357 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (23, 1), (41, 1), (199, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p199 (.cons p953 .nil)))))) (by decide +kernel)
private theorem p22877 : Nat.Prime 22877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p82540217 : Nat.Prime 82540217 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (41, 1), (22877, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p22877 .nil)))) (by decide +kernel)
private theorem p6438136927 : Nat.Prime 6438136927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (82540217, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p82540217 .nil)))) (by decide +kernel)
private theorem row20058 : Covered 20058 20059 :=
  one (certified_pair (j:=20058) (d:=285) p6438136357 p6438136927 (by decide +kernel))
private theorem p13913 : Nat.Prime 13913 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (47, 1)]) (.cons p2 (.cons p37 (.cons p47 .nil))) (by decide +kernel)
private theorem p27827 : Nat.Prime 27827 :=
  certified_prime (a:=2) (f:=[(2, 1), (13913, 1)]) (.cons p2 (.cons p13913 .nil)) (by decide +kernel)
private theorem p115693 : Nat.Prime 115693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p311 .nil)))) (by decide +kernel)
private theorem p6438778223 : Nat.Prime 6438778223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (27827, 1), (115693, 1)]) (.cons p2 (.cons p27827 (.cons p115693 .nil))) (by decide +kernel)
private theorem p199343 : Nat.Prime 199343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem p6438778901 : Nat.Prime 6438778901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (19, 1), (199343, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p199343 .nil))))) (by decide +kernel)
private theorem row20059 : Covered 20059 20060 :=
  one (certified_pair (j:=20059) (d:=339) p6438778223 p6438778901 (by decide +kernel))
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p28579 : Nat.Prime 28579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p433 .nil)))) (by decide +kernel)
private theorem p74876981 : Nat.Prime 74876981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (131, 1), (28579, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p28579 .nil)))) (by decide +kernel)
private theorem p6439420367 : Nat.Prime 6439420367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (74876981, 1)]) (.cons p2 (.cons p43 (.cons p74876981 .nil))) (by decide +kernel)
private theorem p59273 : Nat.Prime 59273 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (239, 1)]) (.cons p2 (.cons p31 (.cons p239 .nil))) (by decide +kernel)
private theorem p3319289 : Nat.Prime 3319289 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (59273, 1)]) (.cons p2 (.cons p7 (.cons p59273 .nil))) (by decide +kernel)
private theorem p6439420661 : Nat.Prime 6439420661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (97, 1), (3319289, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p3319289 .nil)))) (by decide +kernel)
private theorem row20060 : Covered 20060 20061 :=
  one (certified_pair (j:=20060) (d:=147) p6439420367 p6439420661 (by decide +kernel))
private theorem p11941 : Nat.Prime 11941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p71647 : Nat.Prime 71647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11941, 1)]) (.cons p2 (.cons p3 (.cons p11941 .nil))) (by decide +kernel)
private theorem p6440062243 : Nat.Prime 6440062243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (211, 1), (71647, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p211 (.cons p71647 .nil))))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p22361329 : Nat.Prime 22361329 :=
  certified_prime (a:=41) (f:=[(2, 4), (3, 2), (11, 1), (19, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p743 .nil))))) (by decide +kernel)
private theorem p6440062753 : Nat.Prime 6440062753 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (22361329, 1)]) (.cons p2 (.cons p3 (.cons p22361329 .nil))) (by decide +kernel)
private theorem row20061 : Covered 20061 20062 :=
  one (certified_pair (j:=20061) (d:=255) p6440062243 p6440062753 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p34949 : Nat.Prime 34949 :=
  certified_prime (a:=2) (f:=[(2, 2), (8737, 1)]) (.cons p2 (.cons p8737 .nil)) (by decide +kernel)
private theorem p279593 : Nat.Prime 279593 :=
  certified_prime (a:=3) (f:=[(2, 3), (34949, 1)]) (.cons p2 (.cons p34949 .nil)) (by decide +kernel)
private theorem p6440704349 : Nat.Prime 6440704349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (443, 1), (279593, 1)]) (.cons p2 (.cons p13 (.cons p443 (.cons p279593 .nil)))) (by decide +kernel)
private theorem p312929 : Nat.Prime 312929 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p6440704679 : Nat.Prime 6440704679 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (41, 1), (251, 1), (312929, 1)]) (.cons p2 (.cons p41 (.cons p251 (.cons p312929 .nil)))) (by decide +kernel)
private theorem row20062 : Covered 20062 20063 :=
  one (certified_pair (j:=20062) (d:=165) p6440704349 p6440704679 (by decide +kernel))
private theorem p266083 : Nat.Prime 266083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p727 .nil)))) (by decide +kernel)
private theorem p1064333 : Nat.Prime 1064333 :=
  certified_prime (a:=2) (f:=[(2, 2), (266083, 1)]) (.cons p2 (.cons p266083 .nil)) (by decide +kernel)
private theorem p2128667 : Nat.Prime 2128667 :=
  certified_prime (a:=2) (f:=[(2, 1), (1064333, 1)]) (.cons p2 (.cons p1064333 .nil)) (by decide +kernel)
private theorem p6441346343 : Nat.Prime 6441346343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (89, 1), (2128667, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p2128667 .nil)))) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p6441346781 : Nat.Prime 6441346781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (31, 1), (241, 1), (3919, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p241 (.cons p3919 .nil)))))) (by decide +kernel)
private theorem row20063 : Covered 20063 20064 :=
  one (certified_pair (j:=20063) (d:=219) p6441346343 p6441346781 (by decide +kernel))
private theorem p13679 : Nat.Prime 13679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p977 .nil))) (by decide +kernel)
private theorem p6441988261 : Nat.Prime 6441988261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (167, 1), (13679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p167 (.cons p13679 .nil)))))) (by decide +kernel)
private theorem p17042299 : Nat.Prime 17042299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 5), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6441989023 : Nat.Prime 6441989023 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (3, 3), (7, 1), (17042299, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17042299 .nil)))) (by decide +kernel)
private theorem row20064 : Covered 20064 20065 :=
  one (certified_pair (j:=20064) (d:=381) p6441988261 p6441989023 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p49558693 : Nat.Prime 49558693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1279, 1), (3229, 1)]) (.cons p2 (.cons p3 (.cons p1279 (.cons p3229 .nil)))) (by decide +kernel)
private theorem p6442630091 : Nat.Prime 6442630091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (49558693, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p49558693 .nil)))) (by decide +kernel)
private theorem p112429 : Nat.Prime 112429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p6442631417 : Nat.Prime 6442631417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (19, 1), (29, 1), (112429, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p29 (.cons p112429 .nil))))) (by decide +kernel)
private theorem row20065 : Covered 20065 20066 :=
  one (certified_pair (j:=20065) (d:=663) p6442630091 p6442631417 (by decide +kernel))
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p50993 : Nat.Prime 50993 :=
  certified_prime (a:=3) (f:=[(2, 4), (3187, 1)]) (.cons p2 (.cons p3187 .nil)) (by decide +kernel)
private theorem p6443271509 : Nat.Prime 6443271509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (1019, 1), (50993, 1)]) (.cons p2 (.cons p31 (.cons p1019 (.cons p50993 .nil)))) (by decide +kernel)
private theorem p147221 : Nat.Prime 147221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p433 .nil)))) (by decide +kernel)
private theorem p6443274287 : Nat.Prime 6443274287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (79, 1), (277, 1), (147221, 1)]) (.cons p2 (.cons p79 (.cons p277 (.cons p147221 .nil)))) (by decide +kernel)
private theorem row20066 : Covered 20066 20067 :=
  one (certified_pair (j:=20066) (d:=1389) p6443271509 p6443274287 (by decide +kernel))
private theorem p18869 : Nat.Prime 18869 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (89, 1)]) (.cons p2 (.cons p53 (.cons p89 .nil))) (by decide +kernel)
private theorem p1073985743 : Nat.Prime 1073985743 :=
  certified_prime (a:=5) (f:=[(2, 1), (149, 1), (191, 1), (18869, 1)]) (.cons p2 (.cons p149 (.cons p191 (.cons p18869 .nil)))) (by decide +kernel)
private theorem p6443914459 : Nat.Prime 6443914459 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (1073985743, 1)]) (.cons p2 (.cons p3 (.cons p1073985743 .nil))) (by decide +kernel)
private theorem p8087 : Nat.Prime 8087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p13 (.cons p311 .nil))) (by decide +kernel)
private theorem p6443915689 : Nat.Prime 6443915689 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 3), (7, 1), (17, 1), (31, 1), (8087, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31 (.cons p8087 .nil)))))) (by decide +kernel)
private theorem row20067 : Covered 20067 20068 :=
  one (certified_pair (j:=20067) (d:=615) p6443914459 p6443915689 (by decide +kernel))
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p8117 : Nat.Prime 8117 :=
  certified_prime (a:=2) (f:=[(2, 2), (2029, 1)]) (.cons p2 (.cons p2029 .nil)) (by decide +kernel)
private theorem p6444557087 : Nat.Prime 6444557087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (151, 1), (239, 1), (8117, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p239 (.cons p8117 .nil))))) (by decide +kernel)
private theorem p935621 : Nat.Prime 935621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p163 .nil))))) (by decide +kernel)
private theorem p230162767 : Nat.Prime 230162767 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (41, 1), (935621, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p935621 .nil)))) (by decide +kernel)
private theorem p6444557477 : Nat.Prime 6444557477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (230162767, 1)]) (.cons p2 (.cons p7 (.cons p230162767 .nil))) (by decide +kernel)
private theorem row20068 : Covered 20068 20069 :=
  one (certified_pair (j:=20068) (d:=195) p6444557087 p6444557477 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p19661 : Nat.Prime 19661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (983, 1)]) (.cons p2 (.cons p5 (.cons p983 .nil))) (by decide +kernel)
private theorem p707797 : Nat.Prime 707797 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19661, 1)]) (.cons p2 (.cons p3 (.cons p19661 .nil))) (by decide +kernel)
private theorem p6445199483 : Nat.Prime 6445199483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (157, 1), (707797, 1)]) (.cons p2 (.cons p29 (.cons p157 (.cons p707797 .nil)))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p14159 : Nat.Prime 14159 :=
  certified_prime (a:=13) (f:=[(2, 1), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p283181 : Nat.Prime 283181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (14159, 1)]) (.cons p2 (.cons p5 (.cons p14159 .nil))) (by decide +kernel)
private theorem p6445199561 : Nat.Prime 6445199561 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (5, 1), (569, 1), (283181, 1)]) (.cons p2 (.cons p5 (.cons p569 (.cons p283181 .nil)))) (by decide +kernel)
private theorem row20069 : Covered 20069 20070 :=
  one (certified_pair (j:=20069) (d:=39) p6445199483 p6445199561 (by decide +kernel))
private theorem p326537 : Nat.Prime 326537 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 4), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p4571519 : Nat.Prime 4571519 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (326537, 1)]) (.cons p2 (.cons p7 (.cons p326537 .nil))) (by decide +kernel)
private theorem p6445841791 : Nat.Prime 6445841791 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (4571519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p4571519 .nil))))) (by decide +kernel)
private theorem p13381 : Nat.Prime 13381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p6445841797 : Nat.Prime 6445841797 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (13381, 2)]) (.cons p2 (.cons p3 (.cons p13381 .nil))) (by decide +kernel)
private theorem row20070 : Covered 20070 20071 :=
  one (certified_pair (j:=20070) (d:=3) p6445841791 p6445841797 (by decide +kernel))
private theorem p701009 : Nat.Prime 701009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (569, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p569 .nil)))) (by decide +kernel)
private theorem p1402019 : Nat.Prime 1402019 :=
  certified_prime (a:=2) (f:=[(2, 1), (701009, 1)]) (.cons p2 (.cons p701009 .nil)) (by decide +kernel)
private theorem p6446483363 : Nat.Prime 6446483363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 2), (19, 1), (1402019, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1402019 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p71947 : Nat.Prime 71947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p571 .nil)))) (by decide +kernel)
private theorem p287789 : Nat.Prime 287789 :=
  certified_prime (a:=2) (f:=[(2, 2), (71947, 1)]) (.cons p2 (.cons p71947 .nil)) (by decide +kernel)
private theorem p575579 : Nat.Prime 575579 :=
  certified_prime (a:=2) (f:=[(2, 1), (287789, 1)]) (.cons p2 (.cons p287789 .nil)) (by decide +kernel)
private theorem p201452651 : Nat.Prime 201452651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (575579, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p575579 .nil)))) (by decide +kernel)
private theorem p6446484833 : Nat.Prime 6446484833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (201452651, 1)]) (.cons p2 (.cons p201452651 .nil)) (by decide +kernel)
private theorem row20071 : Covered 20071 20072 :=
  one (certified_pair (j:=20071) (d:=735) p6446483363 p6446484833 (by decide +kernel))
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6447125801 : Nat.Prime 6447125801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (31, 1), (139, 1), (7481, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p139 (.cons p7481 .nil))))) (by decide +kernel)
private theorem p9677 : Nat.Prime 9677 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p41 (.cons p59 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p11897 : Nat.Prime 11897 :=
  certified_prime (a:=3) (f:=[(2, 3), (1487, 1)]) (.cons p2 (.cons p1487 .nil)) (by decide +kernel)
private theorem p3223563533 : Nat.Prime 3223563533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (9677, 1), (11897, 1)]) (.cons p2 (.cons p7 (.cons p9677 (.cons p11897 .nil)))) (by decide +kernel)
private theorem p6447127067 : Nat.Prime 6447127067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3223563533, 1)]) (.cons p2 (.cons p3223563533 .nil)) (by decide +kernel)
private theorem row20072 : Covered 20072 20073 :=
  one (certified_pair (j:=20072) (d:=633) p6447125801 p6447127067 (by decide +kernel))
private theorem p31387 : Nat.Prime 31387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p5231 .nil))) (by decide +kernel)
private theorem p6447768637 : Nat.Prime 6447768637 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (53, 1), (31387, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p53 (.cons p31387 .nil)))))) (by decide +kernel)
private theorem p39801043 : Nat.Prime 39801043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1487, 2)]) (.cons p2 (.cons p3 (.cons p1487 .nil))) (by decide +kernel)
private theorem p6447768967 : Nat.Prime 6447768967 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (39801043, 1)]) (.cons p2 (.cons p3 (.cons p39801043 .nil))) (by decide +kernel)
private theorem row20073 : Covered 20073 20074 :=
  one (certified_pair (j:=20073) (d:=165) p6447768637 p6447768967 (by decide +kernel))
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p6448410977 : Nat.Prime 6448410977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 3), (313, 1), (1877, 1)]) (.cons p2 (.cons p7 (.cons p313 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3224205713 : Nat.Prime 3224205713 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (337, 1), (6571, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p337 (.cons p6571 .nil))))) (by decide +kernel)
private theorem p6448411427 : Nat.Prime 6448411427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3224205713, 1)]) (.cons p2 (.cons p3224205713 .nil)) (by decide +kernel)
private theorem row20074 : Covered 20074 20075 :=
  one (certified_pair (j:=20074) (d:=225) p6448410977 p6448411427 (by decide +kernel))
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p340643 : Nat.Prime 340643 :=
  certified_prime (a:=2) (f:=[(2, 1), (181, 1), (941, 1)]) (.cons p2 (.cons p181 (.cons p941 .nil))) (by decide +kernel)
private theorem p6449053277 : Nat.Prime 6449053277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (4733, 1), (340643, 1)]) (.cons p2 (.cons p4733 (.cons p340643 .nil))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6449053991 : Nat.Prime 6449053991 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (347, 1), (577, 1), (3221, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p577 (.cons p3221 .nil))))) (by decide +kernel)
private theorem row20075 : Covered 20075 20076 :=
  one (certified_pair (j:=20075) (d:=357) p6449053277 p6449053991 (by decide +kernel))
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p436439 : Nat.Prime 436439 :=
  certified_prime (a:=11) (f:=[(2, 1), (67, 1), (3257, 1)]) (.cons p2 (.cons p67 (.cons p3257 .nil))) (by decide +kernel)
private theorem p6449695543 : Nat.Prime 6449695543 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (821, 1), (436439, 1)]) (.cons p2 (.cons p3 (.cons p821 (.cons p436439 .nil)))) (by decide +kernel)
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p69929 : Nat.Prime 69929 :=
  certified_prime (a:=3) (f:=[(2, 3), (8741, 1)]) (.cons p2 (.cons p8741 .nil)) (by decide +kernel)
private theorem p1258723 : Nat.Prime 1258723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (69929, 1)]) (.cons p2 (.cons p3 (.cons p69929 .nil))) (by decide +kernel)
private theorem p6449696653 : Nat.Prime 6449696653 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 2), (3, 1), (7, 1), (61, 1), (1258723, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p1258723 .nil))))) (by decide +kernel)
private theorem row20076 : Covered 20076 20077 :=
  one (certified_pair (j:=20076) (d:=555) p6449695543 p6449696653 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p6450338561 : Nat.Prime 6450338561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (5, 1), (17, 1), (251, 1), (1181, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p251 (.cons p1181 .nil))))) (by decide +kernel)
private theorem p333041 : Nat.Prime 333041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p181 .nil)))) (by decide +kernel)
private theorem p11989477 : Nat.Prime 11989477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (333041, 1)]) (.cons p2 (.cons p3 (.cons p333041 .nil))) (by decide +kernel)
private theorem p6450338627 : Nat.Prime 6450338627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (269, 1), (11989477, 1)]) (.cons p2 (.cons p269 (.cons p11989477 .nil))) (by decide +kernel)
private theorem row20077 : Covered 20077 20078 :=
  one (certified_pair (j:=20077) (d:=33) p6450338561 p6450338627 (by decide +kernel))
private theorem p1233929 : Nat.Prime 1233929 :=
  certified_prime (a:=6) (f:=[(2, 3), (17, 1), (43, 1), (211, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p211 .nil)))) (by decide +kernel)
private theorem p6450980813 : Nat.Prime 6450980813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1307, 1), (1233929, 1)]) (.cons p2 (.cons p1307 (.cons p1233929 .nil))) (by decide +kernel)
private theorem p3728891 : Nat.Prime 3728891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (109, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 (.cons p311 .nil))))) (by decide +kernel)
private theorem p6450981431 : Nat.Prime 6450981431 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (173, 1), (3728891, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p3728891 .nil)))) (by decide +kernel)
private theorem row20078 : Covered 20078 20079 :=
  one (certified_pair (j:=20078) (d:=309) p6450980813 p6450981431 (by decide +kernel))
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p15803 : Nat.Prime 15803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7901, 1)]) (.cons p2 (.cons p7901 .nil)) (by decide +kernel)
private theorem p31607 : Nat.Prime 31607 :=
  certified_prime (a:=5) (f:=[(2, 1), (15803, 1)]) (.cons p2 (.cons p15803 .nil)) (by decide +kernel)
private theorem p2654989 : Nat.Prime 2654989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (31607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31607 .nil)))) (by decide +kernel)
private theorem p6451623271 : Nat.Prime 6451623271 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 5), (5, 1), (2654989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2654989 .nil)))) (by decide +kernel)
private theorem p9551 : Nat.Prime 9551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p6451624093 : Nat.Prime 6451624093 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (181, 1), (311, 1), (9551, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p311 (.cons p9551 .nil))))) (by decide +kernel)
private theorem row20079 : Covered 20079 20080 :=
  one (certified_pair (j:=20079) (d:=411) p6451623271 p6451624093 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p11657 : Nat.Prime 11657 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (47, 1)]) (.cons p2 (.cons p31 (.cons p47 .nil))) (by decide +kernel)
private theorem p93257 : Nat.Prime 93257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11657, 1)]) (.cons p2 (.cons p11657 .nil)) (by decide +kernel)
private theorem p6452265317 : Nat.Prime 6452265317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (353, 1), (93257, 1)]) (.cons p2 (.cons p7 (.cons p353 (.cons p93257 .nil)))) (by decide +kernel)
private theorem p13187 : Nat.Prime 13187 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p19 (.cons p347 .nil))) (by decide +kernel)
private theorem p6452267231 : Nat.Prime 6452267231 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (113, 1), (433, 1), (13187, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p433 (.cons p13187 .nil))))) (by decide +kernel)
private theorem row20080 : Covered 20080 20081 :=
  one (certified_pair (j:=20080) (d:=957) p6452265317 p6452267231 (by decide +kernel))
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p6452908703 : Nat.Prime 6452908703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (239, 1), (2707, 1), (4987, 1)]) (.cons p2 (.cons p239 (.cons p2707 (.cons p4987 .nil)))) (by decide +kernel)
private theorem p35461 : Nat.Prime 35461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p6452909093 : Nat.Prime 6452909093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (67, 1), (97, 1), (35461, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p97 (.cons p35461 .nil))))) (by decide +kernel)
private theorem row20081 : Covered 20081 20082 :=
  one (certified_pair (j:=20081) (d:=195) p6452908703 p6452909093 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p25541 : Nat.Prime 25541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p1277 .nil))) (by decide +kernel)
private theorem p204329 : Nat.Prime 204329 :=
  certified_prime (a:=3) (f:=[(2, 3), (25541, 1)]) (.cons p2 (.cons p25541 .nil)) (by decide +kernel)
private theorem p408659 : Nat.Prime 408659 :=
  certified_prime (a:=2) (f:=[(2, 1), (204329, 1)]) (.cons p2 (.cons p204329 .nil)) (by decide +kernel)
private theorem p817319 : Nat.Prime 817319 :=
  certified_prime (a:=17) (f:=[(2, 1), (408659, 1)]) (.cons p2 (.cons p408659 .nil)) (by decide +kernel)
private theorem p11442467 : Nat.Prime 11442467 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (817319, 1)]) (.cons p2 (.cons p7 (.cons p817319 .nil))) (by decide +kernel)
private theorem p6453551389 : Nat.Prime 6453551389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (11442467, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p11442467 .nil)))) (by decide +kernel)
private theorem p13278913 : Nat.Prime 13278913 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (23, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p97 .nil))))) (by decide +kernel)
private theorem p6453551719 : Nat.Prime 6453551719 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (13278913, 1)]) (.cons p2 (.cons p3 (.cons p13278913 .nil))) (by decide +kernel)
private theorem row20082 : Covered 20082 20083 :=
  one (certified_pair (j:=20082) (d:=165) p6453551389 p6453551719 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p104099903 : Nat.Prime 104099903 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (701, 1), (1811, 1)]) (.cons p2 (.cons p41 (.cons p701 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p6454193987 : Nat.Prime 6454193987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (104099903, 1)]) (.cons p2 (.cons p31 (.cons p104099903 .nil))) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p6454194497 : Nat.Prime 6454194497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (23, 1), (911, 1), (4813, 1)]) (.cons p2 (.cons p23 (.cons p911 (.cons p4813 .nil)))) (by decide +kernel)
private theorem row20083 : Covered 20083 20084 :=
  one (certified_pair (j:=20083) (d:=255) p6454193987 p6454194497 (by decide +kernel))
private theorem p21523 : Nat.Prime 21523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p211 .nil)))) (by decide +kernel)
private theorem p2066209 : Nat.Prime 2066209 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (21523, 1)]) (.cons p2 (.cons p3 (.cons p21523 .nil))) (by decide +kernel)
private theorem p6454836917 : Nat.Prime 6454836917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (71, 1), (2066209, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p2066209 .nil)))) (by decide +kernel)
private theorem p706837 : Nat.Prime 706837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (23, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p197 .nil))))) (by decide +kernel)
private theorem p4241023 : Nat.Prime 4241023 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (706837, 1)]) (.cons p2 (.cons p3 (.cons p706837 .nil))) (by decide +kernel)
private theorem p6454837007 : Nat.Prime 6454837007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (761, 1), (4241023, 1)]) (.cons p2 (.cons p761 (.cons p4241023 .nil))) (by decide +kernel)
private theorem row20084 : Covered 20084 20085 :=
  one (certified_pair (j:=20084) (d:=45) p6454836917 p6454837007 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p358877 : Nat.Prime 358877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (1831, 1)]) (.cons p2 (.cons p7 (.cons p1831 .nil))) (by decide +kernel)
private theorem p6455479477 : Nat.Prime 6455479477 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (1499, 1), (358877, 1)]) (.cons p2 (.cons p3 (.cons p1499 (.cons p358877 .nil)))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1195459 : Nat.Prime 1195459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (59, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p307 .nil))))) (by decide +kernel)
private theorem p4781837 : Nat.Prime 4781837 :=
  certified_prime (a:=2) (f:=[(2, 2), (1195459, 1)]) (.cons p2 (.cons p1195459 .nil)) (by decide +kernel)
private theorem p6455479951 : Nat.Prime 6455479951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 3), (5, 2), (4781837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4781837 .nil)))) (by decide +kernel)
private theorem row20085 : Covered 20085 20086 :=
  one (certified_pair (j:=20085) (d:=237) p6455479477 p6455479951 (by decide +kernel))
private theorem p17483 : Nat.Prime 17483 :=
  certified_prime (a:=2) (f:=[(2, 1), (8741, 1)]) (.cons p2 (.cons p8741 .nil)) (by decide +kernel)
private theorem p201753821 : Nat.Prime 201753821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (577, 1), (17483, 1)]) (.cons p2 (.cons p5 (.cons p577 (.cons p17483 .nil)))) (by decide +kernel)
private theorem p6456122273 : Nat.Prime 6456122273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (201753821, 1)]) (.cons p2 (.cons p201753821 .nil)) (by decide +kernel)
private theorem p461151623 : Nat.Prime 461151623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (53, 1), (13469, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p53 (.cons p13469 .nil))))) (by decide +kernel)
private theorem p6456122723 : Nat.Prime 6456122723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (461151623, 1)]) (.cons p2 (.cons p7 (.cons p461151623 .nil))) (by decide +kernel)
private theorem row20086 : Covered 20086 20087 :=
  one (certified_pair (j:=20086) (d:=225) p6456122273 p6456122723 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p653651 : Nat.Prime 653651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p769 .nil)))) (by decide +kernel)
private theorem p6456764579 : Nat.Prime 6456764579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (449, 1), (653651, 1)]) (.cons p2 (.cons p11 (.cons p449 (.cons p653651 .nil)))) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p66373 : Nat.Prime 66373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5531, 1)]) (.cons p2 (.cons p3 (.cons p5531 .nil))) (by decide +kernel)
private theorem p10619681 : Nat.Prime 10619681 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (66373, 1)]) (.cons p2 (.cons p5 (.cons p66373 .nil))) (by decide +kernel)
private theorem p6456766049 : Nat.Prime 6456766049 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (19, 1), (10619681, 1)]) (.cons p2 (.cons p19 (.cons p10619681 .nil))) (by decide +kernel)
private theorem row20087 : Covered 20087 20088 :=
  one (certified_pair (j:=20087) (d:=735) p6456764579 p6456766049 (by decide +kernel))
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p25097 : Nat.Prime 25097 :=
  certified_prime (a:=3) (f:=[(2, 3), (3137, 1)]) (.cons p2 (.cons p3137 .nil)) (by decide +kernel)
private theorem p6457407907 : Nat.Prime 6457407907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1), (61, 1), (25097, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p61 (.cons p25097 .nil)))))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p163661 : Nat.Prime 163661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (167, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p167 .nil)))) (by decide +kernel)
private theorem p6457408417 : Nat.Prime 6457408417 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (137, 1), (163661, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p163661 .nil)))) (by decide +kernel)
private theorem row20088 : Covered 20088 20089 :=
  one (certified_pair (j:=20088) (d:=255) p6457407907 p6457408417 (by decide +kernel))
private theorem p193031 : Nat.Prime 193031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (97, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p199 .nil)))) (by decide +kernel)
private theorem p1158187 : Nat.Prime 1158187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (193031, 1)]) (.cons p2 (.cons p3 (.cons p193031 .nil))) (by decide +kernel)
private theorem p39378359 : Nat.Prime 39378359 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (1158187, 1)]) (.cons p2 (.cons p17 (.cons p1158187 .nil))) (by decide +kernel)
private theorem p6458050877 : Nat.Prime 6458050877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (39378359, 1)]) (.cons p2 (.cons p41 (.cons p39378359 .nil))) (by decide +kernel)
private theorem p17923 : Nat.Prime 17923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p103 .nil)))) (by decide +kernel)
private theorem p180161 : Nat.Prime 180161 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p563 .nil))) (by decide +kernel)
private theorem p6458051207 : Nat.Prime 6458051207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17923, 1), (180161, 1)]) (.cons p2 (.cons p17923 (.cons p180161 .nil))) (by decide +kernel)
private theorem row20089 : Covered 20089 20090 :=
  one (certified_pair (j:=20089) (d:=165) p6458050877 p6458051207 (by decide +kernel))
private theorem p1364897 : Nat.Prime 1364897 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p193 .nil)))) (by decide +kernel)
private theorem p35487323 : Nat.Prime 35487323 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1364897, 1)]) (.cons p2 (.cons p13 (.cons p1364897 .nil))) (by decide +kernel)
private theorem p6458692787 : Nat.Prime 6458692787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (35487323, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p35487323 .nil)))) (by decide +kernel)
private theorem p589297 : Nat.Prime 589297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (12277, 1)]) (.cons p2 (.cons p3 (.cons p12277 .nil))) (by decide +kernel)
private theorem p6458695121 : Nat.Prime 6458695121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (137, 1), (589297, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p589297 .nil)))) (by decide +kernel)
private theorem row20090 : Covered 20090 20091 :=
  one (certified_pair (j:=20090) (d:=1167) p6458692787 p6458695121 (by decide +kernel))
private theorem p31769 : Nat.Prime 31769 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (19, 2)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p6459336619 : Nat.Prime 6459336619 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (103, 1), (31769, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p103 (.cons p31769 .nil)))))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p269139049 : Nat.Prime 269139049 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (1439, 1), (7793, 1)]) (.cons p2 (.cons p3 (.cons p1439 (.cons p7793 .nil)))) (by decide +kernel)
private theorem p6459337177 : Nat.Prime 6459337177 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (269139049, 1)]) (.cons p2 (.cons p3 (.cons p269139049 .nil))) (by decide +kernel)
private theorem row20091 : Covered 20091 20092 :=
  one (certified_pair (j:=20091) (d:=279) p6459336619 p6459337177 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p40213 : Nat.Prime 40213 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p2654059 : Nat.Prime 2654059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (40213, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p40213 .nil)))) (by decide +kernel)
private theorem p6459979607 : Nat.Prime 6459979607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1217, 1), (2654059, 1)]) (.cons p2 (.cons p1217 (.cons p2654059 .nil))) (by decide +kernel)
private theorem p1981589 : Nat.Prime 1981589 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (17, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p181 .nil))))) (by decide +kernel)
private theorem p6459980141 : Nat.Prime 6459980141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (163, 1), (1981589, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p1981589 .nil)))) (by decide +kernel)
private theorem row20092 : Covered 20092 20093 :=
  one (certified_pair (j:=20092) (d:=267) p6459979607 p6459980141 (by decide +kernel))
private theorem p3230311361 : Nat.Prime 3230311361 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (23, 1), (43, 1), (59, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p43 (.cons p59 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p6460622723 : Nat.Prime 6460622723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3230311361, 1)]) (.cons p2 (.cons p3230311361 .nil)) (by decide +kernel)
private theorem p19813 : Nat.Prime 19813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p6460623041 : Nat.Prime 6460623041 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 6), (5, 1), (1019, 1), (19813, 1)]) (.cons p2 (.cons p5 (.cons p1019 (.cons p19813 .nil)))) (by decide +kernel)
private theorem row20093 : Covered 20093 20094 :=
  one (certified_pair (j:=20093) (d:=159) p6460622723 p6460623041 (by decide +kernel))
private theorem p107687761 : Nat.Prime 107687761 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (37, 1), (67, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p67 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p6461265661 : Nat.Prime 6461265661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (107687761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107687761 .nil)))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p153839671 : Nat.Prime 153839671 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (83, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p83 (.cons p1993 .nil)))))) (by decide +kernel)
private theorem p6461266183 : Nat.Prime 6461266183 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (153839671, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p153839671 .nil)))) (by decide +kernel)
private theorem row20094 : Covered 20094 20095 :=
  one (certified_pair (j:=20094) (d:=261) p6461265661 p6461266183 (by decide +kernel))
private theorem p37747 : Nat.Prime 37747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p6461908931 : Nat.Prime 6461908931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (19, 1), (53, 1), (37747, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p53 (.cons p37747 .nil)))))) (by decide +kernel)
private theorem p100967329 : Nat.Prime 100967329 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 2), (7, 1), (11, 1), (29, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p157 .nil)))))) (by decide +kernel)
private theorem p6461909057 : Nat.Prime 6461909057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (100967329, 1)]) (.cons p2 (.cons p100967329 .nil)) (by decide +kernel)
private theorem row20095 : Covered 20095 20096 :=
  one (certified_pair (j:=20095) (d:=63) p6461908931 p6461909057 (by decide +kernel))
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p17077 : Nat.Prime 17077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p6462551573 : Nat.Prime 6462551573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (2557, 1), (17077, 1)]) (.cons p2 (.cons p37 (.cons p2557 (.cons p17077 .nil)))) (by decide +kernel)
private theorem p1052533 : Nat.Prime 1052533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p173 .nil)))) (by decide +kernel)
private theorem p3231276311 : Nat.Prime 3231276311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (307, 1), (1052533, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p1052533 .nil)))) (by decide +kernel)
private theorem p6462552623 : Nat.Prime 6462552623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3231276311, 1)]) (.cons p2 (.cons p3231276311 .nil)) (by decide +kernel)
private theorem row20096 : Covered 20096 20097 :=
  one (certified_pair (j:=20096) (d:=525) p6462551573 p6462552623 (by decide +kernel))
private theorem p63127 : Nat.Prime 63127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167 .nil)))) (by decide +kernel)
private theorem p6463194769 : Nat.Prime 6463194769 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 4), (79, 1), (63127, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p63127 .nil)))) (by decide +kernel)
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1175981 : Nat.Prime 1175981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (4523, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p4523 .nil)))) (by decide +kernel)
private theorem p2351963 : Nat.Prime 2351963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1175981, 1)]) (.cons p2 (.cons p1175981 .nil)) (by decide +kernel)
private theorem p4703927 : Nat.Prime 4703927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351963, 1)]) (.cons p2 (.cons p2351963 .nil)) (by decide +kernel)
private theorem p6463195699 : Nat.Prime 6463195699 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (229, 1), (4703927, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p4703927 .nil)))) (by decide +kernel)
private theorem row20097 : Covered 20097 20098 :=
  one (certified_pair (j:=20097) (d:=465) p6463194769 p6463195699 (by decide +kernel))
private theorem p15889 : Nat.Prime 15889 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p2764687 : Nat.Prime 2764687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (15889, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p15889 .nil)))) (by decide +kernel)
private theorem p6463838207 : Nat.Prime 6463838207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (167, 1), (2764687, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p2764687 .nil)))) (by decide +kernel)
private theorem p443701 : Nat.Prime 443701 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p2662207 : Nat.Prime 2662207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (443701, 1)]) (.cons p2 (.cons p3 (.cons p443701 .nil))) (by decide +kernel)
private theorem p6463838597 : Nat.Prime 6463838597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (607, 1), (2662207, 1)]) (.cons p2 (.cons p607 (.cons p2662207 .nil))) (by decide +kernel)
private theorem row20098 : Covered 20098 20099 :=
  one (certified_pair (j:=20098) (d:=195) p6463838207 p6463838597 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p2555131 : Nat.Prime 2555131 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p1607 .nil))))) (by decide +kernel)
private theorem p6464481431 : Nat.Prime 6464481431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (23, 1), (2555131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p2555131 .nil))))) (by decide +kernel)
private theorem p1131737 : Nat.Prime 1131737 :=
  certified_prime (a:=3) (f:=[(2, 3), (241, 1), (587, 1)]) (.cons p2 (.cons p241 (.cons p587 .nil))) (by decide +kernel)
private theorem p230874349 : Nat.Prime 230874349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (1131737, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1131737 .nil)))) (by decide +kernel)
private theorem p6464481773 : Nat.Prime 6464481773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (230874349, 1)]) (.cons p2 (.cons p7 (.cons p230874349 .nil))) (by decide +kernel)
private theorem row20099 : Covered 20099 20100 :=
  one (certified_pair (j:=20099) (d:=171) p6464481431 p6464481773 (by decide +kernel))
private theorem p68501 : Nat.Prime 68501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 3), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p215504147 : Nat.Prime 215504147 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (13, 1), (68501, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p68501 .nil)))) (by decide +kernel)
private theorem p6465124411 : Nat.Prime 6465124411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (215504147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p215504147 .nil)))) (by decide +kernel)
private theorem p21191 : Nat.Prime 21191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p1186697 : Nat.Prime 1186697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (21191, 1)]) (.cons p2 (.cons p7 (.cons p21191 .nil))) (by decide +kernel)
private theorem p6465125257 : Nat.Prime 6465125257 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (227, 1), (1186697, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p1186697 .nil)))) (by decide +kernel)
private theorem row20100 : Covered 20100 20101 :=
  one (certified_pair (j:=20100) (d:=423) p6465124411 p6465125257 (by decide +kernel))
private theorem p1018873 : Nat.Prime 1018873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (53, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p89 .nil)))) (by decide +kernel)
private theorem p6465768059 : Nat.Prime 6465768059 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (19, 1), (167, 1), (1018873, 1)]) (.cons p2 (.cons p19 (.cons p167 (.cons p1018873 .nil)))) (by decide +kernel)
private theorem p20101 : Nat.Prime 20101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p101027627 : Nat.Prime 101027627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (359, 1), (20101, 1)]) (.cons p2 (.cons p7 (.cons p359 (.cons p20101 .nil)))) (by decide +kernel)
private theorem p808221017 : Nat.Prime 808221017 :=
  certified_prime (a:=3) (f:=[(2, 3), (101027627, 1)]) (.cons p2 (.cons p101027627 .nil)) (by decide +kernel)
private theorem p6465768137 : Nat.Prime 6465768137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (808221017, 1)]) (.cons p2 (.cons p808221017 .nil)) (by decide +kernel)
private theorem row20101 : Covered 20101 20102 :=
  one (certified_pair (j:=20101) (d:=39) p6465768059 p6465768137 (by decide +kernel))
private theorem p9413 : Nat.Prime 9413 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p181 .nil))) (by decide +kernel)
private theorem p49069 : Nat.Prime 49069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p6466410959 : Nat.Prime 6466410959 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (9413, 1), (49069, 1)]) (.cons p2 (.cons p7 (.cons p9413 (.cons p49069 .nil)))) (by decide +kernel)
private theorem p25261 : Nat.Prime 25261 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p421 .nil)))) (by decide +kernel)
private theorem p1616602957 : Nat.Prime 1616602957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (5333, 1), (25261, 1)]) (.cons p2 (.cons p3 (.cons p5333 (.cons p25261 .nil)))) (by decide +kernel)
private theorem p6466411829 : Nat.Prime 6466411829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1616602957, 1)]) (.cons p2 (.cons p1616602957 .nil)) (by decide +kernel)
private theorem row20102 : Covered 20102 20103 :=
  one (certified_pair (j:=20102) (d:=435) p6466410959 p6466411829 (by decide +kernel))
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p26711 : Nat.Prime 26711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p2671 .nil))) (by decide +kernel)
private theorem p6467053633 : Nat.Prime 6467053633 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (13, 1), (97, 1), (26711, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 (.cons p26711 .nil))))) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p43717 : Nat.Prime 43717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p3643 .nil))) (by decide +kernel)
private theorem p6467055811 : Nat.Prime 6467055811 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (4931, 1), (43717, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4931 (.cons p43717 .nil))))) (by decide +kernel)
private theorem row20103 : Covered 20103 20104 :=
  one (certified_pair (j:=20103) (d:=1089) p6467053633 p6467055811 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p6467698073 : Nat.Prime 6467698073 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (1009, 1), (3167, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1009 (.cons p3167 .nil))))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p92395687 : Nat.Prime 92395687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (383, 1), (1297, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p383 (.cons p1297 .nil))))) (by decide +kernel)
private theorem p6467698091 : Nat.Prime 6467698091 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (92395687, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p92395687 .nil)))) (by decide +kernel)
private theorem row20104 : Covered 20104 20105 :=
  one (certified_pair (j:=20104) (d:=9) p6467698073 p6467698091 (by decide +kernel))
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p30949 : Nat.Prime 30949 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p2579 .nil))) (by decide +kernel)
private theorem p170219501 : Nat.Prime 170219501 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 3), (11, 1), (30949, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p30949 .nil)))) (by decide +kernel)
private theorem p6468341039 : Nat.Prime 6468341039 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (19, 1), (170219501, 1)]) (.cons p2 (.cons p19 (.cons p170219501 .nil))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p6468341909 : Nat.Prime 6468341909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (43, 2), (103, 1), (1213, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p103 (.cons p1213 .nil))))) (by decide +kernel)
private theorem row20105 : Covered 20105 20106 :=
  one (certified_pair (j:=20105) (d:=435) p6468341039 p6468341909 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p4130897 : Nat.Prime 4130897 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (11, 1), (479, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p479 .nil)))) (by decide +kernel)
private theorem p6468984703 : Nat.Prime 6468984703 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (3, 3), (29, 1), (4130897, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p4130897 .nil)))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1722307 : Nat.Prime 1722307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p1901 .nil)))) (by decide +kernel)
private theorem p6468985093 : Nat.Prime 6468985093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (313, 1), (1722307, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p1722307 .nil)))) (by decide +kernel)
private theorem row20106 : Covered 20106 20107 :=
  one (certified_pair (j:=20106) (d:=195) p6468984703 p6468985093 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p59651 : Nat.Prime 59651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1193, 1)]) (.cons p2 (.cons p5 (.cons p1193 .nil))) (by decide +kernel)
private theorem p6469628159 : Nat.Prime 6469628159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (61, 1), (127, 1), (59651, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p127 (.cons p59651 .nil))))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p18379 : Nat.Prime 18379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p88003 : Nat.Prime 88003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (4889, 1)]) (.cons p2 (.cons p3 (.cons p4889 .nil))) (by decide +kernel)
private theorem p6469628549 : Nat.Prime 6469628549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (18379, 1), (88003, 1)]) (.cons p2 (.cons p18379 (.cons p88003 .nil))) (by decide +kernel)
private theorem row20107 : Covered 20107 20108 :=
  one (certified_pair (j:=20107) (d:=195) p6469628159 p6469628549 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p12821 : Nat.Prime 12821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p641 .nil))) (by decide +kernel)
private theorem p14843 : Nat.Prime 14843 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (181, 1)]) (.cons p2 (.cons p41 (.cons p181 .nil))) (by decide +kernel)
private theorem p6470271503 : Nat.Prime 6470271503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (12821, 1), (14843, 1)]) (.cons p2 (.cons p17 (.cons p12821 (.cons p14843 .nil)))) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p105071 : Nat.Prime 105071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p79 .nil))))) (by decide +kernel)
private theorem p6470272181 : Nat.Prime 6470272181 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (3079, 1), (105071, 1)]) (.cons p2 (.cons p5 (.cons p3079 (.cons p105071 .nil)))) (by decide +kernel)
private theorem row20108 : Covered 20108 20109 :=
  one (certified_pair (j:=20108) (d:=339) p6470271503 p6470272181 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p11069 : Nat.Prime 11069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2767, 1)]) (.cons p2 (.cons p2767 .nil)) (by decide +kernel)
private theorem p6470915263 : Nat.Prime 6470915263 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (449, 1), (11069, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p449 (.cons p11069 .nil)))))) (by decide +kernel)
private theorem p3594953 : Nat.Prime 3594953 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (67, 1), (353, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p353 .nil)))) (by decide +kernel)
private theorem p107848591 : Nat.Prime 107848591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (3594953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3594953 .nil)))) (by decide +kernel)
private theorem p6470915461 : Nat.Prime 6470915461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (107848591, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107848591 .nil)))) (by decide +kernel)
private theorem row20109 : Covered 20109 20110 :=
  one (certified_pair (j:=20109) (d:=99) p6470915263 p6470915461 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p6471558689 : Nat.Prime 6471558689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (19, 1), (571, 1), (2663, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p571 (.cons p2663 .nil))))) (by decide +kernel)
private theorem p1493207 : Nat.Prime 1493207 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (23, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p227 .nil))))) (by decide +kernel)
private theorem p6471559139 : Nat.Prime 6471559139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (197, 1), (1493207, 1)]) (.cons p2 (.cons p11 (.cons p197 (.cons p1493207 .nil)))) (by decide +kernel)
private theorem row20110 : Covered 20110 20111 :=
  one (certified_pair (j:=20110) (d:=225) p6471558689 p6471559139 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p5521 : Nat.Prime 5521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p62232713 : Nat.Prime 62232713 :=
  certified_prime (a:=3) (f:=[(2, 3), (1409, 1), (5521, 1)]) (.cons p2 (.cons p1409 (.cons p5521 .nil))) (by decide +kernel)
private theorem p6472202153 : Nat.Prime 6472202153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (62232713, 1)]) (.cons p2 (.cons p13 (.cons p62232713 .nil))) (by decide +kernel)
private theorem p12959 : Nat.Prime 12959 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p25919 : Nat.Prime 25919 :=
  certified_prime (a:=11) (f:=[(2, 1), (12959, 1)]) (.cons p2 (.cons p12959 .nil)) (by decide +kernel)
private theorem p51839 : Nat.Prime 51839 :=
  certified_prime (a:=7) (f:=[(2, 1), (25919, 1)]) (.cons p2 (.cons p25919 .nil)) (by decide +kernel)
private theorem p462300203 : Nat.Prime 462300203 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 3), (13, 1), (51839, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p51839 .nil)))) (by decide +kernel)
private theorem p6472202843 : Nat.Prime 6472202843 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (462300203, 1)]) (.cons p2 (.cons p7 (.cons p462300203 .nil))) (by decide +kernel)
private theorem row20111 : Covered 20111 20112 :=
  one (certified_pair (j:=20111) (d:=345) p6472202153 p6472202843 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p22859 : Nat.Prime 22859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1039, 1)]) (.cons p2 (.cons p11 (.cons p1039 .nil))) (by decide +kernel)
private theorem p6472845877 : Nat.Prime 6472845877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (3371, 1), (22859, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3371 (.cons p22859 .nil))))) (by decide +kernel)
private theorem p67531 : Nat.Prime 67531 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p6472846351 : Nat.Prime 6472846351 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (71, 1), (67531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p67531 .nil))))) (by decide +kernel)
private theorem row20112 : Covered 20112 20113 :=
  one (certified_pair (j:=20112) (d:=237) p6472845877 p6472846351 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p6473488823 : Nat.Prime 6473488823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 2), (1873, 1), (4787, 1)]) (.cons p2 (.cons p19 (.cons p1873 (.cons p4787 .nil)))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p37549 : Nat.Prime 37549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p150197 : Nat.Prime 150197 :=
  certified_prime (a:=2) (f:=[(2, 2), (37549, 1)]) (.cons p2 (.cons p37549 .nil)) (by decide +kernel)
private theorem p6473490701 : Nat.Prime 6473490701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (431, 1), (150197, 1)]) (.cons p2 (.cons p5 (.cons p431 (.cons p150197 .nil)))) (by decide +kernel)
private theorem row20113 : Covered 20113 20114 :=
  one (certified_pair (j:=20113) (d:=939) p6473488823 p6473490701 (by decide +kernel))
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p294278773 : Nat.Prime 294278773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (409, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p409 (.cons p3527 .nil))))) (by decide +kernel)
private theorem p6474133007 : Nat.Prime 6474133007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (294278773, 1)]) (.cons p2 (.cons p11 (.cons p294278773 .nil))) (by decide +kernel)
private theorem p19249 : Nat.Prime 19249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p2964347 : Nat.Prime 2964347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (19249, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19249 .nil)))) (by decide +kernel)
private theorem p231219067 : Nat.Prime 231219067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (2964347, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2964347 .nil)))) (by decide +kernel)
private theorem p6474133877 : Nat.Prime 6474133877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (231219067, 1)]) (.cons p2 (.cons p7 (.cons p231219067 .nil))) (by decide +kernel)
private theorem row20114 : Covered 20114 20115 :=
  one (certified_pair (j:=20114) (d:=435) p6474133007 p6474133877 (by decide +kernel))
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p6474776881 : Nat.Prime 6474776881 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (13, 1), (83, 1), (2273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p83 (.cons p2273 .nil))))))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p6474777427 : Nat.Prime 6474777427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (23, 1), (251, 1), (4793, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p251 (.cons p4793 .nil)))))) (by decide +kernel)
private theorem row20115 : Covered 20115 20116 :=
  one (certified_pair (j:=20115) (d:=273) p6474776881 p6474777427 (by decide +kernel))
private theorem p747049 : Nat.Prime 747049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1831 .nil)))) (by decide +kernel)
private theorem p6475420733 : Nat.Prime 6475420733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (197, 1), (747049, 1)]) (.cons p2 (.cons p11 (.cons p197 (.cons p747049 .nil)))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p294337321 : Nat.Prime 294337321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (157, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p157 (.cons p919 .nil)))))) (by decide +kernel)
private theorem p6475421063 : Nat.Prime 6475421063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (294337321, 1)]) (.cons p2 (.cons p11 (.cons p294337321 .nil))) (by decide +kernel)
private theorem row20116 : Covered 20116 20117 :=
  one (certified_pair (j:=20116) (d:=165) p6475420733 p6475421063 (by decide +kernel))
private theorem p78976393 : Nat.Prime 78976393 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (293, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p293 (.cons p1021 .nil))))) (by decide +kernel)
private theorem p6476064227 : Nat.Prime 6476064227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (78976393, 1)]) (.cons p2 (.cons p41 (.cons p78976393 .nil))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p5782201 : Nat.Prime 5782201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (23, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p419 .nil))))) (by decide +kernel)
private theorem p6476065121 : Nat.Prime 6476065121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (5782201, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5782201 .nil)))) (by decide +kernel)
private theorem row20117 : Covered 20117 20118 :=
  one (certified_pair (j:=20117) (d:=447) p6476064227 p6476065121 (by decide +kernel))
private theorem p41517361 : Nat.Prime 41517361 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 4), (5, 1), (43, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p149 .nil))))) (by decide +kernel)
private theorem p6476708317 : Nat.Prime 6476708317 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (13, 1), (41517361, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41517361 .nil)))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6476708647 : Nat.Prime 6476708647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 7), (547, 1), (2707, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p2707 .nil)))) (by decide +kernel)
private theorem row20118 : Covered 20118 20119 :=
  one (certified_pair (j:=20118) (d:=165) p6476708317 p6476708647 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p861121 : Nat.Prime 861121 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p6477352163 : Nat.Prime 6477352163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3761, 1), (861121, 1)]) (.cons p2 (.cons p3761 (.cons p861121 .nil))) (by decide +kernel)
private theorem p40483453 : Nat.Prime 40483453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (353, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p353 (.cons p503 .nil))))) (by decide +kernel)
private theorem p6477352481 : Nat.Prime 6477352481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (40483453, 1)]) (.cons p2 (.cons p5 (.cons p40483453 .nil))) (by decide +kernel)
private theorem row20119 : Covered 20119 20120 :=
  one (certified_pair (j:=20119) (d:=159) p6477352163 p6477352481 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p6477996131 : Nat.Prime 6477996131 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (223, 1), (269, 1), (10799, 1)]) (.cons p2 (.cons p5 (.cons p223 (.cons p269 (.cons p10799 .nil))))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p202437383 : Nat.Prime 202437383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2381, 1), (6073, 1)]) (.cons p2 (.cons p7 (.cons p2381 (.cons p6073 .nil)))) (by decide +kernel)
private theorem p6477996257 : Nat.Prime 6477996257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (202437383, 1)]) (.cons p2 (.cons p202437383 .nil)) (by decide +kernel)
private theorem row20120 : Covered 20120 20121 :=
  one (certified_pair (j:=20120) (d:=63) p6477996131 p6477996257 (by decide +kernel))
private theorem p829319 : Nat.Prime 829319 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (1601, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p6478640029 : Nat.Prime 6478640029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (31, 1), (829319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p829319 .nil))))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p46703 : Nat.Prime 46703 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1229, 1)]) (.cons p2 (.cons p19 (.cons p1229 .nil))) (by decide +kernel)
private theorem p1079773361 : Nat.Prime 1079773361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 2), (46703, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p46703 .nil)))) (by decide +kernel)
private theorem p6478640167 : Nat.Prime 6478640167 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1079773361, 1)]) (.cons p2 (.cons p3 (.cons p1079773361 .nil))) (by decide +kernel)
private theorem row20121 : Covered 20121 20122 :=
  one (certified_pair (j:=20121) (d:=69) p6478640029 p6478640167 (by decide +kernel))
private theorem p305281 : Nat.Prime 305281 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p462805997 : Nat.Prime 462805997 :=
  certified_prime (a:=2) (f:=[(2, 2), (379, 1), (305281, 1)]) (.cons p2 (.cons p379 (.cons p305281 .nil))) (by decide +kernel)
private theorem p6479283959 : Nat.Prime 6479283959 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (462805997, 1)]) (.cons p2 (.cons p7 (.cons p462805997 .nil))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p147256457 : Nat.Prime 147256457 :=
  certified_prime (a:=3) (f:=[(2, 3), (2797, 1), (6581, 1)]) (.cons p2 (.cons p2797 (.cons p6581 .nil))) (by decide +kernel)
private theorem p6479284109 : Nat.Prime 6479284109 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (147256457, 1)]) (.cons p2 (.cons p11 (.cons p147256457 .nil))) (by decide +kernel)
private theorem row20122 : Covered 20122 20123 :=
  one (certified_pair (j:=20122) (d:=75) p6479283959 p6479284109 (by decide +kernel))
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p6479927033 : Nat.Prime 6479927033 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (61, 1), (3109, 1), (4271, 1)]) (.cons p2 (.cons p61 (.cons p3109 (.cons p4271 .nil)))) (by decide +kernel)
private theorem p22963 : Nat.Prime 22963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p89 .nil)))) (by decide +kernel)
private theorem p28219 : Nat.Prime 28219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4703, 1)]) (.cons p2 (.cons p3 (.cons p4703 .nil))) (by decide +kernel)
private theorem p6479928971 : Nat.Prime 6479928971 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (22963, 1), (28219, 1)]) (.cons p2 (.cons p5 (.cons p22963 (.cons p28219 .nil)))) (by decide +kernel)
private theorem row20123 : Covered 20123 20124 :=
  one (certified_pair (j:=20123) (d:=969) p6479927033 p6479928971 (by decide +kernel))
private theorem p92119 : Nat.Prime 92119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p6480571651 : Nat.Prime 6480571651 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (67, 1), (92119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 (.cons p92119 .nil)))))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p26959 : Nat.Prime 26959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p4493 .nil))) (by decide +kernel)
private theorem p107837 : Nat.Prime 107837 :=
  certified_prime (a:=2) (f:=[(2, 2), (26959, 1)]) (.cons p2 (.cons p26959 .nil)) (by decide +kernel)
private theorem p6480572353 : Nat.Prime 6480572353 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 6), (3, 1), (313, 1), (107837, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p107837 .nil)))) (by decide +kernel)
private theorem row20124 : Covered 20124 20125 :=
  one (certified_pair (j:=20124) (d:=351) p6480571651 p6480572353 (by decide +kernel))
private theorem p19471 : Nat.Prime 19471 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p311537 : Nat.Prime 311537 :=
  certified_prime (a:=3) (f:=[(2, 4), (19471, 1)]) (.cons p2 (.cons p19471 .nil)) (by decide +kernel)
private theorem p6481215749 : Nat.Prime 6481215749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (743, 1), (311537, 1)]) (.cons p2 (.cons p7 (.cons p743 (.cons p311537 .nil)))) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p9539 : Nat.Prime 9539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p3240608159 : Nat.Prime 3240608159 :=
  certified_prime (a:=17) (f:=[(2, 1), (59, 1), (2879, 1), (9539, 1)]) (.cons p2 (.cons p59 (.cons p2879 (.cons p9539 .nil)))) (by decide +kernel)
private theorem p6481216319 : Nat.Prime 6481216319 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3240608159, 1)]) (.cons p2 (.cons p3240608159 .nil)) (by decide +kernel)
private theorem row20125 : Covered 20125 20126 :=
  one (certified_pair (j:=20125) (d:=285) p6481215749 p6481216319 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p170809 : Nat.Prime 170809 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p647 .nil)))) (by decide +kernel)
private theorem p6481859933 : Nat.Prime 6481859933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (53, 1), (179, 1), (170809, 1)]) (.cons p2 (.cons p53 (.cons p179 (.cons p170809 .nil)))) (by decide +kernel)
private theorem p21577 : Nat.Prime 21577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p150203 : Nat.Prime 150203 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (53, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p109 .nil)))) (by decide +kernel)
private theorem p6481860263 : Nat.Prime 6481860263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (21577, 1), (150203, 1)]) (.cons p2 (.cons p21577 (.cons p150203 .nil))) (by decide +kernel)
private theorem row20126 : Covered 20126 20127 :=
  one (certified_pair (j:=20126) (d:=165) p6481859933 p6481860263 (by decide +kernel))
private theorem p15434533 : Nat.Prime 15434533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (10457, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p10457 .nil)))) (by decide +kernel)
private theorem p6482503861 : Nat.Prime 6482503861 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (15434533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p15434533 .nil))))) (by decide +kernel)
private theorem p56951 : Nat.Prime 56951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (17, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6482504527 : Nat.Prime 6482504527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (61, 1), (311, 1), (56951, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p311 (.cons p56951 .nil))))) (by decide +kernel)
private theorem row20127 : Covered 20127 20128 :=
  one (certified_pair (j:=20127) (d:=333) p6482503861 p6482504527 (by decide +kernel))
private theorem p30113 : Nat.Prime 30113 :=
  certified_prime (a:=3) (f:=[(2, 5), (941, 1)]) (.cons p2 (.cons p941 .nil)) (by decide +kernel)
private theorem p107647 : Nat.Prime 107647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p233 .nil))))) (by decide +kernel)
private theorem p6483148223 : Nat.Prime 6483148223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (30113, 1), (107647, 1)]) (.cons p2 (.cons p30113 (.cons p107647 .nil))) (by decide +kernel)
private theorem p31121 : Nat.Prime 31121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p389 .nil))) (by decide +kernel)
private theorem p373453 : Nat.Prime 373453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31121, 1)]) (.cons p2 (.cons p3 (.cons p31121 .nil))) (by decide +kernel)
private theorem p1493813 : Nat.Prime 1493813 :=
  certified_prime (a:=2) (f:=[(2, 2), (373453, 1)]) (.cons p2 (.cons p373453 .nil)) (by decide +kernel)
private theorem p6483148421 : Nat.Prime 6483148421 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (31, 1), (1493813, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p1493813 .nil))))) (by decide +kernel)
private theorem row20128 : Covered 20128 20129 :=
  one (certified_pair (j:=20128) (d:=99) p6483148223 p6483148421 (by decide +kernel))
private theorem p8053 : Nat.Prime 8053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p648379243 : Nat.Prime 648379243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (71, 1), (8053, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p8053 .nil))))) (by decide +kernel)
private theorem p6483792431 : Nat.Prime 6483792431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (648379243, 1)]) (.cons p2 (.cons p5 (.cons p648379243 .nil))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7717 : Nat.Prime 7717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p643 .nil))) (by decide +kernel)
private theorem p6483792533 : Nat.Prime 6483792533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (811, 1), (7717, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p811 (.cons p7717 .nil))))) (by decide +kernel)
private theorem row20129 : Covered 20129 20130 :=
  one (certified_pair (j:=20129) (d:=51) p6483792431 p6483792533 (by decide +kernel))
private theorem p294319 : Nat.Prime 294319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (83, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p197 .nil)))) (by decide +kernel)
private theorem p60041077 : Nat.Prime 60041077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (294319, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p294319 .nil)))) (by decide +kernel)
private theorem p6484436317 : Nat.Prime 6484436317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (60041077, 1)]) (.cons p2 (.cons p3 (.cons p60041077 .nil))) (by decide +kernel)
private theorem p612317 : Nat.Prime 612317 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (3257, 1)]) (.cons p2 (.cons p47 (.cons p3257 .nil))) (by decide +kernel)
private theorem p6484437031 : Nat.Prime 6484437031 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (353, 1), (612317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 (.cons p612317 .nil))))) (by decide +kernel)
private theorem row20130 : Covered 20130 20131 :=
  one (certified_pair (j:=20130) (d:=357) p6484436317 p6484437031 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p28099 : Nat.Prime 28099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 .nil)))) (by decide +kernel)
private theorem p6485080607 : Nat.Prime 6485080607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (167, 1), (691, 1), (28099, 1)]) (.cons p2 (.cons p167 (.cons p691 (.cons p28099 .nil)))) (by decide +kernel)
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p36979 : Nat.Prime 36979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6163, 1)]) (.cons p2 (.cons p3 (.cons p6163 .nil))) (by decide +kernel)
private theorem p6485081189 : Nat.Prime 6485081189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (2579, 1), (36979, 1)]) (.cons p2 (.cons p17 (.cons p2579 (.cons p36979 .nil)))) (by decide +kernel)
private theorem row20131 : Covered 20131 20132 :=
  one (certified_pair (j:=20131) (d:=291) p6485080607 p6485081189 (by decide +kernel))
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p6485725121 : Nat.Prime 6485725121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (719, 1), (4027, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p719 (.cons p4027 .nil))))) (by decide +kernel)
private theorem p54601 : Nat.Prime 54601 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p3242862593 : Nat.Prime 3242862593 :=
  certified_prime (a:=3) (f:=[(2, 11), (29, 1), (54601, 1)]) (.cons p2 (.cons p29 (.cons p54601 .nil))) (by decide +kernel)
private theorem p6485725187 : Nat.Prime 6485725187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3242862593, 1)]) (.cons p2 (.cons p3242862593 .nil)) (by decide +kernel)
private theorem row20132 : Covered 20132 20133 :=
  one (certified_pair (j:=20132) (d:=33) p6485725121 p6485725187 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p270265393 : Nat.Prime 270265393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (839, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p839 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p6486369433 : Nat.Prime 6486369433 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (270265393, 1)]) (.cons p2 (.cons p3 (.cons p270265393 .nil))) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6486369451 : Nat.Prime 6486369451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (1949, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1949 (.cons p2017 .nil)))))) (by decide +kernel)
private theorem row20133 : Covered 20133 20134 :=
  one (certified_pair (j:=20133) (d:=9) p6486369433 p6486369451 (by decide +kernel))
private theorem p1024481 : Nat.Prime 1024481 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (19, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p337 .nil)))) (by decide +kernel)
private theorem p6487013693 : Nat.Prime 6487013693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1583, 1), (1024481, 1)]) (.cons p2 (.cons p1583 (.cons p1024481 .nil))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p9067 : Nat.Prime 9067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p54403 : Nat.Prime 54403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9067, 1)]) (.cons p2 (.cons p3 (.cons p9067 .nil))) (by decide +kernel)
private theorem p58972853 : Nat.Prime 58972853 :=
  certified_prime (a:=2) (f:=[(2, 2), (271, 1), (54403, 1)]) (.cons p2 (.cons p271 (.cons p54403 .nil))) (by decide +kernel)
private theorem p6487013831 : Nat.Prime 6487013831 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (58972853, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p58972853 .nil)))) (by decide +kernel)
private theorem row20134 : Covered 20134 20135 :=
  one (certified_pair (j:=20134) (d:=69) p6487013693 p6487013831 (by decide +kernel))
private theorem p10091 : Nat.Prime 10091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p20183 : Nat.Prime 20183 :=
  certified_prime (a:=5) (f:=[(2, 1), (10091, 1)]) (.cons p2 (.cons p10091 .nil)) (by decide +kernel)
private theorem p282563 : Nat.Prime 282563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (20183, 1)]) (.cons p2 (.cons p7 (.cons p20183 .nil))) (by decide +kernel)
private theorem p565127 : Nat.Prime 565127 :=
  certified_prime (a:=5) (f:=[(2, 1), (282563, 1)]) (.cons p2 (.cons p282563 .nil)) (by decide +kernel)
private theorem p6487657961 : Nat.Prime 6487657961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (41, 1), (565127, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p565127 .nil))))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p96179 : Nat.Prime 96179 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2531, 1)]) (.cons p2 (.cons p19 (.cons p2531 .nil))) (by decide +kernel)
private theorem p6487658267 : Nat.Prime 6487658267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (1163, 1), (96179, 1)]) (.cons p2 (.cons p29 (.cons p1163 (.cons p96179 .nil)))) (by decide +kernel)
private theorem row20135 : Covered 20135 20136 :=
  one (certified_pair (j:=20135) (d:=153) p6487657961 p6487658267 (by decide +kernel))
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p24239 : Nat.Prime 24239 :=
  certified_prime (a:=13) (f:=[(2, 1), (12119, 1)]) (.cons p2 (.cons p12119 .nil)) (by decide +kernel)
private theorem p48479 : Nat.Prime 48479 :=
  certified_prime (a:=7) (f:=[(2, 1), (24239, 1)]) (.cons p2 (.cons p24239 .nil)) (by decide +kernel)
private theorem p96959 : Nat.Prime 96959 :=
  certified_prime (a:=7) (f:=[(2, 1), (48479, 1)]) (.cons p2 (.cons p48479 .nil)) (by decide +kernel)
private theorem p6488302363 : Nat.Prime 6488302363 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (587, 1), (96959, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p587 (.cons p96959 .nil))))) (by decide +kernel)
private theorem p38620849 : Nat.Prime 38620849 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (137, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 (.cons p839 .nil))))) (by decide +kernel)
private theorem p6488302633 : Nat.Prime 6488302633 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (38620849, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p38620849 .nil)))) (by decide +kernel)
private theorem row20136 : Covered 20136 20137 :=
  one (certified_pair (j:=20136) (d:=135) p6488302363 p6488302633 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p39157 : Nat.Prime 39157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p251 .nil)))) (by decide +kernel)
private theorem p1331339 : Nat.Prime 1331339 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (39157, 1)]) (.cons p2 (.cons p17 (.cons p39157 .nil))) (by decide +kernel)
private theorem p6488946287 : Nat.Prime 6488946287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2437, 1), (1331339, 1)]) (.cons p2 (.cons p2437 (.cons p1331339 .nil))) (by decide +kernel)
private theorem p5861 : Nat.Prime 5861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p6488947541 : Nat.Prime 6488947541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (197, 1), (281, 1), (5861, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p281 (.cons p5861 .nil))))) (by decide +kernel)
private theorem row20137 : Covered 20137 20138 :=
  one (certified_pair (j:=20137) (d:=627) p6488946287 p6488947541 (by decide +kernel))
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p61211 : Nat.Prime 61211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6121, 1)]) (.cons p2 (.cons p5 (.cons p6121 .nil))) (by decide +kernel)
private theorem p34155739 : Nat.Prime 34155739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (61211, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p61211 .nil)))) (by decide +kernel)
private theorem p6489590411 : Nat.Prime 6489590411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (34155739, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p34155739 .nil)))) (by decide +kernel)
private theorem p127207 : Nat.Prime 127207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p191 .nil)))) (by decide +kernel)
private theorem p6489592313 : Nat.Prime 6489592313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (911, 1), (127207, 1)]) (.cons p2 (.cons p7 (.cons p911 (.cons p127207 .nil)))) (by decide +kernel)
private theorem row20138 : Covered 20138 20139 :=
  one (certified_pair (j:=20138) (d:=951) p6489590411 p6489592313 (by decide +kernel))
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6490235221 : Nat.Prime 6490235221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (23, 1), (41, 1), (2341, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p41 (.cons p2341 .nil))))))) (by decide +kernel)
private theorem p6490236463 : Nat.Prime 6490236463 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (23, 2), (739, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p739 (.cons p2767 .nil))))) (by decide +kernel)
private theorem row20139 : Covered 20139 20140 :=
  one (certified_pair (j:=20139) (d:=621) p6490235221 p6490236463 (by decide +kernel))
private theorem p1010411 : Nat.Prime 1010411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p1279 .nil)))) (by decide +kernel)
private theorem p147520007 : Nat.Prime 147520007 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (1010411, 1)]) (.cons p2 (.cons p73 (.cons p1010411 .nil))) (by decide +kernel)
private theorem p6490880309 : Nat.Prime 6490880309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (147520007, 1)]) (.cons p2 (.cons p11 (.cons p147520007 .nil))) (by decide +kernel)
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p111577 : Nat.Prime 111577 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (4649, 1)]) (.cons p2 (.cons p3 (.cons p4649 .nil))) (by decide +kernel)
private theorem p6490880399 : Nat.Prime 6490880399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (17, 1), (29, 1), (59, 1), (111577, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p59 (.cons p111577 .nil))))) (by decide +kernel)
private theorem row20140 : Covered 20140 20141 :=
  one (certified_pair (j:=20140) (d:=45) p6490880309 p6490880399 (by decide +kernel))
private theorem p20161 : Nat.Prime 20161 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1572559 : Nat.Prime 1572559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (20161, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p20161 .nil)))) (by decide +kernel)
private theorem p405720223 : Nat.Prime 405720223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (1572559, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1572559 .nil)))) (by decide +kernel)
private theorem p6491523569 : Nat.Prime 6491523569 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (405720223, 1)]) (.cons p2 (.cons p405720223 .nil)) (by decide +kernel)
private theorem p5063593 : Nat.Prime 5063593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (67, 2)]) (.cons p2 (.cons p3 (.cons p47 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6491526227 : Nat.Prime 6491526227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (641, 1), (5063593, 1)]) (.cons p2 (.cons p641 (.cons p5063593 .nil))) (by decide +kernel)
private theorem row20141 : Covered 20141 20142 :=
  one (certified_pair (j:=20141) (d:=1329) p6491523569 p6491526227 (by decide +kernel))
private theorem p1256711 : Nat.Prime 1256711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (1381, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p1381 .nil))))) (by decide +kernel)
private theorem p6492169027 : Nat.Prime 6492169027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (1256711, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p1256711 .nil))))) (by decide +kernel)
private theorem p6709 : Nat.Prime 6709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1690669 : Nat.Prime 1690669 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (7, 1), (6709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6709 .nil)))) (by decide +kernel)
private theorem p6762677 : Nat.Prime 6762677 :=
  certified_prime (a:=2) (f:=[(2, 2), (1690669, 1)]) (.cons p2 (.cons p1690669 .nil)) (by decide +kernel)
private theorem p6492169921 : Nat.Prime 6492169921 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 6), (3, 1), (5, 1), (6762677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6762677 .nil)))) (by decide +kernel)
private theorem row20142 : Covered 20142 20143 :=
  one (certified_pair (j:=20142) (d:=447) p6492169027 p6492169921 (by decide +kernel))
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1178369 : Nat.Prime 1178369 :=
  certified_prime (a:=3) (f:=[(2, 8), (4603, 1)]) (.cons p2 (.cons p4603 .nil)) (by decide +kernel)
private theorem p6492813191 : Nat.Prime 6492813191 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (29, 1), (1178369, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p1178369 .nil))))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p46723 : Nat.Prime 46723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p599 .nil)))) (by decide +kernel)
private theorem p6492814973 : Nat.Prime 6492814973 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 2), (709, 1), (46723, 1)]) (.cons p2 (.cons p7 (.cons p709 (.cons p46723 .nil)))) (by decide +kernel)
private theorem row20143 : Covered 20143 20144 :=
  one (certified_pair (j:=20143) (d:=891) p6492813191 p6492814973 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p6493458581 : Nat.Prime 6493458581 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (59, 1), (683, 1), (1151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p683 (.cons p1151 .nil)))))) (by decide +kernel)
private theorem p24971 : Nat.Prime 24971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p295157221 : Nat.Prime 295157221 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (197, 1), (24971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p24971 .nil))))) (by decide +kernel)
private theorem p6493458863 : Nat.Prime 6493458863 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (295157221, 1)]) (.cons p2 (.cons p11 (.cons p295157221 .nil))) (by decide +kernel)
private theorem row20144 : Covered 20144 20145 :=
  one (certified_pair (j:=20144) (d:=141) p6493458581 p6493458863 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p6494102971 : Nat.Prime 6494102971 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1), (883, 1), (3659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p883 (.cons p3659 .nil)))))) (by decide +kernel)
private theorem p18131 : Nat.Prime 18131 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p471407 : Nat.Prime 471407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (18131, 1)]) (.cons p2 (.cons p13 (.cons p18131 .nil))) (by decide +kernel)
private theorem p6599699 : Nat.Prime 6599699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (471407, 1)]) (.cons p2 (.cons p7 (.cons p471407 .nil))) (by decide +kernel)
private theorem p6494103817 : Nat.Prime 6494103817 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (41, 1), (6599699, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p6599699 .nil)))) (by decide +kernel)
private theorem row20145 : Covered 20145 20146 :=
  one (certified_pair (j:=20145) (d:=423) p6494102971 p6494103817 (by decide +kernel))
private theorem p6661 : Nat.Prime 6661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1465421 : Nat.Prime 1465421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (6661, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6661 .nil)))) (by decide +kernel)
private theorem p2930843 : Nat.Prime 2930843 :=
  certified_prime (a:=2) (f:=[(2, 1), (1465421, 1)]) (.cons p2 (.cons p1465421 .nil)) (by decide +kernel)
private theorem p6494748089 : Nat.Prime 6494748089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (277, 1), (2930843, 1)]) (.cons p2 (.cons p277 (.cons p2930843 .nil))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p39749 : Nat.Prime 39749 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (523, 1)]) (.cons p2 (.cons p19 (.cons p523 .nil))) (by decide +kernel)
private theorem p6494748107 : Nat.Prime 6494748107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (1061, 1), (39749, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1061 (.cons p39749 .nil))))) (by decide +kernel)
private theorem row20146 : Covered 20146 20147 :=
  one (certified_pair (j:=20146) (d:=9) p6494748089 p6494748107 (by decide +kernel))
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p848849 : Nat.Prime 848849 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (11, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p6495392549 : Nat.Prime 6495392549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1913, 1), (848849, 1)]) (.cons p2 (.cons p1913 (.cons p848849 .nil))) (by decide +kernel)
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p6495393119 : Nat.Prime 6495393119 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (281, 1), (1511, 1), (7649, 1)]) (.cons p2 (.cons p281 (.cons p1511 (.cons p7649 .nil)))) (by decide +kernel)
private theorem row20147 : Covered 20147 20148 :=
  one (certified_pair (j:=20147) (d:=285) p6495392549 p6495393119 (by decide +kernel))
private theorem p937379 : Nat.Prime 937379 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (31, 1), (1163, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p6496036471 : Nat.Prime 6496036471 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (937379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p937379 .nil)))))) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p891823 : Nat.Prime 891823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (7823, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p7823 .nil)))) (by decide +kernel)
private theorem p6496038733 : Nat.Prime 6496038733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (607, 1), (891823, 1)]) (.cons p2 (.cons p3 (.cons p607 (.cons p891823 .nil)))) (by decide +kernel)
private theorem row20148 : Covered 20148 20149 :=
  one (certified_pair (j:=20148) (d:=1131) p6496036471 p6496038733 (by decide +kernel))
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p24919 : Nat.Prime 24919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4153, 1)]) (.cons p2 (.cons p3 (.cons p4153 .nil))) (by decide +kernel)
private theorem p191078893 : Nat.Prime 191078893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1), (24919, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p24919 .nil)))) (by decide +kernel)
private theorem p6496682363 : Nat.Prime 6496682363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (191078893, 1)]) (.cons p2 (.cons p17 (.cons p191078893 .nil))) (by decide +kernel)
private theorem p6496682441 : Nat.Prime 6496682441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (257, 1), (521, 1), (1213, 1)]) (.cons p2 (.cons p5 (.cons p257 (.cons p521 (.cons p1213 .nil))))) (by decide +kernel)
private theorem row20149 : Covered 20149 20150 :=
  one (certified_pair (j:=20149) (d:=39) p6496682363 p6496682441 (by decide +kernel))
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p18148957 : Nat.Prime 18148957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (47, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p4597 .nil))))) (by decide +kernel)
private theorem p6497326607 : Nat.Prime 6497326607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (179, 1), (18148957, 1)]) (.cons p2 (.cons p179 (.cons p18148957 .nil))) (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p4575583 : Nat.Prime 4575583 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (11, 1), (7703, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7703 .nil)))) (by decide +kernel)
private theorem p6497327861 : Nat.Prime 6497327861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (71, 1), (4575583, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p4575583 .nil)))) (by decide +kernel)
private theorem row20150 : Covered 20150 20151 :=
  one (certified_pair (j:=20150) (d:=627) p6497326607 p6497327861 (by decide +kernel))
private theorem p209801 : Nat.Prime 209801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (1049, 1)]) (.cons p2 (.cons p5 (.cons p1049 .nil))) (by decide +kernel)
private theorem p419603 : Nat.Prime 419603 :=
  certified_prime (a:=2) (f:=[(2, 1), (209801, 1)]) (.cons p2 (.cons p209801 .nil)) (by decide +kernel)
private theorem p6497972059 : Nat.Prime 6497972059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (89, 1), (419603, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p89 (.cons p419603 .nil))))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6497972137 : Nat.Prime 6497972137 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (281, 1), (397, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p397 (.cons p809 .nil))))) (by decide +kernel)
private theorem row20151 : Covered 20151 20152 :=
  one (certified_pair (j:=20151) (d:=39) p6497972059 p6497972137 (by decide +kernel))
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p131519 : Nat.Prime 131519 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (3461, 1)]) (.cons p2 (.cons p19 (.cons p3461 .nil))) (by decide +kernel)
private theorem p6498616829 : Nat.Prime 6498616829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (1123, 1), (131519, 1)]) (.cons p2 (.cons p11 (.cons p1123 (.cons p131519 .nil)))) (by decide +kernel)
private theorem p15546931 : Nat.Prime 15546931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (101, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 (.cons p733 .nil)))))) (by decide +kernel)
private theorem p6498617159 : Nat.Prime 6498617159 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (19, 1), (15546931, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p15546931 .nil)))) (by decide +kernel)
private theorem row20152 : Covered 20152 20153 :=
  one (certified_pair (j:=20152) (d:=165) p6498616829 p6498617159 (by decide +kernel))
private theorem p467371 : Nat.Prime 467371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p577 .nil)))) (by decide +kernel)
private theorem p6499261127 : Nat.Prime 6499261127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (409, 1), (467371, 1)]) (.cons p2 (.cons p17 (.cons p409 (.cons p467371 .nil)))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p52413409 : Nat.Prime 52413409 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (127, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p6499262717 : Nat.Prime 6499262717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (52413409, 1)]) (.cons p2 (.cons p31 (.cons p52413409 .nil))) (by decide +kernel)
private theorem row20153 : Covered 20153 20154 :=
  one (certified_pair (j:=20153) (d:=795) p6499261127 p6499262717 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2091347 : Nat.Prime 2091347 :=
  certified_prime (a:=2) (f:=[(2, 1), (683, 1), (1531, 1)]) (.cons p2 (.cons p683 (.cons p1531 .nil))) (by decide +kernel)
private theorem p6499906477 : Nat.Prime 6499906477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (2091347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p2091347 .nil))))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p29671 : Nat.Prime 29671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p6499907287 : Nat.Prime 6499907287 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (1259, 1), (29671, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1259 (.cons p29671 .nil))))) (by decide +kernel)
private theorem row20154 : Covered 20154 20155 :=
  one (certified_pair (j:=20154) (d:=405) p6499906477 p6499907287 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p14549 : Nat.Prime 14549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3637, 1)]) (.cons p2 (.cons p3637 .nil)) (by decide +kernel)
private theorem p6500551397 : Nat.Prime 6500551397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (5879, 1), (14549, 1)]) (.cons p2 (.cons p19 (.cons p5879 (.cons p14549 .nil)))) (by decide +kernel)
private theorem p9547 : Nat.Prime 9547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p130011047 : Nat.Prime 130011047 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (619, 1), (9547, 1)]) (.cons p2 (.cons p11 (.cons p619 (.cons p9547 .nil)))) (by decide +kernel)
private theorem p6500552351 : Nat.Prime 6500552351 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (130011047, 1)]) (.cons p2 (.cons p5 (.cons p130011047 .nil))) (by decide +kernel)
private theorem row20155 : Covered 20155 20156 :=
  one (certified_pair (j:=20155) (d:=477) p6500551397 p6500552351 (by decide +kernel))
private theorem p77351 : Nat.Prime 77351 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1625299213 : Nat.Prime 1625299213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (103, 1), (77351, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103 (.cons p77351 .nil))))) (by decide +kernel)
private theorem p6501196853 : Nat.Prime 6501196853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1625299213, 1)]) (.cons p2 (.cons p1625299213 .nil)) (by decide +kernel)
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p6501196943 : Nat.Prime 6501196943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (5869, 1), (6673, 1)]) (.cons p2 (.cons p83 (.cons p5869 (.cons p6673 .nil)))) (by decide +kernel)
private theorem row20156 : Covered 20156 20157 :=
  one (certified_pair (j:=20156) (d:=45) p6501196853 p6501196943 (by decide +kernel))
private theorem p27091 : Nat.Prime 27091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p6772751 : Nat.Prime 6772751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (27091, 1)]) (.cons p2 (.cons p5 (.cons p27091 .nil))) (by decide +kernel)
private theorem p13545503 : Nat.Prime 13545503 :=
  certified_prime (a:=5) (f:=[(2, 1), (6772751, 1)]) (.cons p2 (.cons p6772751 .nil)) (by decide +kernel)
private theorem p27091007 : Nat.Prime 27091007 :=
  certified_prime (a:=5) (f:=[(2, 1), (13545503, 1)]) (.cons p2 (.cons p13545503 .nil)) (by decide +kernel)
private theorem p6501841681 : Nat.Prime 6501841681 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (27091007, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27091007 .nil)))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p6501842227 : Nat.Prime 6501842227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (31, 1), (199, 1), (5323, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p199 (.cons p5323 .nil)))))) (by decide +kernel)
private theorem row20157 : Covered 20157 20158 :=
  one (certified_pair (j:=20157) (d:=273) p6501841681 p6501842227 (by decide +kernel))
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p118399 : Nat.Prime 118399 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (7, 1), (2819, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2819 .nil)))) (by decide +kernel)
private theorem p473597 : Nat.Prime 473597 :=
  certified_prime (a:=2) (f:=[(2, 2), (118399, 1)]) (.cons p2 (.cons p118399 .nil)) (by decide +kernel)
private theorem p6502486811 : Nat.Prime 6502486811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (1373, 1), (473597, 1)]) (.cons p2 (.cons p5 (.cons p1373 (.cons p473597 .nil)))) (by decide +kernel)
private theorem p416399 : Nat.Prime 416399 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (37, 1), (331, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p331 .nil)))) (by decide +kernel)
private theorem p13324769 : Nat.Prime 13324769 :=
  certified_prime (a:=3) (f:=[(2, 5), (416399, 1)]) (.cons p2 (.cons p416399 .nil)) (by decide +kernel)
private theorem p6502487273 : Nat.Prime 6502487273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (61, 1), (13324769, 1)]) (.cons p2 (.cons p61 (.cons p13324769 .nil))) (by decide +kernel)
private theorem row20158 : Covered 20158 20159 :=
  one (certified_pair (j:=20158) (d:=231) p6502486811 p6502487273 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p63527 : Nat.Prime 63527 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (1381, 1)]) (.cons p2 (.cons p23 (.cons p1381 .nil))) (by decide +kernel)
private theorem p6503131937 : Nat.Prime 6503131937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (457, 1), (63527, 1)]) (.cons p2 (.cons p7 (.cons p457 (.cons p63527 .nil)))) (by decide +kernel)
private theorem p936511 : Nat.Prime 936511 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p31 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p3251566193 : Nat.Prime 3251566193 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (31, 1), (936511, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p936511 .nil)))) (by decide +kernel)
private theorem p6503132387 : Nat.Prime 6503132387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3251566193, 1)]) (.cons p2 (.cons p3251566193 .nil)) (by decide +kernel)
private theorem row20159 : Covered 20159 20160 :=
  one (certified_pair (j:=20159) (d:=225) p6503131937 p6503132387 (by decide +kernel))
private theorem p921737 : Nat.Prime 921737 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 2), (137, 1)]) (.cons p2 (.cons p29 (.cons p137 .nil))) (by decide +kernel)
private theorem p12904319 : Nat.Prime 12904319 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (921737, 1)]) (.cons p2 (.cons p7 (.cons p921737 .nil))) (by decide +kernel)
private theorem p6503776777 : Nat.Prime 6503776777 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 2), (7, 1), (12904319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12904319 .nil)))) (by decide +kernel)
private theorem p1885153 : Nat.Prime 1885153 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (73, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p269 .nil)))) (by decide +kernel)
private theorem p6503777851 : Nat.Prime 6503777851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (23, 1), (1885153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1885153 .nil))))) (by decide +kernel)
private theorem row20160 : Covered 20160 20161 :=
  one (certified_pair (j:=20160) (d:=537) p6503776777 p6503777851 (by decide +kernel))
private theorem p34591 : Nat.Prime 34591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p6504422459 : Nat.Prime 6504422459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (149, 1), (631, 1), (34591, 1)]) (.cons p2 (.cons p149 (.cons p631 (.cons p34591 .nil)))) (by decide +kernel)
private theorem p62581 : Nat.Prime 62581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p149 .nil))))) (by decide +kernel)
private theorem p1752269 : Nat.Prime 1752269 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (62581, 1)]) (.cons p2 (.cons p7 (.cons p62581 .nil))) (by decide +kernel)
private theorem p813052817 : Nat.Prime 813052817 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (1752269, 1)]) (.cons p2 (.cons p29 (.cons p1752269 .nil))) (by decide +kernel)
private theorem p6504422537 : Nat.Prime 6504422537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (813052817, 1)]) (.cons p2 (.cons p813052817 .nil)) (by decide +kernel)
private theorem row20161 : Covered 20161 20162 :=
  one (certified_pair (j:=20161) (d:=39) p6504422459 p6504422537 (by decide +kernel))
private theorem p6505066397 : Nat.Prime 6505066397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (47, 1), (563, 1), (1499, 1)]) (.cons p2 (.cons p41 (.cons p47 (.cons p563 (.cons p1499 .nil))))) (by decide +kernel)
private theorem p6315601 : Nat.Prime 6315601 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (5, 2), (19, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p277 .nil))))) (by decide +kernel)
private theorem p6505069031 : Nat.Prime 6505069031 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 1), (5, 1), (103, 1), (6315601, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p6315601 .nil)))) (by decide +kernel)
private theorem row20162 : Covered 20162 20163 :=
  one (certified_pair (j:=20162) (d:=1317) p6505066397 p6505069031 (by decide +kernel))
private theorem p744701 : Nat.Prime 744701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (677, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p677 .nil)))) (by decide +kernel)
private theorem p1489403 : Nat.Prime 1489403 :=
  certified_prime (a:=2) (f:=[(2, 1), (744701, 1)]) (.cons p2 (.cons p744701 .nil)) (by decide +kernel)
private theorem p20851643 : Nat.Prime 20851643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1489403, 1)]) (.cons p2 (.cons p7 (.cons p1489403 .nil))) (by decide +kernel)
private theorem p6505712617 : Nat.Prime 6505712617 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (20851643, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p20851643 .nil)))) (by decide +kernel)
private theorem p21260501 : Nat.Prime 21260501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (101, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p421 .nil)))) (by decide +kernel)
private theorem p6505713307 : Nat.Prime 6505713307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (21260501, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p21260501 .nil)))) (by decide +kernel)
private theorem row20163 : Covered 20163 20164 :=
  one (certified_pair (j:=20163) (d:=345) p6505712617 p6505713307 (by decide +kernel))
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p732533 : Nat.Prime 732533 :=
  certified_prime (a:=2) (f:=[(2, 2), (367, 1), (499, 1)]) (.cons p2 (.cons p367 (.cons p499 .nil))) (by decide +kernel)
private theorem p6506358107 : Nat.Prime 6506358107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4441, 1), (732533, 1)]) (.cons p2 (.cons p4441 (.cons p732533 .nil))) (by decide +kernel)
private theorem p16597853 : Nat.Prime 16597853 :=
  certified_prime (a:=2) (f:=[(2, 2), (389, 1), (10667, 1)]) (.cons p2 (.cons p389 (.cons p10667 .nil))) (by decide +kernel)
private theorem p6506358377 : Nat.Prime 6506358377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (16597853, 1)]) (.cons p2 (.cons p7 (.cons p16597853 .nil))) (by decide +kernel)
private theorem row20164 : Covered 20164 20165 :=
  one (certified_pair (j:=20164) (d:=135) p6506358107 p6506358377 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p793537 : Nat.Prime 793537 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p4133 .nil))) (by decide +kernel)
private theorem p6507003401 : Nat.Prime 6507003401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (41, 1), (793537, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p793537 .nil)))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p7949 : Nat.Prime 7949 :=
  certified_prime (a:=2) (f:=[(2, 2), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p6507003707 : Nat.Prime 6507003707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (7949, 1), (8353, 1)]) (.cons p2 (.cons p7 (.cons p7949 (.cons p8353 .nil)))) (by decide +kernel)
private theorem row20165 : Covered 20165 20166 :=
  one (certified_pair (j:=20165) (d:=153) p6507003401 p6507003707 (by decide +kernel))
private theorem p6507648577 : Nat.Prime 6507648577 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 2), (11, 1), (13, 1), (41, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p41 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p6456001 : Nat.Prime 6456001 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 3), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p38736007 : Nat.Prime 38736007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6456001, 1)]) (.cons p2 (.cons p3 (.cons p6456001 .nil))) (by decide +kernel)
private theorem p154944029 : Nat.Prime 154944029 :=
  certified_prime (a:=2) (f:=[(2, 2), (38736007, 1)]) (.cons p2 (.cons p38736007 .nil)) (by decide +kernel)
private theorem p6507649219 : Nat.Prime 6507649219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (154944029, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p154944029 .nil)))) (by decide +kernel)
private theorem row20166 : Covered 20166 20167 :=
  one (certified_pair (j:=20166) (d:=321) p6507648577 p6507649219 (by decide +kernel))
private theorem p1545913 : Nat.Prime 1545913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p421 .nil)))) (by decide +kernel)
private theorem p6508293731 : Nat.Prime 6508293731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (421, 1), (1545913, 1)]) (.cons p2 (.cons p5 (.cons p421 (.cons p1545913 .nil)))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p203384213 : Nat.Prime 203384213 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (263, 1), (1877, 1)]) (.cons p2 (.cons p103 (.cons p263 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p6508294817 : Nat.Prime 6508294817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (203384213, 1)]) (.cons p2 (.cons p203384213 .nil)) (by decide +kernel)
private theorem row20167 : Covered 20167 20168 :=
  one (certified_pair (j:=20167) (d:=543) p6508293731 p6508294817 (by decide +kernel))
private theorem p6469 : Nat.Prime 6469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p38699 : Nat.Prime 38699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1759, 1)]) (.cons p2 (.cons p11 (.cons p1759 .nil))) (by decide +kernel)
private theorem p6508939607 : Nat.Prime 6508939607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (6469, 1), (38699, 1)]) (.cons p2 (.cons p13 (.cons p6469 (.cons p38699 .nil)))) (by decide +kernel)
private theorem p3440243 : Nat.Prime 3440243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (307, 1), (431, 1)]) (.cons p2 (.cons p13 (.cons p307 (.cons p431 .nil)))) (by decide +kernel)
private theorem p6508939757 : Nat.Prime 6508939757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (3440243, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p3440243 .nil)))) (by decide +kernel)
private theorem row20168 : Covered 20168 20169 :=
  one (certified_pair (j:=20168) (d:=75) p6508939607 p6508939757 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p1249 .nil))) (by decide +kernel)
private theorem p86857 : Nat.Prime 86857 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p6509584723 : Nat.Prime 6509584723 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (12491, 1), (86857, 1)]) (.cons p2 (.cons p3 (.cons p12491 (.cons p86857 .nil)))) (by decide +kernel)
private theorem p3013697 : Nat.Prime 3013697 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2), (31, 2)]) (.cons p2 (.cons p7 (.cons p31 .nil))) (by decide +kernel)
private theorem p6509585521 : Nat.Prime 6509585521 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (3013697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3013697 .nil)))) (by decide +kernel)
private theorem row20169 : Covered 20169 20170 :=
  one (certified_pair (j:=20169) (d:=399) p6509584723 p6509585521 (by decide +kernel))
private theorem p12519673 : Nat.Prime 12519673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (47, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p1009 .nil))))) (by decide +kernel)
private theorem p6510229961 : Nat.Prime 6510229961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (12519673, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p12519673 .nil)))) (by decide +kernel)
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p18269 : Nat.Prime 18269 :=
  certified_prime (a:=2) (f:=[(2, 2), (4567, 1)]) (.cons p2 (.cons p4567 .nil)) (by decide +kernel)
private theorem p6510231227 : Nat.Prime 6510231227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (223, 1), (18269, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p223 (.cons p18269 .nil))))) (by decide +kernel)
private theorem row20170 : Covered 20170 20171 :=
  one (certified_pair (j:=20170) (d:=633) p6510229961 p6510231227 (by decide +kernel))
private theorem p20899 : Nat.Prime 20899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p7732631 : Nat.Prime 7732631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (37, 1), (20899, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p20899 .nil)))) (by decide +kernel)
private theorem p6510875303 : Nat.Prime 6510875303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (421, 1), (7732631, 1)]) (.cons p2 (.cons p421 (.cons p7732631 .nil))) (by decide +kernel)
private theorem p5443877 : Nat.Prime 5443877 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (223, 1), (359, 1)]) (.cons p2 (.cons p17 (.cons p223 (.cons p359 .nil)))) (by decide +kernel)
private theorem p6510876893 : Nat.Prime 6510876893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (5443877, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p5443877 .nil)))) (by decide +kernel)
private theorem row20171 : Covered 20171 20172 :=
  one (certified_pair (j:=20171) (d:=795) p6510875303 p6510876893 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p3136571 : Nat.Prime 3136571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (83, 1), (3779, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p3779 .nil)))) (by decide +kernel)
private theorem p6511521397 : Nat.Prime 6511521397 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (173, 1), (3136571, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p3136571 .nil)))) (by decide +kernel)
private theorem p29033 : Nat.Prime 29033 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (191, 1)]) (.cons p2 (.cons p19 (.cons p191 .nil))) (by decide +kernel)
private theorem p10335749 : Nat.Prime 10335749 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (29033, 1)]) (.cons p2 (.cons p89 (.cons p29033 .nil))) (by decide +kernel)
private theorem p6511521871 : Nat.Prime 6511521871 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (10335749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p10335749 .nil))))) (by decide +kernel)
private theorem row20172 : Covered 20172 20173 :=
  one (certified_pair (j:=20172) (d:=237) p6511521397 p6511521871 (by decide +kernel))
private theorem p34274563 : Nat.Prime 34274563 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (97, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p97 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p6512166971 : Nat.Prime 6512166971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (34274563, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p34274563 .nil)))) (by decide +kernel)
private theorem p20177 : Nat.Prime 20177 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (97, 1)]) (.cons p2 (.cons p13 (.cons p97 .nil))) (by decide +kernel)
private theorem p19854169 : Nat.Prime 19854169 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (41, 1), (20177, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p20177 .nil)))) (by decide +kernel)
private theorem p6512167433 : Nat.Prime 6512167433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (41, 1), (19854169, 1)]) (.cons p2 (.cons p41 (.cons p19854169 .nil))) (by decide +kernel)
private theorem row20173 : Covered 20173 20174 :=
  one (certified_pair (j:=20173) (d:=231) p6512166971 p6512167433 (by decide +kernel))
private theorem p1628203069 : Nat.Prime 1628203069 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 2), (233, 1), (389, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p389 (.cons p499 .nil))))) (by decide +kernel)
private theorem p6512812277 : Nat.Prime 6512812277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1628203069, 1)]) (.cons p2 (.cons p1628203069 .nil)) (by decide +kernel)
private theorem p2018851 : Nat.Prime 2018851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (43, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p313 .nil))))) (by decide +kernel)
private theorem p6512813327 : Nat.Prime 6512813327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1613, 1), (2018851, 1)]) (.cons p2 (.cons p1613 (.cons p2018851 .nil))) (by decide +kernel)
private theorem row20174 : Covered 20174 20175 :=
  one (certified_pair (j:=20174) (d:=525) p6512812277 p6512813327 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6513458359 : Nat.Prime 6513458359 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (41, 1), (761, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p761 (.cons p3163 .nil)))))) (by decide +kernel)
private theorem p62627 : Nat.Prime 62627 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (181, 1)]) (.cons p2 (.cons p173 (.cons p181 .nil))) (by decide +kernel)
private theorem p6513458509 : Nat.Prime 6513458509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 5), (107, 1), (62627, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p62627 .nil)))) (by decide +kernel)
private theorem row20175 : Covered 20175 20176 :=
  one (certified_pair (j:=20175) (d:=75) p6513458359 p6513458509 (by decide +kernel))
private theorem p238019 : Nat.Prime 238019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (349, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p349 .nil)))) (by decide +kernel)
private theorem p6514103993 : Nat.Prime 6514103993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (311, 1), (238019, 1)]) (.cons p2 (.cons p11 (.cons p311 (.cons p238019 .nil)))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p3257052101 : Nat.Prime 3257052101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 1), (1129, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1129 (.cons p1697 .nil))))) (by decide +kernel)
private theorem p6514104203 : Nat.Prime 6514104203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3257052101, 1)]) (.cons p2 (.cons p3257052101 .nil)) (by decide +kernel)
private theorem row20176 : Covered 20176 20177 :=
  one (certified_pair (j:=20176) (d:=105) p6514103993 p6514104203 (by decide +kernel))
private theorem p407171851 : Nat.Prime 407171851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (269, 1), (10091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 (.cons p10091 .nil))))) (by decide +kernel)
private theorem p6514749617 : Nat.Prime 6514749617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (407171851, 1)]) (.cons p2 (.cons p407171851 .nil)) (by decide +kernel)
private theorem p1337731 : Nat.Prime 1337731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (43, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p43 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p6514749971 : Nat.Prime 6514749971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (487, 1), (1337731, 1)]) (.cons p2 (.cons p5 (.cons p487 (.cons p1337731 .nil)))) (by decide +kernel)
private theorem row20177 : Covered 20177 20178 :=
  one (certified_pair (j:=20177) (d:=177) p6514749617 p6514749971 (by decide +kernel))
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p6515395363 : Nat.Prime 6515395363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (479, 1), (2633, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p479 (.cons p2633 .nil)))))) (by decide +kernel)
private theorem p288803 : Nat.Prime 288803 :=
  certified_prime (a:=2) (f:=[(2, 1), (197, 1), (733, 1)]) (.cons p2 (.cons p197 (.cons p733 .nil))) (by decide +kernel)
private theorem p6515395681 : Nat.Prime 6515395681 :=
  certified_prime_with_fuel (fuel:=33) (a:=38) (f:=[(2, 5), (3, 1), (5, 1), (47, 1), (288803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p288803 .nil))))) (by decide +kernel)
private theorem row20178 : Covered 20178 20179 :=
  one (certified_pair (j:=20178) (d:=159) p6515395363 p6515395681 (by decide +kernel))
private theorem p169777 : Nat.Prime 169777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p6516041261 : Nat.Prime 6516041261 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (101, 1), (169777, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p101 (.cons p169777 .nil))))) (by decide +kernel)
private theorem p59441 : Nat.Prime 59441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (743, 1)]) (.cons p2 (.cons p5 (.cons p743 .nil))) (by decide +kernel)
private theorem p6516041303 : Nat.Prime 6516041303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (929, 1), (59441, 1)]) (.cons p2 (.cons p59 (.cons p929 (.cons p59441 .nil)))) (by decide +kernel)
private theorem row20179 : Covered 20179 20180 :=
  one (certified_pair (j:=20179) (d:=21) p6516041261 p6516041303 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p814585873 : Nat.Prime 814585873 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (29, 2), (1187, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p1187 .nil))))) (by decide +kernel)
private theorem p3258343493 : Nat.Prime 3258343493 :=
  certified_prime (a:=2) (f:=[(2, 2), (814585873, 1)]) (.cons p2 (.cons p814585873 .nil)) (by decide +kernel)
private theorem p6516686987 : Nat.Prime 6516686987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3258343493, 1)]) (.cons p2 (.cons p3258343493 .nil)) (by decide +kernel)
private theorem p31907 : Nat.Prime 31907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4403167 : Nat.Prime 4403167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (31907, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31907 .nil)))) (by decide +kernel)
private theorem p6516687161 : Nat.Prime 6516687161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (4403167, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p4403167 .nil)))) (by decide +kernel)
private theorem row20180 : Covered 20180 20181 :=
  one (certified_pair (j:=20180) (d:=87) p6516686987 p6516687161 (by decide +kernel))
private theorem p6517332553 : Nat.Prime 6517332553 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (211, 1), (1061, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p1061 (.cons p1213 .nil))))) (by decide +kernel)
private theorem p94561 : Nat.Prime 94561 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p6517333243 : Nat.Prime 6517333243 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (547, 1), (94561, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p547 (.cons p94561 .nil))))) (by decide +kernel)
private theorem row20181 : Covered 20181 20182 :=
  one (certified_pair (j:=20181) (d:=345) p6517332553 p6517333243 (by decide +kernel))
private theorem p963343 : Nat.Prime 963343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (109, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p491 .nil)))) (by decide +kernel)
private theorem p6517978739 : Nat.Prime 6517978739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (199, 1), (963343, 1)]) (.cons p2 (.cons p17 (.cons p199 (.cons p963343 .nil)))) (by decide +kernel)
private theorem p10093 : Nat.Prime 10093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p58196239 : Nat.Prime 58196239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 2), (10093, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p10093 .nil)))) (by decide +kernel)
private theorem p6517978769 : Nat.Prime 6517978769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (58196239, 1)]) (.cons p2 (.cons p7 (.cons p58196239 .nil))) (by decide +kernel)
private theorem row20182 : Covered 20182 20183 :=
  one (certified_pair (j:=20182) (d:=15) p6517978739 p6517978769 (by decide +kernel))
private theorem p264619 : Nat.Prime 264619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (61, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p241 .nil)))) (by decide +kernel)
private theorem p6518624447 : Nat.Prime 6518624447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (109, 1), (113, 1), (264619, 1)]) (.cons p2 (.cons p109 (.cons p113 (.cons p264619 .nil)))) (by decide +kernel)
private theorem p39679 : Nat.Prime 39679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p389 .nil)))) (by decide +kernel)
private theorem p6518624837 : Nat.Prime 6518624837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (613, 1), (39679, 1)]) (.cons p2 (.cons p67 (.cons p613 (.cons p39679 .nil)))) (by decide +kernel)
private theorem row20183 : Covered 20183 20184 :=
  one (certified_pair (j:=20183) (d:=195) p6518624447 p6518624837 (by decide +kernel))
private theorem p217309 : Nat.Prime 217309 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p199 .nil))))) (by decide +kernel)
private theorem p6519270001 : Nat.Prime 6519270001 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 4), (3, 1), (5, 4), (217309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p217309 .nil)))) (by decide +kernel)
private theorem p1326673 : Nat.Prime 1326673 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p83 .nil)))) (by decide +kernel)
private theorem p6519271123 : Nat.Prime 6519271123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (1326673, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1326673 .nil))))) (by decide +kernel)
private theorem row20184 : Covered 20184 20185 :=
  one (certified_pair (j:=20184) (d:=561) p6519270001 p6519271123 (by decide +kernel))
private theorem p27487 : Nat.Prime 27487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (509, 1)]) (.cons p2 (.cons p3 (.cons p509 .nil))) (by decide +kernel)
private theorem p130398329 : Nat.Prime 130398329 :=
  certified_prime (a:=3) (f:=[(2, 3), (593, 1), (27487, 1)]) (.cons p2 (.cons p593 (.cons p27487 .nil))) (by decide +kernel)
private theorem p6519916451 : Nat.Prime 6519916451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (130398329, 1)]) (.cons p2 (.cons p5 (.cons p130398329 .nil))) (by decide +kernel)
private theorem p10909 : Nat.Prime 10909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p6519916577 : Nat.Prime 6519916577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (19, 1), (983, 1), (10909, 1)]) (.cons p2 (.cons p19 (.cons p983 (.cons p10909 .nil)))) (by decide +kernel)
private theorem row20185 : Covered 20185 20186 :=
  one (certified_pair (j:=20185) (d:=63) p6519916451 p6519916577 (by decide +kernel))
private theorem p8717329 : Nat.Prime 8717329 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 3), (17, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p6520562093 : Nat.Prime 6520562093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (8717329, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p8717329 .nil)))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p6520562903 : Nat.Prime 6520562903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (109, 1), (1109, 1), (3853, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p1109 (.cons p3853 .nil))))) (by decide +kernel)
private theorem row20186 : Covered 20186 20187 :=
  one (certified_pair (j:=20186) (d:=405) p6520562093 p6520562903 (by decide +kernel))
private theorem p2259601 : Nat.Prime 2259601 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 2), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p269 .nil))))) (by decide +kernel)
private theorem p6521208487 : Nat.Prime 6521208487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (37, 1), (2259601, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p2259601 .nil))))) (by decide +kernel)
private theorem p48673 : Nat.Prime 48673 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 2), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p6521208541 : Nat.Prime 6521208541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (29, 1), (48673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p48673 .nil))))))) (by decide +kernel)
private theorem row20187 : Covered 20187 20188 :=
  one (certified_pair (j:=20187) (d:=27) p6521208487 p6521208541 (by decide +kernel))
private theorem p14759 : Nat.Prime 14759 :=
  certified_prime (a:=17) (f:=[(2, 1), (47, 1), (157, 1)]) (.cons p2 (.cons p47 (.cons p157 .nil))) (by decide +kernel)
private theorem p11047 : Nat.Prime 11047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p44189 : Nat.Prime 44189 :=
  certified_prime (a:=2) (f:=[(2, 2), (11047, 1)]) (.cons p2 (.cons p11047 .nil)) (by decide +kernel)
private theorem p6521854511 : Nat.Prime 6521854511 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (14759, 1), (44189, 1)]) (.cons p2 (.cons p5 (.cons p14759 (.cons p44189 .nil)))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6521854613 : Nat.Prime 6521854613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (2311, 1), (7753, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2311 (.cons p7753 .nil))))) (by decide +kernel)
private theorem row20188 : Covered 20188 20189 :=
  one (certified_pair (j:=20188) (d:=51) p6521854511 p6521854613 (by decide +kernel))
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p399761 : Nat.Prime 399761 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (19, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p263 .nil)))) (by decide +kernel)
private theorem p6522500477 : Nat.Prime 6522500477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (4079, 1), (399761, 1)]) (.cons p2 (.cons p4079 (.cons p399761 .nil))) (by decide +kernel)
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p59009 : Nat.Prime 59009 :=
  certified_prime (a:=3) (f:=[(2, 7), (461, 1)]) (.cons p2 (.cons p461 .nil)) (by decide +kernel)
private theorem p6522500807 : Nat.Prime 6522500807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (3251, 1), (59009, 1)]) (.cons p2 (.cons p17 (.cons p3251 (.cons p59009 .nil)))) (by decide +kernel)
private theorem row20189 : Covered 20189 20190 :=
  one (certified_pair (j:=20189) (d:=165) p6522500477 p6522500807 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p98835553 : Nat.Prime 98835553 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (17, 1), (2243, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2243 .nil)))) (by decide +kernel)
private theorem p6523146499 : Nat.Prime 6523146499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (98835553, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p98835553 .nil)))) (by decide +kernel)
private theorem p404461 : Nat.Prime 404461 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p107 .nil))))) (by decide +kernel)
private theorem p6523147009 : Nat.Prime 6523147009 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 8), (3, 2), (7, 1), (404461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p404461 .nil)))) (by decide +kernel)
private theorem row20190 : Covered 20190 20191 :=
  one (certified_pair (j:=20190) (d:=255) p6523146499 p6523147009 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p280859 : Nat.Prime 280859 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 2), (389, 1)]) (.cons p2 (.cons p19 (.cons p389 .nil))) (by decide +kernel)
private theorem p6523792853 : Nat.Prime 6523792853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5807, 1), (280859, 1)]) (.cons p2 (.cons p5807 (.cons p280859 .nil))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p67993 : Nat.Prime 67993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p2833 .nil))) (by decide +kernel)
private theorem p11286839 : Nat.Prime 11286839 :=
  certified_prime (a:=7) (f:=[(2, 1), (83, 1), (67993, 1)]) (.cons p2 (.cons p83 (.cons p67993 .nil))) (by decide +kernel)
private theorem p6523792943 : Nat.Prime 6523792943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 2), (11286839, 1)]) (.cons p2 (.cons p17 (.cons p11286839 .nil))) (by decide +kernel)
private theorem row20191 : Covered 20191 20192 :=
  one (certified_pair (j:=20191) (d:=45) p6523792853 p6523792943 (by decide +kernel))
private theorem p37189 : Nat.Prime 37189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p9594763 : Nat.Prime 9594763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (37189, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p37189 .nil)))) (by decide +kernel)
private theorem p38379053 : Nat.Prime 38379053 :=
  certified_prime (a:=2) (f:=[(2, 2), (9594763, 1)]) (.cons p2 (.cons p9594763 .nil)) (by decide +kernel)
private theorem p6524439011 : Nat.Prime 6524439011 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (17, 1), (38379053, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p38379053 .nil)))) (by decide +kernel)
private theorem p6029 : Nat.Prime 6029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p203888723 : Nat.Prime 203888723 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (457, 1), (6029, 1)]) (.cons p2 (.cons p37 (.cons p457 (.cons p6029 .nil)))) (by decide +kernel)
private theorem p6524439137 : Nat.Prime 6524439137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (203888723, 1)]) (.cons p2 (.cons p203888723 .nil)) (by decide +kernel)
private theorem row20192 : Covered 20192 20193 :=
  one (certified_pair (j:=20192) (d:=63) p6524439011 p6524439137 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p183361 : Nat.Prime 183361 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 .nil)))) (by decide +kernel)
private theorem p6525084547 : Nat.Prime 6525084547 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (659, 1), (183361, 1)]) (.cons p2 (.cons p3 (.cons p659 (.cons p183361 .nil)))) (by decide +kernel)
private theorem p15233 : Nat.Prime 15233 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p6525086017 : Nat.Prime 6525086017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 1), (23, 1), (97, 1), (15233, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p97 (.cons p15233 .nil))))) (by decide +kernel)
private theorem row20193 : Covered 20193 20194 :=
  one (certified_pair (j:=20193) (d:=735) p6525084547 p6525086017 (by decide +kernel))
private theorem p10039 : Nat.Prime 10039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p325019 : Nat.Prime 325019 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (1609, 1)]) (.cons p2 (.cons p101 (.cons p1609 .nil))) (by decide +kernel)
private theorem p6525731483 : Nat.Prime 6525731483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (10039, 1), (325019, 1)]) (.cons p2 (.cons p10039 (.cons p325019 .nil))) (by decide +kernel)
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p51481 : Nat.Prime 51481 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p6525731561 : Nat.Prime 6525731561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (3169, 1), (51481, 1)]) (.cons p2 (.cons p5 (.cons p3169 (.cons p51481 .nil)))) (by decide +kernel)
private theorem row20194 : Covered 20194 20195 :=
  one (certified_pair (j:=20194) (d:=39) p6525731483 p6525731561 (by decide +kernel))
private theorem p2514013 : Nat.Prime 2514013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (383, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p547 .nil)))) (by decide +kernel)
private theorem p6526377749 : Nat.Prime 6526377749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (59, 1), (2514013, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p2514013 .nil)))) (by decide +kernel)
private theorem p57829 : Nat.Prime 57829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (61, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p79 .nil)))) (by decide +kernel)
private theorem p231317 : Nat.Prime 231317 :=
  certified_prime (a:=2) (f:=[(2, 2), (57829, 1)]) (.cons p2 (.cons p57829 .nil)) (by decide +kernel)
private theorem p6526377839 : Nat.Prime 6526377839 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (14107, 1), (231317, 1)]) (.cons p2 (.cons p14107 (.cons p231317 .nil))) (by decide +kernel)
private theorem row20195 : Covered 20195 20196 :=
  one (certified_pair (j:=20195) (d:=45) p6526377749 p6526377839 (by decide +kernel))
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p6527023999 : Nat.Prime 6527023999 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (37, 1), (389, 1), (6871, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p389 (.cons p6871 .nil)))))) (by decide +kernel)
private theorem p20357 : Nat.Prime 20357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (727, 1)]) (.cons p2 (.cons p7 (.cons p727 .nil))) (by decide +kernel)
private theorem p6527024197 : Nat.Prime 6527024197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (347, 1), (20357, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p347 (.cons p20357 .nil)))))) (by decide +kernel)
private theorem row20196 : Covered 20196 20197 :=
  one (certified_pair (j:=20196) (d:=99) p6527023999 p6527024197 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p29077 : Nat.Prime 29077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2423, 1)]) (.cons p2 (.cons p3 (.cons p2423 .nil))) (by decide +kernel)
private theorem p1631917549 : Nat.Prime 1631917549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1559, 1), (29077, 1)]) (.cons p2 (.cons p3 (.cons p1559 (.cons p29077 .nil)))) (by decide +kernel)
private theorem p6527670197 : Nat.Prime 6527670197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1631917549, 1)]) (.cons p2 (.cons p1631917549 .nil)) (by decide +kernel)
private theorem p10859 : Nat.Prime 10859 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p61 (.cons p89 .nil))) (by decide +kernel)
private theorem p6527670671 : Nat.Prime 6527670671 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (47, 1), (1279, 1), (10859, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1279 (.cons p10859 .nil))))) (by decide +kernel)
private theorem row20197 : Covered 20197 20198 :=
  one (certified_pair (j:=20197) (d:=237) p6527670197 p6527670671 (by decide +kernel))
private theorem p206383 : Nat.Prime 206383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (53, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p59 .nil))))) (by decide +kernel)
private theorem p825533 : Nat.Prime 825533 :=
  certified_prime (a:=2) (f:=[(2, 2), (206383, 1)]) (.cons p2 (.cons p206383 .nil)) (by decide +kernel)
private theorem p4953199 : Nat.Prime 4953199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (825533, 1)]) (.cons p2 (.cons p3 (.cons p825533 .nil))) (by decide +kernel)
private theorem p6528316283 : Nat.Prime 6528316283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (659, 1), (4953199, 1)]) (.cons p2 (.cons p659 (.cons p4953199 .nil))) (by decide +kernel)
private theorem p261971 : Nat.Prime 261971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p67 .nil))))) (by decide +kernel)
private theorem p6528317321 : Nat.Prime 6528317321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (89, 1), (261971, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 (.cons p261971 .nil))))) (by decide +kernel)
private theorem row20198 : Covered 20198 20199 :=
  one (certified_pair (j:=20198) (d:=519) p6528316283 p6528317321 (by decide +kernel))
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p4836269 : Nat.Prime 4836269 :=
  certified_prime (a:=2) (f:=[(2, 2), (251, 1), (4817, 1)]) (.cons p2 (.cons p251 (.cons p4817 .nil))) (by decide +kernel)
private theorem p6528963151 : Nat.Prime 6528963151 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (4836269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4836269 .nil)))) (by decide +kernel)
private theorem p16069 : Nat.Prime 16069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p6528963253 : Nat.Prime 6528963253 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (691, 1), (16069, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p691 (.cons p16069 .nil))))) (by decide +kernel)
private theorem row20199 : Covered 20199 20200 :=
  one (certified_pair (j:=20199) (d:=51) p6528963151 p6528963253 (by decide +kernel))
private theorem p1423193 : Nat.Prime 1423193 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (4339, 1)]) (.cons p2 (.cons p41 (.cons p4339 .nil))) (by decide +kernel)
private theorem p105316283 : Nat.Prime 105316283 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1423193, 1)]) (.cons p2 (.cons p37 (.cons p1423193 .nil))) (by decide +kernel)
private theorem p6529609547 : Nat.Prime 6529609547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (105316283, 1)]) (.cons p2 (.cons p31 (.cons p105316283 .nil))) (by decide +kernel)
private theorem p18787 : Nat.Prime 18787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p6529609721 : Nat.Prime 6529609721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (8689, 1), (18787, 1)]) (.cons p2 (.cons p5 (.cons p8689 (.cons p18787 .nil)))) (by decide +kernel)
private theorem row20200 : Covered 20200 20201 :=
  one (certified_pair (j:=20200) (d:=87) p6529609547 p6529609721 (by decide +kernel))
private theorem p12413 : Nat.Prime 12413 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (107, 1)]) (.cons p2 (.cons p29 (.cons p107 .nil))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p15473 : Nat.Prime 15473 :=
  certified_prime (a:=3) (f:=[(2, 4), (967, 1)]) (.cons p2 (.cons p967 .nil)) (by decide +kernel)
private theorem p6530255867 : Nat.Prime 6530255867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (12413, 1), (15473, 1)]) (.cons p2 (.cons p17 (.cons p12413 (.cons p15473 .nil)))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p6530256329 : Nat.Prime 6530256329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (47, 1), (2857, 1), (6079, 1)]) (.cons p2 (.cons p47 (.cons p2857 (.cons p6079 .nil)))) (by decide +kernel)
private theorem row20201 : Covered 20201 20202 :=
  one (certified_pair (j:=20201) (d:=231) p6530255867 p6530256329 (by decide +kernel))
private theorem p16693 : Nat.Prime 16693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 .nil)))) (by decide +kernel)
private theorem p16301 : Nat.Prime 16301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p32603 : Nat.Prime 32603 :=
  certified_prime (a:=2) (f:=[(2, 1), (16301, 1)]) (.cons p2 (.cons p16301 .nil)) (by decide +kernel)
private theorem p6530902549 : Nat.Prime 6530902549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (16693, 1), (32603, 1)]) (.cons p2 (.cons p3 (.cons p16693 (.cons p32603 .nil)))) (by decide +kernel)
private theorem p52103 : Nat.Prime 52103 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (239, 1)]) (.cons p2 (.cons p109 (.cons p239 .nil))) (by decide +kernel)
private theorem p6530902639 : Nat.Prime 6530902639 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1607, 1), (52103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1607 (.cons p52103 .nil))))) (by decide +kernel)
private theorem row20202 : Covered 20202 20203 :=
  one (certified_pair (j:=20202) (d:=45) p6530902549 p6530902639 (by decide +kernel))
private theorem p7243 : Nat.Prime 7243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p450887 : Nat.Prime 450887 :=
  certified_prime (a:=5) (f:=[(2, 1), (151, 1), (1493, 1)]) (.cons p2 (.cons p151 (.cons p1493 .nil))) (by decide +kernel)
private theorem p6531549083 : Nat.Prime 6531549083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7243, 1), (450887, 1)]) (.cons p2 (.cons p7243 (.cons p450887 .nil))) (by decide +kernel)
private theorem p6451 : Nat.Prime 6451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p180629 : Nat.Prime 180629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (6451, 1)]) (.cons p2 (.cons p7 (.cons p6451 .nil))) (by decide +kernel)
private theorem p1445033 : Nat.Prime 1445033 :=
  certified_prime (a:=3) (f:=[(2, 3), (180629, 1)]) (.cons p2 (.cons p180629 .nil)) (by decide +kernel)
private theorem p6531549161 : Nat.Prime 6531549161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (113, 1), (1445033, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p1445033 .nil)))) (by decide +kernel)
private theorem row20203 : Covered 20203 20204 :=
  one (certified_pair (j:=20203) (d:=39) p6531549083 p6531549161 (by decide +kernel))
private theorem p9623 : Nat.Prime 9623 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (283, 1)]) (.cons p2 (.cons p17 (.cons p283 .nil))) (by decide +kernel)
private theorem p250199 : Nat.Prime 250199 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (9623, 1)]) (.cons p2 (.cons p13 (.cons p9623 .nil))) (by decide +kernel)
private theorem p6532195493 : Nat.Prime 6532195493 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (61, 1), (107, 1), (250199, 1)]) (.cons p2 (.cons p61 (.cons p107 (.cons p250199 .nil)))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p653219587 : Nat.Prime 653219587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (907, 1), (13337, 1)]) (.cons p2 (.cons p3 (.cons p907 (.cons p13337 .nil)))) (by decide +kernel)
private theorem p6532195871 : Nat.Prime 6532195871 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 1), (5, 1), (653219587, 1)]) (.cons p2 (.cons p5 (.cons p653219587 .nil))) (by decide +kernel)
private theorem row20204 : Covered 20204 20205 :=
  one (certified_pair (j:=20204) (d:=189) p6532195493 p6532195871 (by decide +kernel))
private theorem p31091 : Nat.Prime 31091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3109, 1)]) (.cons p2 (.cons p5 (.cons p3109 .nil))) (by decide +kernel)
private theorem p5285471 : Nat.Prime 5285471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (31091, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31091 .nil)))) (by decide +kernel)
private theorem p6532842157 : Nat.Prime 6532842157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (103, 1), (5285471, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p5285471 .nil)))) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p6532842391 : Nat.Prime 6532842391 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (2213, 1), (5179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p2213 (.cons p5179 .nil)))))) (by decide +kernel)
private theorem row20205 : Covered 20205 20206 :=
  one (certified_pair (j:=20205) (d:=117) p6532842157 p6532842391 (by decide +kernel))
private theorem p22907 : Nat.Prime 22907 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (881, 1)]) (.cons p2 (.cons p13 (.cons p881 .nil))) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p142609 : Nat.Prime 142609 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p6533488727 : Nat.Prime 6533488727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (22907, 1), (142609, 1)]) (.cons p2 (.cons p22907 (.cons p142609 .nil))) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p75347 : Nat.Prime 75347 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (373, 1)]) (.cons p2 (.cons p101 (.cons p373 .nil))) (by decide +kernel)
private theorem p1633372267 : Nat.Prime 1633372267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3613, 1), (75347, 1)]) (.cons p2 (.cons p3 (.cons p3613 (.cons p75347 .nil)))) (by decide +kernel)
private theorem p6533489069 : Nat.Prime 6533489069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1633372267, 1)]) (.cons p2 (.cons p1633372267 .nil)) (by decide +kernel)
private theorem row20206 : Covered 20206 20207 :=
  one (certified_pair (j:=20206) (d:=171) p6533488727 p6533489069 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p271261 : Nat.Prime 271261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p137 .nil))))) (by decide +kernel)
private theorem p6534134969 : Nat.Prime 6534134969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (3011, 1), (271261, 1)]) (.cons p2 (.cons p3011 (.cons p271261 .nil))) (by decide +kernel)
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p4647323 : Nat.Prime 4647323 :=
  certified_prime (a:=2) (f:=[(2, 1), (383, 1), (6067, 1)]) (.cons p2 (.cons p383 (.cons p6067 .nil))) (by decide +kernel)
private theorem p6534136139 : Nat.Prime 6534136139 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (19, 1), (37, 1), (4647323, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p4647323 .nil)))) (by decide +kernel)
private theorem row20207 : Covered 20207 20208 :=
  one (certified_pair (j:=20207) (d:=585) p6534134969 p6534136139 (by decide +kernel))
private theorem p1815217 : Nat.Prime 1815217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (13, 1), (2909, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2909 .nil)))) (by decide +kernel)
private theorem p10891303 : Nat.Prime 10891303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1815217, 1)]) (.cons p2 (.cons p3 (.cons p1815217 .nil))) (by decide +kernel)
private theorem p43565213 : Nat.Prime 43565213 :=
  certified_prime (a:=2) (f:=[(2, 2), (10891303, 1)]) (.cons p2 (.cons p10891303 .nil)) (by decide +kernel)
private theorem p6534781951 : Nat.Prime 6534781951 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43565213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43565213 .nil)))) (by decide +kernel)
private theorem p2062747 : Nat.Prime 2062747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p107 .nil))))) (by decide +kernel)
private theorem p181521737 : Nat.Prime 181521737 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (2062747, 1)]) (.cons p2 (.cons p11 (.cons p2062747 .nil))) (by decide +kernel)
private theorem p6534782533 : Nat.Prime 6534782533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (181521737, 1)]) (.cons p2 (.cons p3 (.cons p181521737 .nil))) (by decide +kernel)
private theorem row20208 : Covered 20208 20209 :=
  one (certified_pair (j:=20208) (d:=291) p6534781951 p6534782533 (by decide +kernel))
private theorem p479137 : Nat.Prime 479137 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p59412989 : Nat.Prime 59412989 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (479137, 1)]) (.cons p2 (.cons p31 (.cons p479137 .nil))) (by decide +kernel)
private theorem p6535428791 : Nat.Prime 6535428791 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (11, 1), (59412989, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59412989 .nil)))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p6535429133 : Nat.Prime 6535429133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (89, 1), (131, 1), (3259, 1)]) (.cons p2 (.cons p43 (.cons p89 (.cons p131 (.cons p3259 .nil))))) (by decide +kernel)
private theorem row20209 : Covered 20209 20210 :=
  one (certified_pair (j:=20209) (d:=171) p6535428791 p6535429133 (by decide +kernel))
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p9843487 : Nat.Prime 9843487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1039, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p1039 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p6536075369 : Nat.Prime 6536075369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (83, 1), (9843487, 1)]) (.cons p2 (.cons p83 (.cons p9843487 .nil))) (by decide +kernel)
private theorem p48776687 : Nat.Prime 48776687 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (233, 1), (787, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p233 (.cons p787 .nil))))) (by decide +kernel)
private theorem p6536076059 : Nat.Prime 6536076059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (67, 1), (48776687, 1)]) (.cons p2 (.cons p67 (.cons p48776687 .nil))) (by decide +kernel)
private theorem row20210 : Covered 20210 20211 :=
  one (certified_pair (j:=20210) (d:=345) p6536075369 p6536076059 (by decide +kernel))
private theorem p6536721643 : Nat.Prime 6536721643 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (71, 1), (179, 1), (7793, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 (.cons p179 (.cons p7793 .nil)))))) (by decide +kernel)
private theorem p815459 : Nat.Prime 815459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (53, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p157 .nil)))) (by decide +kernel)
private theorem p1630919 : Nat.Prime 1630919 :=
  certified_prime (a:=11) (f:=[(2, 1), (815459, 1)]) (.cons p2 (.cons p815459 .nil)) (by decide +kernel)
private theorem p6536723353 : Nat.Prime 6536723353 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (167, 1), (1630919, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p1630919 .nil)))) (by decide +kernel)
private theorem row20211 : Covered 20211 20212 :=
  one (certified_pair (j:=20211) (d:=855) p6536721643 p6536723353 (by decide +kernel))
private theorem p9437 : Nat.Prime 9437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p337 .nil))) (by decide +kernel)
private theorem p346369 : Nat.Prime 346369 :=
  certified_prime (a:=19) (f:=[(2, 8), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6537368507 : Nat.Prime 6537368507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (9437, 1), (346369, 1)]) (.cons p2 (.cons p9437 (.cons p346369 .nil))) (by decide +kernel)
private theorem p172399 : Nat.Prime 172399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (59, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p487 .nil)))) (by decide +kernel)
private theorem p163434253 : Nat.Prime 163434253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (172399, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p172399 .nil)))) (by decide +kernel)
private theorem p6537370121 : Nat.Prime 6537370121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (163434253, 1)]) (.cons p2 (.cons p5 (.cons p163434253 .nil))) (by decide +kernel)
private theorem row20212 : Covered 20212 20213 :=
  one (certified_pair (j:=20212) (d:=807) p6537368507 p6537370121 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p1000921 : Nat.Prime 1000921 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p439 .nil))))) (by decide +kernel)
private theorem p6538015973 : Nat.Prime 6538015973 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (23, 1), (71, 1), (1000921, 1)]) (.cons p2 (.cons p23 (.cons p71 (.cons p1000921 .nil)))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p130760327 : Nat.Prime 130760327 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (197, 1), (4201, 1)]) (.cons p2 (.cons p79 (.cons p197 (.cons p4201 .nil)))) (by decide +kernel)
private theorem p6538016351 : Nat.Prime 6538016351 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (130760327, 1)]) (.cons p2 (.cons p5 (.cons p130760327 .nil))) (by decide +kernel)
private theorem row20213 : Covered 20213 20214 :=
  one (certified_pair (j:=20213) (d:=189) p6538015973 p6538016351 (by decide +kernel))
private theorem p107473 : Nat.Prime 107473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2239, 1)]) (.cons p2 (.cons p3 (.cons p2239 .nil))) (by decide +kernel)
private theorem p1289677 : Nat.Prime 1289677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (107473, 1)]) (.cons p2 (.cons p3 (.cons p107473 .nil))) (by decide +kernel)
private theorem p6538662391 : Nat.Prime 6538662391 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 2), (1289677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1289677 .nil))))) (by decide +kernel)
private theorem p971281 : Nat.Prime 971281 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p71 .nil))))) (by decide +kernel)
private theorem p6538663693 : Nat.Prime 6538663693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (17, 1), (971281, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p971281 .nil))))) (by decide +kernel)
private theorem row20214 : Covered 20214 20215 :=
  one (certified_pair (j:=20214) (d:=651) p6538662391 p6538663693 (by decide +kernel))
private theorem p46411 : Nat.Prime 46411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p130786199 : Nat.Prime 130786199 :=
  certified_prime (a:=11) (f:=[(2, 1), (1409, 1), (46411, 1)]) (.cons p2 (.cons p1409 (.cons p46411 .nil))) (by decide +kernel)
private theorem p6539309951 : Nat.Prime 6539309951 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (5, 2), (130786199, 1)]) (.cons p2 (.cons p5 (.cons p130786199 .nil))) (by decide +kernel)
private theorem p40433 : Nat.Prime 40433 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (19, 2)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p6539309957 : Nat.Prime 6539309957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (40433, 2)]) (.cons p2 (.cons p40433 .nil)) (by decide +kernel)
private theorem row20215 : Covered 20215 20216 :=
  one (certified_pair (j:=20215) (d:=3) p6539309951 p6539309957 (by decide +kernel))
private theorem p6539956859 : Nat.Prime 6539956859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (643, 1), (659, 1), (7717, 1)]) (.cons p2 (.cons p643 (.cons p659 (.cons p7717 .nil)))) (by decide +kernel)
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p12433 : Nat.Prime 12433 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p817494617 : Nat.Prime 817494617 :=
  certified_prime (a:=3) (f:=[(2, 3), (8219, 1), (12433, 1)]) (.cons p2 (.cons p8219 (.cons p12433 .nil))) (by decide +kernel)
private theorem p6539956937 : Nat.Prime 6539956937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (817494617, 1)]) (.cons p2 (.cons p817494617 .nil)) (by decide +kernel)
private theorem row20216 : Covered 20216 20217 :=
  one (certified_pair (j:=20216) (d:=39) p6539956859 p6539956937 (by decide +kernel))
private theorem p6540603229 : Nat.Prime 6540603229 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 4), (41, 1), (647, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p647 (.cons p761 .nil))))) (by decide +kernel)
private theorem p30559 : Nat.Prime 30559 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p463 .nil)))) (by decide +kernel)
private theorem p11123477 : Nat.Prime 11123477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (30559, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p30559 .nil)))) (by decide +kernel)
private theorem p155728679 : Nat.Prime 155728679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11123477, 1)]) (.cons p2 (.cons p7 (.cons p11123477 .nil))) (by decide +kernel)
private theorem p6540604519 : Nat.Prime 6540604519 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (155728679, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p155728679 .nil)))) (by decide +kernel)
private theorem row20217 : Covered 20217 20218 :=
  one (certified_pair (j:=20217) (d:=645) p6540603229 p6540604519 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4320509 : Nat.Prime 4320509 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (17707, 1)]) (.cons p2 (.cons p61 (.cons p17707 .nil))) (by decide +kernel)
private theorem p6541250627 : Nat.Prime 6541250627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (757, 1), (4320509, 1)]) (.cons p2 (.cons p757 (.cons p4320509 .nil))) (by decide +kernel)
private theorem p17981 : Nat.Prime 17981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p35963 : Nat.Prime 35963 :=
  certified_prime (a:=2) (f:=[(2, 1), (17981, 1)]) (.cons p2 (.cons p17981 .nil)) (by decide +kernel)
private theorem p503483 : Nat.Prime 503483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (35963, 1)]) (.cons p2 (.cons p7 (.cons p35963 .nil))) (by decide +kernel)
private theorem p6541251137 : Nat.Prime 6541251137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (7, 1), (29, 1), (503483, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p503483 .nil)))) (by decide +kernel)
private theorem row20218 : Covered 20218 20219 :=
  one (certified_pair (j:=20218) (d:=255) p6541250627 p6541251137 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p1803169 : Nat.Prime 1803169 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 3), (2087, 1)]) (.cons p2 (.cons p3 (.cons p2087 .nil))) (by decide +kernel)
private theorem p6541897133 : Nat.Prime 6541897133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (907, 1), (1803169, 1)]) (.cons p2 (.cons p907 (.cons p1803169 .nil))) (by decide +kernel)
private theorem p908597 : Nat.Prime 908597 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (101, 1), (173, 1)]) (.cons p2 (.cons p13 (.cons p101 (.cons p173 .nil)))) (by decide +kernel)
private theorem p21806329 : Nat.Prime 21806329 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (908597, 1)]) (.cons p2 (.cons p3 (.cons p908597 .nil))) (by decide +kernel)
private theorem p654189871 : Nat.Prime 654189871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (21806329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21806329 .nil)))) (by decide +kernel)
private theorem p6541898711 : Nat.Prime 6541898711 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (654189871, 1)]) (.cons p2 (.cons p5 (.cons p654189871 .nil))) (by decide +kernel)
private theorem row20219 : Covered 20219 20220 :=
  one (certified_pair (j:=20219) (d:=789) p6541897133 p6541898711 (by decide +kernel))
private theorem p406117 : Nat.Prime 406117 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (29, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p389 .nil)))) (by decide +kernel)
private theorem p6542544871 : Nat.Prime 6542544871 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (179, 1), (406117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p406117 .nil))))) (by decide +kernel)
private theorem p437219 : Nat.Prime 437219 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (3079, 1)]) (.cons p2 (.cons p71 (.cons p3079 .nil))) (by decide +kernel)
private theorem p6542545117 : Nat.Prime 6542545117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (43, 1), (437219, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p43 (.cons p437219 .nil))))) (by decide +kernel)
private theorem row20220 : Covered 20220 20221 :=
  one (certified_pair (j:=20220) (d:=123) p6542544871 p6542545117 (by decide +kernel))
private theorem p6543191933 : Nat.Prime 6543191933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 2), (463, 1), (4201, 1)]) (.cons p2 (.cons p29 (.cons p463 (.cons p4201 .nil)))) (by decide +kernel)
private theorem p48829793 : Nat.Prime 48829793 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 2), (12611, 1)]) (.cons p2 (.cons p11 (.cons p12611 .nil))) (by decide +kernel)
private theorem p6543192263 : Nat.Prime 6543192263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (67, 1), (48829793, 1)]) (.cons p2 (.cons p67 (.cons p48829793 .nil))) (by decide +kernel)
private theorem row20221 : Covered 20221 20222 :=
  one (certified_pair (j:=20221) (d:=165) p6543191933 p6543192263 (by decide +kernel))
private theorem p6543839207 : Nat.Prime 6543839207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (463, 1), (593, 1), (701, 1)]) (.cons p2 (.cons p17 (.cons p463 (.cons p593 (.cons p701 .nil))))) (by decide +kernel)
private theorem p6543839261 : Nat.Prime 6543839261 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (103, 1), (241, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 (.cons p241 (.cons p269 .nil)))))) (by decide +kernel)
private theorem row20222 : Covered 20222 20223 :=
  one (certified_pair (j:=20222) (d:=27) p6543839207 p6543839261 (by decide +kernel))
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p43777 : Nat.Prime 43777 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p6544486393 : Nat.Prime 6544486393 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (6229, 1), (43777, 1)]) (.cons p2 (.cons p3 (.cons p6229 (.cons p43777 .nil)))) (by decide +kernel)
private theorem p2833111 : Nat.Prime 2833111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1499 .nil))))) (by decide +kernel)
private theorem p6544486411 : Nat.Prime 6544486411 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (2833111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p2833111 .nil)))))) (by decide +kernel)
private theorem row20223 : Covered 20223 20224 :=
  one (certified_pair (j:=20223) (d:=9) p6544486393 p6544486411 (by decide +kernel))
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3677041 : Nat.Prime 3677041 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 2), (5, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5107 .nil)))) (by decide +kernel)
private theorem p6545132981 : Nat.Prime 6545132981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (89, 1), (3677041, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p3677041 .nil)))) (by decide +kernel)
private theorem p6545134223 : Nat.Prime 6545134223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (761, 1), (12611, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p761 (.cons p12611 .nil))))) (by decide +kernel)
private theorem row20224 : Covered 20224 20225 :=
  one (certified_pair (j:=20224) (d:=621) p6545132981 p6545134223 (by decide +kernel))
private theorem p160751 : Nat.Prime 160751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 3), (643, 1)]) (.cons p2 (.cons p5 (.cons p643 .nil))) (by decide +kernel)
private theorem p818222591 : Nat.Prime 818222591 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (509, 1), (160751, 1)]) (.cons p2 (.cons p5 (.cons p509 (.cons p160751 .nil)))) (by decide +kernel)
private theorem p6545780729 : Nat.Prime 6545780729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (818222591, 1)]) (.cons p2 (.cons p818222591 .nil)) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p14783 : Nat.Prime 14783 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (389, 1)]) (.cons p2 (.cons p19 (.cons p389 .nil))) (by decide +kernel)
private theorem p29567 : Nat.Prime 29567 :=
  certified_prime (a:=5) (f:=[(2, 1), (14783, 1)]) (.cons p2 (.cons p14783 .nil)) (by decide +kernel)
private theorem p3370639 : Nat.Prime 3370639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (29567, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29567 .nil)))) (by decide +kernel)
private theorem p6545780939 : Nat.Prime 6545780939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (971, 1), (3370639, 1)]) (.cons p2 (.cons p971 (.cons p3370639 .nil))) (by decide +kernel)
private theorem row20225 : Covered 20225 20226 :=
  one (certified_pair (j:=20225) (d:=105) p6545780729 p6545780939 (by decide +kernel))
private theorem p68191951 : Nat.Prime 68191951 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (19, 1), (71, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p71 (.cons p337 .nil)))))) (by decide +kernel)
private theorem p6546427297 : Nat.Prime 6546427297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (68191951, 1)]) (.cons p2 (.cons p3 (.cons p68191951 .nil))) (by decide +kernel)
private theorem p276011 : Nat.Prime 276011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (3943, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3943 .nil)))) (by decide +kernel)
private theorem p6546428899 : Nat.Prime 6546428899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (67, 1), (276011, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p67 (.cons p276011 .nil))))) (by decide +kernel)
private theorem row20226 : Covered 20226 20227 :=
  one (certified_pair (j:=20226) (d:=801) p6546427297 p6546428899 (by decide +kernel))
private theorem p8693 : Nat.Prime 8693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1)]) (.cons p2 (.cons p41 (.cons p53 .nil))) (by decide +kernel)
private theorem p17387 : Nat.Prime 17387 :=
  certified_prime (a:=2) (f:=[(2, 1), (8693, 1)]) (.cons p2 (.cons p8693 .nil)) (by decide +kernel)
private theorem p6547074851 : Nat.Prime 6547074851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (443, 1), (17387, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p443 (.cons p17387 .nil))))) (by decide +kernel)
private theorem p6547075937 : Nat.Prime 6547075937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (19, 1), (47, 1), (197, 1), (1163, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p197 (.cons p1163 .nil))))) (by decide +kernel)
private theorem row20227 : Covered 20227 20228 :=
  one (certified_pair (j:=20227) (d:=543) p6547074851 p6547075937 (by decide +kernel))
private theorem p3273861263 : Nat.Prime 3273861263 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (71, 1), (89, 1), (1609, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p71 (.cons p89 (.cons p1609 .nil)))))) (by decide +kernel)
private theorem p6547722527 : Nat.Prime 6547722527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3273861263, 1)]) (.cons p2 (.cons p3273861263 .nil)) (by decide +kernel)
private theorem p38974541 : Nat.Prime 38974541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (17, 2), (613, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p613 .nil))))) (by decide +kernel)
private theorem p233847247 : Nat.Prime 233847247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (38974541, 1)]) (.cons p2 (.cons p3 (.cons p38974541 .nil))) (by decide +kernel)
private theorem p6547722917 : Nat.Prime 6547722917 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (7, 1), (233847247, 1)]) (.cons p2 (.cons p7 (.cons p233847247 .nil))) (by decide +kernel)
private theorem row20228 : Covered 20228 20229 :=
  one (certified_pair (j:=20228) (d:=195) p6547722527 p6547722917 (by decide +kernel))
private theorem p115933 : Nat.Prime 115933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (9661, 1)]) (.cons p2 (.cons p3 (.cons p9661 .nil))) (by decide +kernel)
private theorem p695599 : Nat.Prime 695599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (115933, 1)]) (.cons p2 (.cons p3 (.cons p115933 .nil))) (by decide +kernel)
private theorem p6548368987 : Nat.Prime 6548368987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (523, 1), (695599, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p695599 .nil)))) (by decide +kernel)
private theorem p1962941 : Nat.Prime 1962941 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (2003, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2003 .nil)))) (by decide +kernel)
private theorem p6548371177 : Nat.Prime 6548371177 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 1), (139, 1), (1962941, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p1962941 .nil)))) (by decide +kernel)
private theorem row20229 : Covered 20229 20230 :=
  one (certified_pair (j:=20229) (d:=1095) p6548368987 p6548371177 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p6549017399 : Nat.Prime 6549017399 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (53, 1), (463, 1), (1733, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 (.cons p463 (.cons p1733 .nil)))))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p61417 : Nat.Prime 61417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p1637254387 : Nat.Prime 1637254387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1481, 1), (61417, 1)]) (.cons p2 (.cons p3 (.cons p1481 (.cons p61417 .nil)))) (by decide +kernel)
private theorem p6549017549 : Nat.Prime 6549017549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1637254387, 1)]) (.cons p2 (.cons p1637254387 .nil)) (by decide +kernel)
private theorem row20230 : Covered 20230 20231 :=
  one (certified_pair (j:=20230) (d:=75) p6549017399 p6549017549 (by decide +kernel))
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p8467 : Nat.Prime 8467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p62977547 : Nat.Prime 62977547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3719, 1), (8467, 1)]) (.cons p2 (.cons p3719 (.cons p8467 .nil))) (by decide +kernel)
private theorem p6549664889 : Nat.Prime 6549664889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (62977547, 1)]) (.cons p2 (.cons p13 (.cons p62977547 .nil))) (by decide +kernel)
private theorem p4705219 : Nat.Prime 4705219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (107, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p349 .nil))))) (by decide +kernel)
private theorem p112925257 : Nat.Prime 112925257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4705219, 1)]) (.cons p2 (.cons p3 (.cons p4705219 .nil))) (by decide +kernel)
private theorem p6549664907 : Nat.Prime 6549664907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (112925257, 1)]) (.cons p2 (.cons p29 (.cons p112925257 .nil))) (by decide +kernel)
private theorem row20231 : Covered 20231 20232 :=
  one (certified_pair (j:=20231) (d:=9) p6549664889 p6549664907 (by decide +kernel))
private theorem p1176421 : Nat.Prime 1176421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2801 .nil))))) (by decide +kernel)
private theorem p6550312129 : Nat.Prime 6550312129 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 6), (3, 1), (29, 1), (1176421, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1176421 .nil)))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p6599 : Nat.Prime 6599 :=
  certified_prime (a:=13) (f:=[(2, 1), (3299, 1)]) (.cons p2 (.cons p3299 .nil)) (by decide +kernel)
private theorem p165437 : Nat.Prime 165437 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (701, 1)]) (.cons p2 (.cons p59 (.cons p701 .nil))) (by decide +kernel)
private theorem p6550312579 : Nat.Prime 6550312579 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (6599, 1), (165437, 1)]) (.cons p2 (.cons p3 (.cons p6599 (.cons p165437 .nil)))) (by decide +kernel)
private theorem row20232 : Covered 20232 20233 :=
  one (certified_pair (j:=20232) (d:=225) p6550312129 p6550312579 (by decide +kernel))
private theorem p6353 : Nat.Prime 6353 :=
  certified_prime (a:=3) (f:=[(2, 4), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p125979991 : Nat.Prime 125979991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (661, 1), (6353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p661 (.cons p6353 .nil))))) (by decide +kernel)
private theorem p6550959533 : Nat.Prime 6550959533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (125979991, 1)]) (.cons p2 (.cons p13 (.cons p125979991 .nil))) (by decide +kernel)
private theorem p103409 : Nat.Prime 103409 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (281, 1)]) (.cons p2 (.cons p23 (.cons p281 .nil))) (by decide +kernel)
private theorem p6550960151 : Nat.Prime 6550960151 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (181, 1), (103409, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 (.cons p103409 .nil))))) (by decide +kernel)
private theorem row20233 : Covered 20233 20234 :=
  one (certified_pair (j:=20233) (d:=309) p6550959533 p6550960151 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1904537 : Nat.Prime 1904537 :=
  certified_prime (a:=3) (f:=[(2, 3), (317, 1), (751, 1)]) (.cons p2 (.cons p317 (.cons p751 .nil))) (by decide +kernel)
private theorem p6551607281 : Nat.Prime 6551607281 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (43, 1), (1904537, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1904537 .nil)))) (by decide +kernel)
private theorem p419921 : Nat.Prime 419921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (29, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p181 .nil)))) (by decide +kernel)
private theorem p6551607443 : Nat.Prime 6551607443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (269, 1), (419921, 1)]) (.cons p2 (.cons p29 (.cons p269 (.cons p419921 .nil)))) (by decide +kernel)
private theorem row20234 : Covered 20234 20235 :=
  one (certified_pair (j:=20234) (d:=81) p6551607281 p6551607443 (by decide +kernel))
private theorem p6552254431 : Nat.Prime 6552254431 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 5), (5, 1), (43, 1), (73, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p73 (.cons p859 .nil)))))) (by decide +kernel)
private theorem p18523 : Nat.Prime 18523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1889347 : Nat.Prime 1889347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (18523, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p18523 .nil)))) (by decide +kernel)
private theorem p6552255397 : Nat.Prime 6552255397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 2), (1889347, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1889347 .nil)))) (by decide +kernel)
private theorem row20235 : Covered 20235 20236 :=
  one (certified_pair (j:=20235) (d:=483) p6552254431 p6552255397 (by decide +kernel))
private theorem p26861 : Nat.Prime 26861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p6552902117 : Nat.Prime 6552902117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (71, 1), (859, 1), (26861, 1)]) (.cons p2 (.cons p71 (.cons p859 (.cons p26861 .nil)))) (by decide +kernel)
private theorem p462841 : Nat.Prime 462841 :=
  certified_prime (a:=39) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p6552902879 : Nat.Prime 6552902879 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (7079, 1), (462841, 1)]) (.cons p2 (.cons p7079 (.cons p462841 .nil))) (by decide +kernel)
private theorem row20236 : Covered 20236 20237 :=
  one (certified_pair (j:=20236) (d:=381) p6552902117 p6552902879 (by decide +kernel))
private theorem p35617 : Nat.Prime 35617 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p356171 : Nat.Prime 356171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (35617, 1)]) (.cons p2 (.cons p5 (.cons p35617 .nil))) (by decide +kernel)
private theorem p327677321 : Nat.Prime 327677321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (23, 1), (356171, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p356171 .nil)))) (by decide +kernel)
private theorem p6553546421 : Nat.Prime 6553546421 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (327677321, 1)]) (.cons p2 (.cons p5 (.cons p327677321 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4912709 : Nat.Prime 4912709 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (67, 1), (797, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p797 .nil)))) (by decide +kernel)
private theorem p6553553807 : Nat.Prime 6553553807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (29, 1), (4912709, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p4912709 .nil)))) (by decide +kernel)
private theorem row20237 : Covered 20237 20238 :=
  one (certified_pair (j:=20237) (d:=3693) p6553546421 p6553553807 (by decide +kernel))
private theorem p37057 : Nat.Prime 37057 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p6554197477 : Nat.Prime 6554197477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (17, 3), (37057, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37057 .nil)))) (by decide +kernel)
private theorem p820711 : Nat.Prime 820711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p829 .nil))))) (by decide +kernel)
private theorem p6554198047 : Nat.Prime 6554198047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 3), (820711, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p820711 .nil)))) (by decide +kernel)
private theorem row20238 : Covered 20238 20239 :=
  one (certified_pair (j:=20238) (d:=285) p6554197477 p6554198047 (by decide +kernel))
private theorem p2699689 : Nat.Prime 2699689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (197, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p571 .nil)))) (by decide +kernel)
private theorem p6554844893 : Nat.Prime 6554844893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (607, 1), (2699689, 1)]) (.cons p2 (.cons p607 (.cons p2699689 .nil))) (by decide +kernel)
private theorem p137303 : Nat.Prime 137303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (79, 2)]) (.cons p2 (.cons p11 (.cons p79 .nil))) (by decide +kernel)
private theorem p8512787 : Nat.Prime 8512787 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (137303, 1)]) (.cons p2 (.cons p31 (.cons p137303 .nil))) (by decide +kernel)
private theorem p6554845991 : Nat.Prime 6554845991 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (8512787, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p8512787 .nil))))) (by decide +kernel)
private theorem row20239 : Covered 20239 20240 :=
  one (certified_pair (j:=20239) (d:=549) p6554844893 p6554845991 (by decide +kernel))
private theorem p24077 : Nat.Prime 24077 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (463, 1)]) (.cons p2 (.cons p13 (.cons p463 .nil))) (by decide +kernel)
private theorem p3277746473 : Nat.Prime 3277746473 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1), (17, 1), (24077, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p17 (.cons p24077 .nil)))))) (by decide +kernel)
private theorem p6555492947 : Nat.Prime 6555492947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3277746473, 1)]) (.cons p2 (.cons p3277746473 .nil)) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p6555493361 : Nat.Prime 6555493361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (1597, 1), (3947, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1597 (.cons p3947 .nil))))) (by decide +kernel)
private theorem row20240 : Covered 20240 20241 :=
  one (certified_pair (j:=20240) (d:=207) p6555492947 p6555493361 (by decide +kernel))
private theorem p140557 : Nat.Prime 140557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p6556140709 : Nat.Prime 6556140709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (23, 1), (140557, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p140557 .nil))))) (by decide +kernel)
private theorem p30593 : Nat.Prime 30593 :=
  certified_prime (a:=3) (f:=[(2, 7), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p6556141087 : Nat.Prime 6556141087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (191, 1), (30593, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p191 (.cons p30593 .nil)))))) (by decide +kernel)
private theorem row20241 : Covered 20241 20242 :=
  one (certified_pair (j:=20241) (d:=189) p6556140709 p6556141087 (by decide +kernel))
private theorem p655678867 : Nat.Prime 655678867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (2131, 1), (2699, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2131 (.cons p2699 .nil))))) (by decide +kernel)
private theorem p6556788671 : Nat.Prime 6556788671 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (655678867, 1)]) (.cons p2 (.cons p5 (.cons p655678867 .nil))) (by decide +kernel)
private theorem p40487 : Nat.Prime 40487 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (653, 1)]) (.cons p2 (.cons p31 (.cons p653 .nil))) (by decide +kernel)
private theorem p6556788677 : Nat.Prime 6556788677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (40487, 2)]) (.cons p2 (.cons p40487 .nil)) (by decide +kernel)
private theorem row20242 : Covered 20242 20243 :=
  one (certified_pair (j:=20242) (d:=3) p6556788671 p6556788677 (by decide +kernel))
private theorem p8364077 : Nat.Prime 8364077 :=
  certified_prime (a:=11) (f:=[(2, 2), (7, 1), (59, 1), (61, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p61 (.cons p83 .nil))))) (by decide +kernel)
private theorem p468388313 : Nat.Prime 468388313 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (8364077, 1)]) (.cons p2 (.cons p7 (.cons p8364077 .nil))) (by decide +kernel)
private theorem p6557436383 : Nat.Prime 6557436383 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (468388313, 1)]) (.cons p2 (.cons p7 (.cons p468388313 .nil))) (by decide +kernel)
private theorem p3950263 : Nat.Prime 3950263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (191, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p383 .nil)))) (by decide +kernel)
private theorem p6557436581 : Nat.Prime 6557436581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (83, 1), (3950263, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p3950263 .nil)))) (by decide +kernel)
private theorem row20243 : Covered 20243 20244 :=
  one (certified_pair (j:=20243) (d:=99) p6557436383 p6557436581 (by decide +kernel))
private theorem p950447 : Nat.Prime 950447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (2341, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p2341 .nil)))) (by decide +kernel)
private theorem p6558084301 : Nat.Prime 6558084301 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 1), (5, 2), (23, 1), (950447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p950447 .nil))))) (by decide +kernel)
private theorem p14713 : Nat.Prime 14713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p613 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p24763 : Nat.Prime 24763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p4127 .nil))) (by decide +kernel)
private theorem p6558084343 : Nat.Prime 6558084343 :=
  certified_prime_with_fuel (fuel:=33) (a:=21) (f:=[(2, 1), (3, 2), (14713, 1), (24763, 1)]) (.cons p2 (.cons p3 (.cons p14713 (.cons p24763 .nil)))) (by decide +kernel)
private theorem row20244 : Covered 20244 20245 :=
  one (certified_pair (j:=20244) (d:=21) p6558084301 p6558084343 (by decide +kernel))
private theorem p6558731981 : Nat.Prime 6558731981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1), (53, 1), (14159, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p53 (.cons p14159 .nil)))))) (by decide +kernel)
private theorem p19441 : Nat.Prime 19441 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6558732407 : Nat.Prime 6558732407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (47, 1), (97, 1), (19441, 1)]) (.cons p2 (.cons p37 (.cons p47 (.cons p97 (.cons p19441 .nil))))) (by decide +kernel)
private theorem row20245 : Covered 20245 20246 :=
  one (certified_pair (j:=20245) (d:=213) p6558731981 p6558732407 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4420067 : Nat.Prime 4420067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1), (1321, 1)]) (.cons p2 (.cons p7 (.cons p239 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p6559379429 : Nat.Prime 6559379429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (53, 1), (4420067, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p4420067 .nil)))) (by decide +kernel)
private theorem p3279690383 : Nat.Prime 3279690383 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (101, 1), (727, 1), (971, 1)]) (.cons p2 (.cons p23 (.cons p101 (.cons p727 (.cons p971 .nil))))) (by decide +kernel)
private theorem p6559380767 : Nat.Prime 6559380767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3279690383, 1)]) (.cons p2 (.cons p3279690383 .nil)) (by decide +kernel)
private theorem row20246 : Covered 20246 20247 :=
  one (certified_pair (j:=20246) (d:=669) p6559379429 p6559380767 (by decide +kernel))
private theorem p436811 : Nat.Prime 436811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 2), (19, 2)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6560027599 : Nat.Prime 6560027599 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (2503, 1), (436811, 1)]) (.cons p2 (.cons p3 (.cons p2503 (.cons p436811 .nil)))) (by decide +kernel)
private theorem p9391 : Nat.Prime 9391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p3718837 : Nat.Prime 3718837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (9391, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9391 .nil)))) (by decide +kernel)
private theorem p6560028469 : Nat.Prime 6560028469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (3718837, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3718837 .nil)))) (by decide +kernel)
private theorem row20247 : Covered 20247 20248 :=
  one (certified_pair (j:=20247) (d:=435) p6560027599 p6560028469 (by decide +kernel))
private theorem p17539 : Nat.Prime 17539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p79 .nil)))) (by decide +kernel)
private theorem p175391 : Nat.Prime 175391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17539, 1)]) (.cons p2 (.cons p5 (.cons p17539 .nil))) (by decide +kernel)
private theorem p6560675747 : Nat.Prime 6560675747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (317, 1), (175391, 1)]) (.cons p2 (.cons p59 (.cons p317 (.cons p175391 .nil)))) (by decide +kernel)
private theorem p98473 : Nat.Prime 98473 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p373 .nil)))) (by decide +kernel)
private theorem p590839 : Nat.Prime 590839 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (98473, 1)]) (.cons p2 (.cons p3 (.cons p98473 .nil))) (by decide +kernel)
private theorem p6560676257 : Nat.Prime 6560676257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (347, 1), (590839, 1)]) (.cons p2 (.cons p347 (.cons p590839 .nil))) (by decide +kernel)
private theorem row20248 : Covered 20248 20249 :=
  one (certified_pair (j:=20248) (d:=255) p6560675747 p6560676257 (by decide +kernel))
private theorem p797051 : Nat.Prime 797051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (19, 1), (839, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p839 .nil)))) (by decide +kernel)
private theorem p1640330959 : Nat.Prime 1640330959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 3), (797051, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p797051 .nil)))) (by decide +kernel)
private theorem p6561323837 : Nat.Prime 6561323837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1640330959, 1)]) (.cons p2 (.cons p1640330959 .nil)) (by decide +kernel)
private theorem p18121 : Nat.Prime 18121 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p3280662083 : Nat.Prime 3280662083 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (691, 1), (18121, 1)]) (.cons p2 (.cons p131 (.cons p691 (.cons p18121 .nil)))) (by decide +kernel)
private theorem p6561324167 : Nat.Prime 6561324167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3280662083, 1)]) (.cons p2 (.cons p3280662083 .nil)) (by decide +kernel)
private theorem row20249 : Covered 20249 20250 :=
  one (certified_pair (j:=20249) (d:=165) p6561323837 p6561324167 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p378823 : Nat.Prime 378823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (3323, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3323 .nil)))) (by decide +kernel)
private theorem p6561972007 : Nat.Prime 6561972007 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (2887, 1), (378823, 1)]) (.cons p2 (.cons p3 (.cons p2887 (.cons p378823 .nil)))) (by decide +kernel)
private theorem p15623743 : Nat.Prime 15623743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1163, 1), (2239, 1)]) (.cons p2 (.cons p3 (.cons p1163 (.cons p2239 .nil)))) (by decide +kernel)
private theorem p6561972061 : Nat.Prime 6561972061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (15623743, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p15623743 .nil))))) (by decide +kernel)
private theorem row20250 : Covered 20250 20251 :=
  one (certified_pair (j:=20250) (d:=27) p6561972007 p6561972061 (by decide +kernel))
private theorem p37831 : Nat.Prime 37831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p97 .nil))))) (by decide +kernel)
private theorem p21034037 : Nat.Prime 21034037 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (37831, 1)]) (.cons p2 (.cons p139 (.cons p37831 .nil))) (by decide +kernel)
private theorem p126204223 : Nat.Prime 126204223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (21034037, 1)]) (.cons p2 (.cons p3 (.cons p21034037 .nil))) (by decide +kernel)
private theorem p6562619597 : Nat.Prime 6562619597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (126204223, 1)]) (.cons p2 (.cons p13 (.cons p126204223 .nil))) (by decide +kernel)
private theorem p113148631 : Nat.Prime 113148631 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (131, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 (.cons p457 .nil)))))) (by decide +kernel)
private theorem p6562620599 : Nat.Prime 6562620599 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (29, 1), (113148631, 1)]) (.cons p2 (.cons p29 (.cons p113148631 .nil))) (by decide +kernel)
private theorem row20251 : Covered 20251 20252 :=
  one (certified_pair (j:=20251) (d:=501) p6562619597 p6562620599 (by decide +kernel))
private theorem p656326777 : Nat.Prime 656326777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (197, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 (.cons p2833 .nil))))) (by decide +kernel)
private theorem p6563267771 : Nat.Prime 6563267771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (656326777, 1)]) (.cons p2 (.cons p5 (.cons p656326777 .nil))) (by decide +kernel)
private theorem p9907 : Nat.Prime 9907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p82811 : Nat.Prime 82811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (13, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6563268617 : Nat.Prime 6563268617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (9907, 1), (82811, 1)]) (.cons p2 (.cons p9907 (.cons p82811 .nil))) (by decide +kernel)
private theorem row20252 : Covered 20252 20253 :=
  one (certified_pair (j:=20252) (d:=423) p6563267771 p6563268617 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p2170607 : Nat.Prime 2170607 :=
  certified_prime (a:=5) (f:=[(2, 1), (617, 1), (1759, 1)]) (.cons p2 (.cons p617 (.cons p1759 .nil))) (by decide +kernel)
private theorem p78141853 : Nat.Prime 78141853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (2170607, 1)]) (.cons p2 (.cons p3 (.cons p2170607 .nil))) (by decide +kernel)
private theorem p6563915653 : Nat.Prime 6563915653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (78141853, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p78141853 .nil)))) (by decide +kernel)
private theorem p30631 : Nat.Prime 30631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p6563916991 : Nat.Prime 6563916991 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (2381, 1), (30631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2381 (.cons p30631 .nil))))) (by decide +kernel)
private theorem row20253 : Covered 20253 20254 :=
  one (certified_pair (j:=20253) (d:=669) p6563915653 p6563916991 (by decide +kernel))
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p988937 : Nat.Prime 988937 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (37, 1), (257, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p257 .nil)))) (by decide +kernel)
private theorem p6564563807 : Nat.Prime 6564563807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3319, 1), (988937, 1)]) (.cons p2 (.cons p3319 (.cons p988937 .nil))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p26597 : Nat.Prime 26597 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (109, 1)]) (.cons p2 (.cons p61 (.cons p109 .nil))) (by decide +kernel)
private theorem p1641141289 : Nat.Prime 1641141289 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (857, 1), (26597, 1)]) (.cons p2 (.cons p3 (.cons p857 (.cons p26597 .nil)))) (by decide +kernel)
private theorem p6564565157 : Nat.Prime 6564565157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1641141289, 1)]) (.cons p2 (.cons p1641141289 .nil)) (by decide +kernel)
private theorem row20254 : Covered 20254 20255 :=
  one (certified_pair (j:=20254) (d:=675) p6564563807 p6564565157 (by decide +kernel))
private theorem p84299 : Nat.Prime 84299 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (373, 1)]) (.cons p2 (.cons p113 (.cons p373 .nil))) (by decide +kernel)
private theorem p1011589 : Nat.Prime 1011589 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (84299, 1)]) (.cons p2 (.cons p3 (.cons p84299 .nil))) (by decide +kernel)
private theorem p6565212611 : Nat.Prime 6565212611 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (59, 1), (1011589, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 (.cons p1011589 .nil))))) (by decide +kernel)
private theorem p143873 : Nat.Prime 143873 :=
  certified_prime (a:=3) (f:=[(2, 9), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p6565212737 : Nat.Prime 6565212737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (23, 1), (31, 1), (143873, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p143873 .nil)))) (by decide +kernel)
private theorem row20255 : Covered 20255 20256 :=
  one (certified_pair (j:=20255) (d:=63) p6565212611 p6565212737 (by decide +kernel))
private theorem p85147 : Nat.Prime 85147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p617 .nil)))) (by decide +kernel)
private theorem p1532647 : Nat.Prime 1532647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (85147, 1)]) (.cons p2 (.cons p3 (.cons p85147 .nil))) (by decide +kernel)
private theorem p364769987 : Nat.Prime 364769987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (1532647, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1532647 .nil)))) (by decide +kernel)
private theorem p6565859767 : Nat.Prime 6565859767 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (364769987, 1)]) (.cons p2 (.cons p3 (.cons p364769987 .nil))) (by decide +kernel)
private theorem p241463 : Nat.Prime 241463 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (37, 1), (251, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p251 .nil)))) (by decide +kernel)
private theorem p49741379 : Nat.Prime 49741379 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (241463, 1)]) (.cons p2 (.cons p103 (.cons p241463 .nil))) (by decide +kernel)
private theorem p6565862029 : Nat.Prime 6565862029 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (49741379, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p49741379 .nil)))) (by decide +kernel)
private theorem row20256 : Covered 20256 20257 :=
  one (certified_pair (j:=20256) (d:=1131) p6565859767 p6565862029 (by decide +kernel))
private theorem p13577 : Nat.Prime 13577 :=
  certified_prime (a:=3) (f:=[(2, 3), (1697, 1)]) (.cons p2 (.cons p1697 .nil)) (by decide +kernel)
private theorem p325849 : Nat.Prime 325849 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13577, 1)]) (.cons p2 (.cons p3 (.cons p13577 .nil))) (by decide +kernel)
private theorem p6566509049 : Nat.Prime 6566509049 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (229, 1), (325849, 1)]) (.cons p2 (.cons p11 (.cons p229 (.cons p325849 .nil)))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p820813657 : Nat.Prime 820813657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (1361, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1361 (.cons p1933 .nil))))) (by decide +kernel)
private theorem p3283254629 : Nat.Prime 3283254629 :=
  certified_prime (a:=2) (f:=[(2, 2), (820813657, 1)]) (.cons p2 (.cons p820813657 .nil)) (by decide +kernel)
private theorem p6566509259 : Nat.Prime 6566509259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3283254629, 1)]) (.cons p2 (.cons p3283254629 .nil)) (by decide +kernel)
private theorem row20257 : Covered 20257 20258 :=
  one (certified_pair (j:=20257) (d:=105) p6566509049 p6566509259 (by decide +kernel))
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6567157361 : Nat.Prime 6567157361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (101, 1), (373, 1), (2179, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p373 (.cons p2179 .nil))))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6567157523 : Nat.Prime 6567157523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (347, 1), (937, 1), (10099, 1)]) (.cons p2 (.cons p347 (.cons p937 (.cons p10099 .nil)))) (by decide +kernel)
private theorem row20258 : Covered 20258 20259 :=
  one (certified_pair (j:=20258) (d:=81) p6567157361 p6567157523 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p599143 : Nat.Prime 599143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (61, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1637 .nil)))) (by decide +kernel)
private theorem p6567805567 : Nat.Prime 6567805567 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (29, 1), (599143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p599143 .nil))))) (by decide +kernel)
private theorem p275449 : Nat.Prime 275449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p499 .nil)))) (by decide +kernel)
private theorem p6567805957 : Nat.Prime 6567805957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1987, 1), (275449, 1)]) (.cons p2 (.cons p3 (.cons p1987 (.cons p275449 .nil)))) (by decide +kernel)
private theorem row20259 : Covered 20259 20260 :=
  one (certified_pair (j:=20259) (d:=195) p6567805567 p6567805957 (by decide +kernel))
private theorem p97397 : Nat.Prime 97397 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1873, 1)]) (.cons p2 (.cons p13 (.cons p1873 .nil))) (by decide +kernel)
private theorem p164211343 : Nat.Prime 164211343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (281, 1), (97397, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p97397 .nil)))) (by decide +kernel)
private theorem p6568453721 : Nat.Prime 6568453721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (164211343, 1)]) (.cons p2 (.cons p5 (.cons p164211343 .nil))) (by decide +kernel)
private theorem p171053 : Nat.Prime 171053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p149 .nil)))) (by decide +kernel)
private theorem p342107 : Nat.Prime 342107 :=
  certified_prime (a:=2) (f:=[(2, 1), (171053, 1)]) (.cons p2 (.cons p171053 .nil)) (by decide +kernel)
private theorem p68421401 : Nat.Prime 68421401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (342107, 1)]) (.cons p2 (.cons p5 (.cons p342107 .nil))) (by decide +kernel)
private theorem p821056813 : Nat.Prime 821056813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (68421401, 1)]) (.cons p2 (.cons p3 (.cons p68421401 .nil))) (by decide +kernel)
private theorem p3284227253 : Nat.Prime 3284227253 :=
  certified_prime (a:=2) (f:=[(2, 2), (821056813, 1)]) (.cons p2 (.cons p821056813 .nil)) (by decide +kernel)
private theorem p6568454507 : Nat.Prime 6568454507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3284227253, 1)]) (.cons p2 (.cons p3284227253 .nil)) (by decide +kernel)
private theorem row20260 : Covered 20260 20261 :=
  one (certified_pair (j:=20260) (d:=393) p6568453721 p6568454507 (by decide +kernel))
private theorem p6569102483 : Nat.Prime 6569102483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (97, 1), (103, 1), (521, 1), (631, 1)]) (.cons p2 (.cons p97 (.cons p103 (.cons p521 (.cons p631 .nil))))) (by decide +kernel)
private theorem p58652701 : Nat.Prime 58652701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (193, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p1013 .nil))))) (by decide +kernel)
private theorem p6569102513 : Nat.Prime 6569102513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (58652701, 1)]) (.cons p2 (.cons p7 (.cons p58652701 .nil))) (by decide +kernel)
private theorem row20261 : Covered 20261 20262 :=
  one (certified_pair (j:=20261) (d:=15) p6569102483 p6569102513 (by decide +kernel))
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p7817 : Nat.Prime 7817 :=
  certified_prime (a:=3) (f:=[(2, 3), (977, 1)]) (.cons p2 (.cons p977 .nil)) (by decide +kernel)
private theorem p6569750749 : Nat.Prime 6569750749 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (6367, 1), (7817, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6367 (.cons p7817 .nil))))) (by decide +kernel)
private theorem p460841 : Nat.Prime 460841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p281 .nil)))) (by decide +kernel)
private theorem p3686729 : Nat.Prime 3686729 :=
  certified_prime (a:=3) (f:=[(2, 3), (460841, 1)]) (.cons p2 (.cons p460841 .nil)) (by decide +kernel)
private theorem p6569751079 : Nat.Prime 6569751079 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (3686729, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3686729 .nil)))) (by decide +kernel)
private theorem row20262 : Covered 20262 20263 :=
  one (certified_pair (j:=20262) (d:=165) p6569750749 p6569751079 (by decide +kernel))
private theorem p6570398801 : Nat.Prime 6570398801 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 2), (7, 1), (443, 1), (5297, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p443 (.cons p5297 .nil))))) (by decide +kernel)
private theorem p11732857 : Nat.Prime 11732857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (149, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 (.cons p193 .nil))))) (by decide +kernel)
private theorem p3285199961 : Nat.Prime 3285199961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (11732857, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11732857 .nil)))) (by decide +kernel)
private theorem p6570399923 : Nat.Prime 6570399923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3285199961, 1)]) (.cons p2 (.cons p3285199961 .nil)) (by decide +kernel)
private theorem row20263 : Covered 20263 20264 :=
  one (certified_pair (j:=20263) (d:=561) p6570398801 p6570399923 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p140407 : Nat.Prime 140407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (3343, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3343 .nil)))) (by decide +kernel)
private theorem p50546521 : Nat.Prime 50546521 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 2), (5, 1), (140407, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p140407 .nil)))) (by decide +kernel)
private theorem p6571047731 : Nat.Prime 6571047731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (50546521, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p50546521 .nil)))) (by decide +kernel)
private theorem p10133 : Nat.Prime 10133 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (149, 1)]) (.cons p2 (.cons p17 (.cons p149 .nil))) (by decide +kernel)
private theorem p58670071 : Nat.Prime 58670071 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1), (10133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p10133 .nil))))) (by decide +kernel)
private theorem p6571047953 : Nat.Prime 6571047953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (58670071, 1)]) (.cons p2 (.cons p7 (.cons p58670071 .nil))) (by decide +kernel)
private theorem row20264 : Covered 20264 20265 :=
  one (certified_pair (j:=20264) (d:=111) p6571047731 p6571047953 (by decide +kernel))
private theorem p6571696099 : Nat.Prime 6571696099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (19, 1), (53, 1), (89, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p53 (.cons p89 (.cons p101 .nil))))))) (by decide +kernel)
private theorem p340573 : Nat.Prime 340573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (101, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p281 .nil)))) (by decide +kernel)
private theorem p6571696609 : Nat.Prime 6571696609 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 5), (3, 2), (67, 1), (340573, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p340573 .nil)))) (by decide +kernel)
private theorem row20265 : Covered 20265 20266 :=
  one (certified_pair (j:=20265) (d:=255) p6571696099 p6571696609 (by decide +kernel))
private theorem p6572344529 : Nat.Prime 6572344529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (397, 1), (853, 1), (1213, 1)]) (.cons p2 (.cons p397 (.cons p853 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p18899 : Nat.Prime 18899 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (859, 1)]) (.cons p2 (.cons p11 (.cons p859 .nil))) (by decide +kernel)
private theorem p226789 : Nat.Prime 226789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (18899, 1)]) (.cons p2 (.cons p3 (.cons p18899 .nil))) (by decide +kernel)
private theorem p142877071 : Nat.Prime 142877071 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (226789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p226789 .nil))))) (by decide +kernel)
private theorem p6572345267 : Nat.Prime 6572345267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (142877071, 1)]) (.cons p2 (.cons p23 (.cons p142877071 .nil))) (by decide +kernel)
private theorem row20266 : Covered 20266 20267 :=
  one (certified_pair (j:=20266) (d:=369) p6572344529 p6572345267 (by decide +kernel))
private theorem p6572993309 : Nat.Prime 6572993309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (107, 1), (1433, 1), (1531, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p1433 (.cons p1531 .nil))))) (by decide +kernel)
private theorem p607261 : Nat.Prime 607261 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p349 .nil))))) (by decide +kernel)
private theorem p13359743 : Nat.Prime 13359743 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (607261, 1)]) (.cons p2 (.cons p11 (.cons p607261 .nil))) (by decide +kernel)
private theorem p80158459 : Nat.Prime 80158459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13359743, 1)]) (.cons p2 (.cons p3 (.cons p13359743 .nil))) (by decide +kernel)
private theorem p6572993639 : Nat.Prime 6572993639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (41, 1), (80158459, 1)]) (.cons p2 (.cons p41 (.cons p80158459 .nil))) (by decide +kernel)
private theorem row20267 : Covered 20267 20268 :=
  one (certified_pair (j:=20267) (d:=165) p6572993309 p6572993639 (by decide +kernel))
private theorem p273901753 : Nat.Prime 273901753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (29, 1), (233, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p233 (.cons p563 .nil))))) (by decide +kernel)
private theorem p6573642073 : Nat.Prime 6573642073 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (273901753, 1)]) (.cons p2 (.cons p3 (.cons p273901753 .nil))) (by decide +kernel)
private theorem p29611 : Nat.Prime 29611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p109560701 : Nat.Prime 109560701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (37, 1), (29611, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p29611 .nil)))) (by decide +kernel)
private theorem p219121403 : Nat.Prime 219121403 :=
  certified_prime (a:=2) (f:=[(2, 1), (109560701, 1)]) (.cons p2 (.cons p109560701 .nil)) (by decide +kernel)
private theorem p6573642091 : Nat.Prime 6573642091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (219121403, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p219121403 .nil)))) (by decide +kernel)
private theorem row20268 : Covered 20268 20269 :=
  one (certified_pair (j:=20268) (d:=9) p6573642073 p6573642091 (by decide +kernel))
private theorem p4709377 : Nat.Prime 4709377 :=
  certified_prime (a:=5) (f:=[(2, 10), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p6574290293 : Nat.Prime 6574290293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (349, 1), (4709377, 1)]) (.cons p2 (.cons p349 (.cons p4709377 .nil))) (by decide +kernel)
private theorem p6299 : Nat.Prime 6299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p264559 : Nat.Prime 264559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (6299, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6299 .nil)))) (by decide +kernel)
private theorem p6574291151 : Nat.Prime 6574291151 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (71, 1), (264559, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p264559 .nil))))) (by decide +kernel)
private theorem row20269 : Covered 20269 20270 :=
  one (certified_pair (j:=20269) (d:=429) p6574290293 p6574291151 (by decide +kernel))
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p14143 : Nat.Prime 14143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p2357 .nil))) (by decide +kernel)
private theorem p46489 : Nat.Prime 46489 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (13, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p149 .nil)))) (by decide +kernel)
private theorem p6574939271 : Nat.Prime 6574939271 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (14143, 1), (46489, 1)]) (.cons p2 (.cons p5 (.cons p14143 (.cons p46489 .nil)))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6574939517 : Nat.Prime 6574939517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (37, 1), (1451, 1), (1801, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p1451 (.cons p1801 .nil))))) (by decide +kernel)
private theorem row20270 : Covered 20270 20271 :=
  one (certified_pair (j:=20270) (d:=123) p6574939271 p6574939517 (by decide +kernel))
private theorem p30442537 : Nat.Prime 30442537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (563, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p563 (.cons p751 .nil)))) (by decide +kernel)
private theorem p182655223 : Nat.Prime 182655223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (30442537, 1)]) (.cons p2 (.cons p3 (.cons p30442537 .nil))) (by decide +kernel)
private theorem p6575588029 : Nat.Prime 6575588029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (182655223, 1)]) (.cons p2 (.cons p3 (.cons p182655223 .nil))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p156561623 : Nat.Prime 156561623 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2819, 1), (3967, 1)]) (.cons p2 (.cons p7 (.cons p2819 (.cons p3967 .nil)))) (by decide +kernel)
private theorem p6575588167 : Nat.Prime 6575588167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (156561623, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p156561623 .nil)))) (by decide +kernel)
private theorem row20271 : Covered 20271 20272 :=
  one (certified_pair (j:=20271) (d:=69) p6575588029 p6575588167 (by decide +kernel))
private theorem p40099 : Nat.Prime 40099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p163 .nil)))) (by decide +kernel)
private theorem p32881181 : Nat.Prime 32881181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (40099, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p40099 .nil)))) (by decide +kernel)
private theorem p6576236201 : Nat.Prime 6576236201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (32881181, 1)]) (.cons p2 (.cons p5 (.cons p32881181 .nil))) (by decide +kernel)
private theorem p22037 : Nat.Prime 22037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (787, 1)]) (.cons p2 (.cons p7 (.cons p787 .nil))) (by decide +kernel)
private theorem p6576237467 : Nat.Prime 6576237467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (67, 1), (131, 1), (22037, 1)]) (.cons p2 (.cons p17 (.cons p67 (.cons p131 (.cons p22037 .nil))))) (by decide +kernel)
private theorem row20272 : Covered 20272 20273 :=
  one (certified_pair (j:=20272) (d:=633) p6576236201 p6576237467 (by decide +kernel))
private theorem p8111 : Nat.Prime 8111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p40543 : Nat.Prime 40543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p233 .nil)))) (by decide +kernel)
private theorem p6576885461 : Nat.Prime 6576885461 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (8111, 1), (40543, 1)]) (.cons p2 (.cons p5 (.cons p8111 (.cons p40543 .nil)))) (by decide +kernel)
private theorem p69473 : Nat.Prime 69473 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (167, 1)]) (.cons p2 (.cons p13 (.cons p167 .nil))) (by decide +kernel)
private theorem p416839 : Nat.Prime 416839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (69473, 1)]) (.cons p2 (.cons p3 (.cons p69473 .nil))) (by decide +kernel)
private theorem p6576885743 : Nat.Prime 6576885743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 3), (23, 1), (416839, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p416839 .nil)))) (by decide +kernel)
private theorem row20273 : Covered 20273 20274 :=
  one (certified_pair (j:=20273) (d:=141) p6576885461 p6576885743 (by decide +kernel))
private theorem p6577534261 : Nat.Prime 6577534261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (11, 1), (17, 1), (53, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p53 (.cons p1229 .nil))))))) (by decide +kernel)
private theorem p21433 : Nat.Prime 21433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1628909 : Nat.Prime 1628909 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (21433, 1)]) (.cons p2 (.cons p19 (.cons p21433 .nil))) (by decide +kernel)
private theorem p6577534543 : Nat.Prime 6577534543 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (673, 1), (1628909, 1)]) (.cons p2 (.cons p3 (.cons p673 (.cons p1628909 .nil)))) (by decide +kernel)
private theorem row20274 : Covered 20274 20275 :=
  one (certified_pair (j:=20274) (d:=141) p6577534261 p6577534543 (by decide +kernel))
private theorem p6578182439 : Nat.Prime 6578182439 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (167, 1), (727, 1), (27091, 1)]) (.cons p2 (.cons p167 (.cons p727 (.cons p27091 .nil)))) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p57397 : Nat.Prime 57397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p4783 .nil))) (by decide +kernel)
private theorem p229589 : Nat.Prime 229589 :=
  certified_prime (a:=2) (f:=[(2, 2), (57397, 1)]) (.cons p2 (.cons p57397 .nil)) (by decide +kernel)
private theorem p6578184029 : Nat.Prime 6578184029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (29, 1), (229589, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p29 (.cons p229589 .nil))))) (by decide +kernel)
private theorem row20275 : Covered 20275 20276 :=
  one (certified_pair (j:=20275) (d:=795) p6578182439 p6578184029 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p6578831249 : Nat.Prime 6578831249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (73, 1), (479, 1), (1069, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p479 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p30119 : Nat.Prime 30119 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (37, 2)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p469916639 : Nat.Prime 469916639 :=
  certified_prime (a:=11) (f:=[(2, 1), (29, 1), (269, 1), (30119, 1)]) (.cons p2 (.cons p29 (.cons p269 (.cons p30119 .nil)))) (by decide +kernel)
private theorem p6578832947 : Nat.Prime 6578832947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (469916639, 1)]) (.cons p2 (.cons p7 (.cons p469916639 .nil))) (by decide +kernel)
private theorem row20276 : Covered 20276 20277 :=
  one (certified_pair (j:=20276) (d:=849) p6578831249 p6578832947 (by decide +kernel))
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p181553 : Nat.Prime 181553 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (1621, 1)]) (.cons p2 (.cons p7 (.cons p1621 .nil))) (by decide +kernel)
private theorem p54829007 : Nat.Prime 54829007 :=
  certified_prime (a:=5) (f:=[(2, 1), (151, 1), (181553, 1)]) (.cons p2 (.cons p151 (.cons p181553 .nil))) (by decide +kernel)
private theorem p1096580141 : Nat.Prime 1096580141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (54829007, 1)]) (.cons p2 (.cons p5 (.cons p54829007 .nil))) (by decide +kernel)
private theorem p6579480847 : Nat.Prime 6579480847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1096580141, 1)]) (.cons p2 (.cons p3 (.cons p1096580141 .nil))) (by decide +kernel)
private theorem p8753 : Nat.Prime 8753 :=
  certified_prime (a:=3) (f:=[(2, 4), (547, 1)]) (.cons p2 (.cons p547 .nil)) (by decide +kernel)
private theorem p315109 : Nat.Prime 315109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (8753, 1)]) (.cons p2 (.cons p3 (.cons p8753 .nil))) (by decide +kernel)
private theorem p1260437 : Nat.Prime 1260437 :=
  certified_prime (a:=2) (f:=[(2, 2), (315109, 1)]) (.cons p2 (.cons p315109 .nil)) (by decide +kernel)
private theorem p6579481141 : Nat.Prime 6579481141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (29, 1), (1260437, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p1260437 .nil))))) (by decide +kernel)
private theorem row20277 : Covered 20277 20278 :=
  one (certified_pair (j:=20277) (d:=147) p6579480847 p6579481141 (by decide +kernel))
private theorem p8707 : Nat.Prime 8707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p87071 : Nat.Prime 87071 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (8707, 1)]) (.cons p2 (.cons p5 (.cons p8707 .nil))) (by decide +kernel)
private theorem p6580129613 : Nat.Prime 6580129613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (2699, 1), (87071, 1)]) (.cons p2 (.cons p7 (.cons p2699 (.cons p87071 .nil)))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p36556279 : Nat.Prime 36556279 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 2), (43, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p1171 .nil))))) (by decide +kernel)
private theorem p658013023 : Nat.Prime 658013023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (36556279, 1)]) (.cons p2 (.cons p3 (.cons p36556279 .nil))) (by decide +kernel)
private theorem p6580130231 : Nat.Prime 6580130231 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (5, 1), (658013023, 1)]) (.cons p2 (.cons p5 (.cons p658013023 .nil))) (by decide +kernel)
private theorem row20278 : Covered 20278 20279 :=
  one (certified_pair (j:=20278) (d:=309) p6580129613 p6580130231 (by decide +kernel))
private theorem p23502781 : Nat.Prime 23502781 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (23, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p811 .nil)))))) (by decide +kernel)
private theorem p6580778681 : Nat.Prime 6580778681 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (23502781, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23502781 .nil)))) (by decide +kernel)
private theorem p859783 : Nat.Prime 859783 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1861, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1861 .nil))))) (by decide +kernel)
private theorem p6580779083 : Nat.Prime 6580779083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (89, 1), (859783, 1)]) (.cons p2 (.cons p43 (.cons p89 (.cons p859783 .nil)))) (by decide +kernel)
private theorem row20279 : Covered 20279 20280 :=
  one (certified_pair (j:=20279) (d:=201) p6580778681 p6580779083 (by decide +kernel))
private theorem p54845227 : Nat.Prime 54845227 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (1613, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p1613 (.cons p1889 .nil)))) (by decide +kernel)
private theorem p6581427241 : Nat.Prime 6581427241 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (54845227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p54845227 .nil)))) (by decide +kernel)
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p118061 : Nat.Prime 118061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5903, 1)]) (.cons p2 (.cons p5 (.cons p5903 .nil))) (by decide +kernel)
private theorem p6581428507 : Nat.Prime 6581428507 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (163, 1), (118061, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p163 (.cons p118061 .nil))))) (by decide +kernel)
private theorem row20280 : Covered 20280 20281 :=
  one (certified_pair (j:=20280) (d:=633) p6581427241 p6581428507 (by decide +kernel))
private theorem p77153 : Nat.Prime 77153 :=
  certified_prime (a:=3) (f:=[(2, 5), (2411, 1)]) (.cons p2 (.cons p2411 .nil)) (by decide +kernel)
private theorem p205689899 : Nat.Prime 205689899 :=
  certified_prime (a:=6) (f:=[(2, 1), (31, 1), (43, 1), (77153, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p77153 .nil)))) (by decide +kernel)
private theorem p6582076769 : Nat.Prime 6582076769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (205689899, 1)]) (.cons p2 (.cons p205689899 .nil)) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p20441233 : Nat.Prime 20441233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2), (2897, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2897 .nil)))) (by decide +kernel)
private theorem p6582077027 : Nat.Prime 6582077027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (20441233, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p20441233 .nil)))) (by decide +kernel)
private theorem row20281 : Covered 20281 20282 :=
  one (certified_pair (j:=20281) (d:=129) p6582076769 p6582077027 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p26251 : Nat.Prime 26251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p262511 : Nat.Prime 262511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (26251, 1)]) (.cons p2 (.cons p5 (.cons p26251 .nil))) (by decide +kernel)
private theorem p6582725837 : Nat.Prime 6582725837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (6269, 1), (262511, 1)]) (.cons p2 (.cons p6269 (.cons p262511 .nil))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p658272607 : Nat.Prime 658272607 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (17, 1), (1103, 1), (5851, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1103 (.cons p5851 .nil))))) (by decide +kernel)
private theorem p6582726071 : Nat.Prime 6582726071 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (658272607, 1)]) (.cons p2 (.cons p5 (.cons p658272607 .nil))) (by decide +kernel)
private theorem row20282 : Covered 20282 20283 :=
  one (certified_pair (j:=20282) (d:=117) p6582725837 p6582726071 (by decide +kernel))
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p27430729 : Nat.Prime 27430729 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13, 2), (6763, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6763 .nil)))) (by decide +kernel)
private theorem p109722917 : Nat.Prime 109722917 :=
  certified_prime (a:=2) (f:=[(2, 2), (27430729, 1)]) (.cons p2 (.cons p27430729 .nil)) (by decide +kernel)
private theorem p6583375021 : Nat.Prime 6583375021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (109722917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109722917 .nil)))) (by decide +kernel)
private theorem p114259 : Nat.Prime 114259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p139 .nil)))) (by decide +kernel)
private theorem p6583375063 : Nat.Prime 6583375063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (11, 1), (97, 1), (114259, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 (.cons p114259 .nil))))) (by decide +kernel)
private theorem row20283 : Covered 20283 20284 :=
  one (certified_pair (j:=20283) (d:=21) p6583375021 p6583375063 (by decide +kernel))
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p30097 : Nat.Prime 30097 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1805821 : Nat.Prime 1805821 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (30097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p30097 .nil)))) (by decide +kernel)
private theorem p6584023367 : Nat.Prime 6584023367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1823, 1), (1805821, 1)]) (.cons p2 (.cons p1823 (.cons p1805821 .nil))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p385843 : Nat.Prime 385843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p601 .nil)))) (by decide +kernel)
private theorem p1646006239 : Nat.Prime 1646006239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (79, 1), (385843, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p385843 .nil)))) (by decide +kernel)
private theorem p6584024957 : Nat.Prime 6584024957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1646006239, 1)]) (.cons p2 (.cons p1646006239 .nil)) (by decide +kernel)
private theorem row20284 : Covered 20284 20285 :=
  one (certified_pair (j:=20284) (d:=795) p6584023367 p6584024957 (by decide +kernel))
private theorem p62753 : Nat.Prime 62753 :=
  certified_prime (a:=3) (f:=[(2, 5), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p6584672291 : Nat.Prime 6584672291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1499, 1), (62753, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1499 (.cons p62753 .nil))))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p205771073 : Nat.Prime 205771073 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (109, 1), (2269, 1)]) (.cons p2 (.cons p13 (.cons p109 (.cons p2269 .nil)))) (by decide +kernel)
private theorem p6584674337 : Nat.Prime 6584674337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (205771073, 1)]) (.cons p2 (.cons p205771073 .nil)) (by decide +kernel)
private theorem row20285 : Covered 20285 20286 :=
  one (certified_pair (j:=20285) (d:=1023) p6584672291 p6584674337 (by decide +kernel))
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p101663 : Nat.Prime 101663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4621, 1)]) (.cons p2 (.cons p11 (.cons p4621 .nil))) (by decide +kernel)
private theorem p6585322489 : Nat.Prime 6585322489 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (2699, 1), (101663, 1)]) (.cons p2 (.cons p3 (.cons p2699 (.cons p101663 .nil)))) (by decide +kernel)
private theorem p812401 : Nat.Prime 812401 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p677 .nil)))) (by decide +kernel)
private theorem p6585322507 : Nat.Prime 6585322507 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (193, 1), (812401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 (.cons p812401 .nil))))) (by decide +kernel)
private theorem row20286 : Covered 20286 20287 :=
  one (certified_pair (j:=20286) (d:=9) p6585322489 p6585322507 (by decide +kernel))
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p253306601 : Nat.Prime 253306601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (173, 1), (7321, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p7321 .nil)))) (by decide +kernel)
private theorem p6585971627 : Nat.Prime 6585971627 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (253306601, 1)]) (.cons p2 (.cons p13 (.cons p253306601 .nil))) (by decide +kernel)
private theorem p119311 : Nat.Prime 119311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p97 .nil))))) (by decide +kernel)
private theorem p1431733 : Nat.Prime 1431733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (119311, 1)]) (.cons p2 (.cons p3 (.cons p119311 .nil))) (by decide +kernel)
private theorem p6585971801 : Nat.Prime 6585971801 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (5, 2), (23, 1), (1431733, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1431733 .nil)))) (by decide +kernel)
private theorem row20287 : Covered 20287 20288 :=
  one (certified_pair (j:=20287) (d:=87) p6585971627 p6585971801 (by decide +kernel))
private theorem p749843 : Nat.Prime 749843 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (10133, 1)]) (.cons p2 (.cons p37 (.cons p10133 .nil))) (by decide +kernel)
private theorem p1646655229 : Nat.Prime 1646655229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (61, 1), (749843, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p749843 .nil)))) (by decide +kernel)
private theorem p6586620917 : Nat.Prime 6586620917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1646655229, 1)]) (.cons p2 (.cons p1646655229 .nil)) (by decide +kernel)
private theorem p219437 : Nat.Prime 219437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (461, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p461 .nil)))) (by decide +kernel)
private theorem p470472929 : Nat.Prime 470472929 :=
  certified_prime (a:=3) (f:=[(2, 5), (67, 1), (219437, 1)]) (.cons p2 (.cons p67 (.cons p219437 .nil))) (by decide +kernel)
private theorem p6586621007 : Nat.Prime 6586621007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (470472929, 1)]) (.cons p2 (.cons p7 (.cons p470472929 .nil))) (by decide +kernel)
private theorem row20288 : Covered 20288 20289 :=
  one (certified_pair (j:=20288) (d:=45) p6586620917 p6586621007 (by decide +kernel))
private theorem p6587270161 : Nat.Prime 6587270161 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (673, 1), (2399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p673 (.cons p2399 .nil)))))) (by decide +kernel)
private theorem p67741 : Nat.Prime 67741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p6587270323 : Nat.Prime 6587270323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (853, 1), (67741, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p853 (.cons p67741 .nil))))) (by decide +kernel)
private theorem row20289 : Covered 20289 20290 :=
  one (certified_pair (j:=20289) (d:=81) p6587270161 p6587270323 (by decide +kernel))
private theorem p6587919521 : Nat.Prime 6587919521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (13, 1), (223, 1), (2029, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p223 (.cons p2029 .nil)))))) (by decide +kernel)
private theorem p833281 : Nat.Prime 833281 :=
  certified_prime (a:=13) (f:=[(2, 8), (3, 1), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p6587919587 : Nat.Prime 6587919587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (67, 1), (833281, 1)]) (.cons p2 (.cons p59 (.cons p67 (.cons p833281 .nil)))) (by decide +kernel)
private theorem row20290 : Covered 20290 20291 :=
  one (certified_pair (j:=20290) (d:=33) p6587919521 p6587919587 (by decide +kernel))
private theorem p30222791 : Nat.Prime 30222791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (83, 1), (2801, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 (.cons p2801 .nil))))) (by decide +kernel)
private theorem p6588568439 : Nat.Prime 6588568439 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (109, 1), (30222791, 1)]) (.cons p2 (.cons p109 (.cons p30222791 .nil))) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p12953 : Nat.Prime 12953 :=
  certified_prime (a:=3) (f:=[(2, 3), (1619, 1)]) (.cons p2 (.cons p1619 .nil)) (by decide +kernel)
private theorem p127163 : Nat.Prime 127163 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p293 .nil)))) (by decide +kernel)
private theorem p6588569357 : Nat.Prime 6588569357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (12953, 1), (127163, 1)]) (.cons p2 (.cons p12953 (.cons p127163 .nil))) (by decide +kernel)
private theorem row20291 : Covered 20291 20292 :=
  one (certified_pair (j:=20291) (d:=459) p6588568439 p6588569357 (by decide +kernel))
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p6589217941 : Nat.Prime 6589217941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (59, 1), (457, 1), (4073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p457 (.cons p4073 .nil)))))) (by decide +kernel)
private theorem p709433 : Nat.Prime 709433 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (1249, 1)]) (.cons p2 (.cons p71 (.cons p1249 .nil))) (by decide +kernel)
private theorem p1418867 : Nat.Prime 1418867 :=
  certified_prime (a:=2) (f:=[(2, 1), (709433, 1)]) (.cons p2 (.cons p709433 .nil)) (by decide +kernel)
private theorem p25539607 : Nat.Prime 25539607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1418867, 1)]) (.cons p2 (.cons p3 (.cons p1418867 .nil))) (by decide +kernel)
private theorem p6589218607 : Nat.Prime 6589218607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (25539607, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p25539607 .nil)))) (by decide +kernel)
private theorem row20292 : Covered 20292 20293 :=
  one (certified_pair (j:=20292) (d:=333) p6589217941 p6589218607 (by decide +kernel))
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p986507 : Nat.Prime 986507 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (11471, 1)]) (.cons p2 (.cons p43 (.cons p11471 .nil))) (by decide +kernel)
private theorem p6589866761 : Nat.Prime 6589866761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (167, 1), (986507, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p986507 .nil)))) (by decide +kernel)
private theorem p11551 : Nat.Prime 11551 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p285251 : Nat.Prime 285251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p6589868603 : Nat.Prime 6589868603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11551, 1), (285251, 1)]) (.cons p2 (.cons p11551 (.cons p285251 .nil))) (by decide +kernel)
private theorem row20293 : Covered 20293 20294 :=
  one (certified_pair (j:=20293) (d:=921) p6589866761 p6589868603 (by decide +kernel))
private theorem p302873 : Nat.Prime 302873 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 2), (131, 1)]) (.cons p2 (.cons p17 (.cons p131 .nil))) (by decide +kernel)
private theorem p24229841 : Nat.Prime 24229841 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (302873, 1)]) (.cons p2 (.cons p5 (.cons p302873 .nil))) (by decide +kernel)
private theorem p6590516753 : Nat.Prime 6590516753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17, 1), (24229841, 1)]) (.cons p2 (.cons p17 (.cons p24229841 .nil))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4641209 : Nat.Prime 4641209 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (4057, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p4057 .nil)))) (by decide +kernel)
private theorem p9282419 : Nat.Prime 9282419 :=
  certified_prime (a:=2) (f:=[(2, 1), (4641209, 1)]) (.cons p2 (.cons p4641209 .nil)) (by decide +kernel)
private theorem p6590517491 : Nat.Prime 6590517491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (9282419, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p9282419 .nil)))) (by decide +kernel)
private theorem row20294 : Covered 20294 20295 :=
  one (certified_pair (j:=20294) (d:=369) p6590516753 p6590517491 (by decide +kernel))
private theorem p167051 : Nat.Prime 167051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p8018449 : Nat.Prime 8018449 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (167051, 1)]) (.cons p2 (.cons p3 (.cons p167051 .nil))) (by decide +kernel)
private theorem p6591165079 : Nat.Prime 6591165079 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (8018449, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p8018449 .nil)))) (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p167663 : Nat.Prime 167663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (7621, 1)]) (.cons p2 (.cons p11 (.cons p7621 .nil))) (by decide +kernel)
private theorem p26155429 : Nat.Prime 26155429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (167663, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167663 .nil)))) (by decide +kernel)
private theorem p6591168109 : Nat.Prime 6591168109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (26155429, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p26155429 .nil)))) (by decide +kernel)
private theorem row20295 : Covered 20295 20296 :=
  one (certified_pair (j:=20295) (d:=1515) p6591165079 p6591168109 (by decide +kernel))
private theorem p9809249 : Nat.Prime 9809249 :=
  certified_prime (a:=3) (f:=[(2, 5), (317, 1), (967, 1)]) (.cons p2 (.cons p317 (.cons p967 .nil))) (by decide +kernel)
private theorem p19618499 : Nat.Prime 19618499 :=
  certified_prime (a:=2) (f:=[(2, 1), (9809249, 1)]) (.cons p2 (.cons p9809249 .nil)) (by decide +kernel)
private theorem p1647953917 : Nat.Prime 1647953917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19618499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19618499 .nil)))) (by decide +kernel)
private theorem p6591815669 : Nat.Prime 6591815669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1647953917, 1)]) (.cons p2 (.cons p1647953917 .nil)) (by decide +kernel)
private theorem p3881 : Nat.Prime 3881 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p54031283 : Nat.Prime 54031283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3881, 1), (6961, 1)]) (.cons p2 (.cons p3881 (.cons p6961 .nil))) (by decide +kernel)
private theorem p6591816527 : Nat.Prime 6591816527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (54031283, 1)]) (.cons p2 (.cons p61 (.cons p54031283 .nil))) (by decide +kernel)
private theorem row20296 : Covered 20296 20297 :=
  one (certified_pair (j:=20296) (d:=429) p6591815669 p6591816527 (by decide +kernel))
private theorem p67391 : Nat.Prime 67391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p293 .nil)))) (by decide +kernel)
private theorem p808693 : Nat.Prime 808693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67391, 1)]) (.cons p2 (.cons p3 (.cons p67391 .nil))) (by decide +kernel)
private theorem p6592465337 : Nat.Prime 6592465337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1019, 1), (808693, 1)]) (.cons p2 (.cons p1019 (.cons p808693 .nil))) (by decide +kernel)
private theorem p429197 : Nat.Prime 429197 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (1759, 1)]) (.cons p2 (.cons p61 (.cons p1759 .nil))) (by decide +kernel)
private theorem p659246593 : Nat.Prime 659246593 :=
  certified_prime (a:=10) (f:=[(2, 9), (3, 1), (429197, 1)]) (.cons p2 (.cons p3 (.cons p429197 .nil))) (by decide +kernel)
private theorem p6592465931 : Nat.Prime 6592465931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (659246593, 1)]) (.cons p2 (.cons p5 (.cons p659246593 .nil))) (by decide +kernel)
private theorem row20297 : Covered 20297 20298 :=
  one (certified_pair (j:=20297) (d:=297) p6592465337 p6592465931 (by decide +kernel))
private theorem p219770503 : Nat.Prime 219770503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1933, 1), (2707, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1933 (.cons p2707 .nil))))) (by decide +kernel)
private theorem p6593115091 : Nat.Prime 6593115091 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (219770503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p219770503 .nil)))) (by decide +kernel)
private theorem p10333 : Nat.Prime 10333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6593115313 : Nat.Prime 6593115313 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 3), (7, 1), (211, 1), (10333, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 (.cons p10333 .nil))))) (by decide +kernel)
private theorem row20298 : Covered 20298 20299 :=
  one (certified_pair (j:=20298) (d:=111) p6593115091 p6593115313 (by decide +kernel))
private theorem p7951 : Nat.Prime 7951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8293 : Nat.Prime 8293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p6593764301 : Nat.Prime 6593764301 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (7951, 1), (8293, 1)]) (.cons p2 (.cons p5 (.cons p7951 (.cons p8293 .nil)))) (by decide +kernel)
private theorem p36973 : Nat.Prime 36973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p13680011 : Nat.Prime 13680011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (36973, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p36973 .nil)))) (by decide +kernel)
private theorem p6593765303 : Nat.Prime 6593765303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (241, 1), (13680011, 1)]) (.cons p2 (.cons p241 (.cons p13680011 .nil))) (by decide +kernel)
private theorem row20299 : Covered 20299 20300 :=
  one (certified_pair (j:=20299) (d:=501) p6593764301 p6593765303 (by decide +kernel))
private theorem p149873 : Nat.Prime 149873 :=
  certified_prime (a:=5) (f:=[(2, 4), (17, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2997461 : Nat.Prime 2997461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (149873, 1)]) (.cons p2 (.cons p5 (.cons p149873 .nil))) (by decide +kernel)
private theorem p59949221 : Nat.Prime 59949221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2997461, 1)]) (.cons p2 (.cons p5 (.cons p2997461 .nil))) (by decide +kernel)
private theorem p6594414311 : Nat.Prime 6594414311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (59949221, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59949221 .nil)))) (by decide +kernel)
private theorem p6594414557 : Nat.Prime 6594414557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (241, 1), (617, 1), (11087, 1)]) (.cons p2 (.cons p241 (.cons p617 (.cons p11087 .nil)))) (by decide +kernel)
private theorem row20300 : Covered 20300 20301 :=
  one (certified_pair (j:=20300) (d:=123) p6594414311 p6594414557 (by decide +kernel))
private theorem p39256333 : Nat.Prime 39256333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (199, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p199 (.cons p967 .nil))))) (by decide +kernel)
private theorem p157025333 : Nat.Prime 157025333 :=
  certified_prime (a:=2) (f:=[(2, 2), (39256333, 1)]) (.cons p2 (.cons p39256333 .nil)) (by decide +kernel)
private theorem p6595063987 : Nat.Prime 6595063987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (157025333, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p157025333 .nil)))) (by decide +kernel)
private theorem p45799057 : Nat.Prime 45799057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (47, 1), (67, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p67 (.cons p101 .nil))))) (by decide +kernel)
private theorem p6595064209 : Nat.Prime 6595064209 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 2), (45799057, 1)]) (.cons p2 (.cons p3 (.cons p45799057 .nil))) (by decide +kernel)
private theorem row20301 : Covered 20301 20302 :=
  one (certified_pair (j:=20301) (d:=111) p6595063987 p6595064209 (by decide +kernel))
private theorem p102673 : Nat.Prime 102673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6595713521 : Nat.Prime 6595713521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (73, 1), (102673, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p73 (.cons p102673 .nil))))) (by decide +kernel)
private theorem p490169 : Nat.Prime 490169 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (8753, 1)]) (.cons p2 (.cons p7 (.cons p8753 .nil))) (by decide +kernel)
private theorem p3297857033 : Nat.Prime 3297857033 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 2), (490169, 1)]) (.cons p2 (.cons p29 (.cons p490169 .nil))) (by decide +kernel)
private theorem p6595714067 : Nat.Prime 6595714067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3297857033, 1)]) (.cons p2 (.cons p3297857033 .nil)) (by decide +kernel)
private theorem row20302 : Covered 20302 20303 :=
  one (certified_pair (j:=20302) (d:=273) p6595713521 p6595714067 (by decide +kernel))
private theorem p33377 : Nat.Prime 33377 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p206136353 : Nat.Prime 206136353 :=
  certified_prime (a:=3) (f:=[(2, 5), (193, 1), (33377, 1)]) (.cons p2 (.cons p193 (.cons p33377 .nil))) (by decide +kernel)
private theorem p6596363297 : Nat.Prime 6596363297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (206136353, 1)]) (.cons p2 (.cons p206136353 .nil)) (by decide +kernel)
private theorem p5676733 : Nat.Prime 5676733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p6596363747 : Nat.Prime 6596363747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (83, 1), (5676733, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p5676733 .nil)))) (by decide +kernel)
private theorem row20303 : Covered 20303 20304 :=
  one (certified_pair (j:=20303) (d:=225) p6596363297 p6596363747 (by decide +kernel))
private theorem p26817127 : Nat.Prime 26817127 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (23, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p6597013243 : Nat.Prime 6597013243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (26817127, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p26817127 .nil)))) (by decide +kernel)
private theorem p40813 : Nat.Prime 40813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p179 .nil)))) (by decide +kernel)
private theorem p6597013321 : Nat.Prime 6597013321 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (449, 1), (40813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p449 (.cons p40813 .nil))))) (by decide +kernel)
private theorem row20304 : Covered 20304 20305 :=
  one (certified_pair (j:=20304) (d:=39) p6597013243 p6597013321 (by decide +kernel))
private theorem p6558313 : Nat.Prime 6558313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (109, 2)]) (.cons p2 (.cons p3 (.cons p23 (.cons p109 .nil)))) (by decide +kernel)
private theorem p6597662879 : Nat.Prime 6597662879 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (503, 1), (6558313, 1)]) (.cons p2 (.cons p503 (.cons p6558313 .nil))) (by decide +kernel)
private theorem p7854361 : Nat.Prime 7854361 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (37, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p235630831 : Nat.Prime 235630831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7854361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7854361 .nil)))) (by decide +kernel)
private theorem p6597663269 : Nat.Prime 6597663269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (235630831, 1)]) (.cons p2 (.cons p7 (.cons p235630831 .nil))) (by decide +kernel)
private theorem row20305 : Covered 20305 20306 :=
  one (certified_pair (j:=20305) (d:=195) p6597662879 p6597663269 (by decide +kernel))
private theorem p317593 : Nat.Prime 317593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p401 .nil)))) (by decide +kernel)
private theorem p6598312169 : Nat.Prime 6598312169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 2), (53, 1), (317593, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p317593 .nil)))) (by decide +kernel)
private theorem p9049 : Nat.Prime 9049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3299156813 : Nat.Prime 3299156813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (449, 1), (9049, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p449 (.cons p9049 .nil))))) (by decide +kernel)
private theorem p6598313627 : Nat.Prime 6598313627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3299156813, 1)]) (.cons p2 (.cons p3299156813 .nil)) (by decide +kernel)
private theorem row20306 : Covered 20306 20307 :=
  one (certified_pair (j:=20306) (d:=729) p6598312169 p6598313627 (by decide +kernel))
private theorem p6598962481 : Nat.Prime 6598962481 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 2), (223, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p223 (.cons p1019 .nil)))))) (by decide +kernel)
private theorem p16073 : Nat.Prime 16073 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p6598963027 : Nat.Prime 6598963027 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (7603, 1), (16073, 1)]) (.cons p2 (.cons p3 (.cons p7603 (.cons p16073 .nil)))) (by decide +kernel)
private theorem row20307 : Covered 20307 20308 :=
  one (certified_pair (j:=20307) (d:=273) p6598962481 p6598963027 (by decide +kernel))
private theorem p6599612507 : Nat.Prime 6599612507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (431, 1), (491, 1), (503, 1)]) (.cons p2 (.cons p31 (.cons p431 (.cons p491 (.cons p503 .nil))))) (by decide +kernel)
private theorem p8581 : Nat.Prime 8581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p96137 : Nat.Prime 96137 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (197, 1)]) (.cons p2 (.cons p61 (.cons p197 .nil))) (by decide +kernel)
private theorem p6599612777 : Nat.Prime 6599612777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (8581, 1), (96137, 1)]) (.cons p2 (.cons p8581 (.cons p96137 .nil))) (by decide +kernel)
private theorem row20308 : Covered 20308 20309 :=
  one (certified_pair (j:=20308) (d:=135) p6599612507 p6599612777 (by decide +kernel))
private theorem p93871 : Nat.Prime 93871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p149 .nil))))) (by decide +kernel)
private theorem p2065163 : Nat.Prime 2065163 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (93871, 1)]) (.cons p2 (.cons p11 (.cons p93871 .nil))) (by decide +kernel)
private theorem p4130327 : Nat.Prime 4130327 :=
  certified_prime (a:=5) (f:=[(2, 1), (2065163, 1)]) (.cons p2 (.cons p2065163 .nil)) (by decide +kernel)
private theorem p6600262547 : Nat.Prime 6600262547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (4130327, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p4130327 .nil)))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p13306981 : Nat.Prime 13306981 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 1), (131, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p1693 .nil))))) (by decide +kernel)
private theorem p6600262577 : Nat.Prime 6600262577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (31, 1), (13306981, 1)]) (.cons p2 (.cons p31 (.cons p13306981 .nil))) (by decide +kernel)
private theorem row20309 : Covered 20309 20310 :=
  one (certified_pair (j:=20309) (d:=15) p6600262547 p6600262577 (by decide +kernel))
private theorem p6829 : Nat.Prime 6829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p22003039 : Nat.Prime 22003039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (179, 1), (6829, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p6829 .nil)))) (by decide +kernel)
private theorem p6600911701 : Nat.Prime 6600911701 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (22003039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p22003039 .nil)))) (by decide +kernel)
private theorem p1277761 : Nat.Prime 1277761 :=
  certified_prime (a:=29) (f:=[(2, 6), (3, 1), (5, 1), (11, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p6600913327 : Nat.Prime 6600913327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (1277761, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p1277761 .nil))))) (by decide +kernel)
private theorem row20310 : Covered 20310 20311 :=
  one (certified_pair (j:=20310) (d:=813) p6600911701 p6600913327 (by decide +kernel))
private theorem p2075963 : Nat.Prime 2075963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (1877, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p62278891 : Nat.Prime 62278891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2075963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2075963 .nil)))) (by decide +kernel)
private theorem p6601562447 : Nat.Prime 6601562447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (62278891, 1)]) (.cons p2 (.cons p53 (.cons p62278891 .nil))) (by decide +kernel)
private theorem p675559 : Nat.Prime 675559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (2887, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2887 .nil)))) (by decide +kernel)
private theorem p6601562549 : Nat.Prime 6601562549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (349, 1), (675559, 1)]) (.cons p2 (.cons p7 (.cons p349 (.cons p675559 .nil)))) (by decide +kernel)
private theorem row20311 : Covered 20311 20312 :=
  one (certified_pair (j:=20311) (d:=51) p6601562447 p6601562549 (by decide +kernel))
private theorem p14951 : Nat.Prime 14951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p44159 : Nat.Prime 44159 :=
  certified_prime (a:=11) (f:=[(2, 1), (22079, 1)]) (.cons p2 (.cons p22079 .nil)) (by decide +kernel)
private theorem p6602212091 : Nat.Prime 6602212091 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (14951, 1), (44159, 1)]) (.cons p2 (.cons p5 (.cons p14951 (.cons p44159 .nil)))) (by decide +kernel)
private theorem p4243 : Nat.Prime 4243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p178207 : Nat.Prime 178207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (4243, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4243 .nil)))) (by decide +kernel)
private theorem p6602212937 : Nat.Prime 6602212937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (421, 1), (178207, 1)]) (.cons p2 (.cons p11 (.cons p421 (.cons p178207 .nil)))) (by decide +kernel)
private theorem row20312 : Covered 20312 20313 :=
  one (certified_pair (j:=20312) (d:=423) p6602212091 p6602212937 (by decide +kernel))
private theorem p10337 : Nat.Prime 10337 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p110047703 : Nat.Prime 110047703 :=
  certified_prime (a:=5) (f:=[(2, 1), (5323, 1), (10337, 1)]) (.cons p2 (.cons p5323 (.cons p10337 .nil))) (by decide +kernel)
private theorem p6602862181 : Nat.Prime 6602862181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (110047703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p110047703 .nil)))) (by decide +kernel)
private theorem p28217363 : Nat.Prime 28217363 :=
  certified_prime (a:=2) (f:=[(2, 1), (1217, 1), (11593, 1)]) (.cons p2 (.cons p1217 (.cons p11593 .nil))) (by decide +kernel)
private theorem p6602862943 : Nat.Prime 6602862943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (28217363, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p28217363 .nil)))) (by decide +kernel)
private theorem row20313 : Covered 20313 20314 :=
  one (certified_pair (j:=20313) (d:=381) p6602862181 p6602862943 (by decide +kernel))
private theorem p88661 : Nat.Prime 88661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p177323 : Nat.Prime 177323 :=
  certified_prime (a:=2) (f:=[(2, 1), (88661, 1)]) (.cons p2 (.cons p88661 .nil)) (by decide +kernel)
private theorem p2482523 : Nat.Prime 2482523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (177323, 1)]) (.cons p2 (.cons p7 (.cons p177323 .nil))) (by decide +kernel)
private theorem p6603511181 : Nat.Prime 6603511181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (2482523, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p2482523 .nil))))) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p93241 : Nat.Prime 93241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p6603514103 : Nat.Prime 6603514103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (2083, 1), (93241, 1)]) (.cons p2 (.cons p17 (.cons p2083 (.cons p93241 .nil)))) (by decide +kernel)
private theorem row20314 : Covered 20314 20315 :=
  one (certified_pair (j:=20314) (d:=1461) p6603511181 p6603514103 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p6604161959 : Nat.Prime 6604161959 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (941, 1), (1721, 1), (2039, 1)]) (.cons p2 (.cons p941 (.cons p1721 (.cons p2039 .nil)))) (by decide +kernel)
private theorem p23254097 : Nat.Prime 23254097 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 2), (47, 1), (107, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p107 .nil)))) (by decide +kernel)
private theorem p6604163549 : Nat.Prime 6604163549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (71, 1), (23254097, 1)]) (.cons p2 (.cons p71 (.cons p23254097 .nil))) (by decide +kernel)
private theorem row20315 : Covered 20315 20316 :=
  one (certified_pair (j:=20315) (d:=795) p6604161959 p6604163549 (by decide +kernel))
private theorem p6271 : Nat.Prime 6271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p75253 : Nat.Prime 75253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6271, 1)]) (.cons p2 (.cons p3 (.cons p6271 .nil))) (by decide +kernel)
private theorem p903037 : Nat.Prime 903037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (75253, 1)]) (.cons p2 (.cons p3 (.cons p75253 .nil))) (by decide +kernel)
private theorem p6604812619 : Nat.Prime 6604812619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (53, 1), (903037, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 (.cons p903037 .nil))))) (by decide +kernel)
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p237857 : Nat.Prime 237857 :=
  certified_prime (a:=3) (f:=[(2, 5), (7433, 1)]) (.cons p2 (.cons p7433 .nil)) (by decide +kernel)
private theorem p6604813177 : Nat.Prime 6604813177 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (13, 1), (89, 1), (237857, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p89 (.cons p237857 .nil))))) (by decide +kernel)
private theorem row20316 : Covered 20316 20317 :=
  one (certified_pair (j:=20316) (d:=279) p6604812619 p6604813177 (by decide +kernel))
private theorem p51673 : Nat.Prime 51673 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p2153 .nil))) (by decide +kernel)
private theorem p3302731469 : Nat.Prime 3302731469 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (29, 2), (51673, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p51673 .nil)))) (by decide +kernel)
private theorem p6605462939 : Nat.Prime 6605462939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3302731469, 1)]) (.cons p2 (.cons p3302731469 .nil)) (by decide +kernel)
private theorem p4973 : Nat.Prime 4973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p179029 : Nat.Prime 179029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4973, 1)]) (.cons p2 (.cons p3 (.cons p4973 .nil))) (by decide +kernel)
private theorem p716117 : Nat.Prime 716117 :=
  certified_prime (a:=2) (f:=[(2, 2), (179029, 1)]) (.cons p2 (.cons p179029 .nil)) (by decide +kernel)
private theorem p6605463209 : Nat.Prime 6605463209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1153, 1), (716117, 1)]) (.cons p2 (.cons p1153 (.cons p716117 .nil))) (by decide +kernel)
private theorem row20317 : Covered 20317 20318 :=
  one (certified_pair (j:=20317) (d:=135) p6605462939 p6605463209 (by decide +kernel))
private theorem p4711921 : Nat.Prime 4711921 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (29, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p677 .nil))))) (by decide +kernel)
private theorem p6606113243 : Nat.Prime 6606113243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (701, 1), (4711921, 1)]) (.cons p2 (.cons p701 (.cons p4711921 .nil))) (by decide +kernel)
private theorem p249853 : Nat.Prime 249853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (47, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p443 .nil)))) (by decide +kernel)
private theorem p6606113321 : Nat.Prime 6606113321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (661, 1), (249853, 1)]) (.cons p2 (.cons p5 (.cons p661 (.cons p249853 .nil)))) (by decide +kernel)
private theorem row20318 : Covered 20318 20319 :=
  one (certified_pair (j:=20318) (d:=39) p6606113243 p6606113321 (by decide +kernel))
private theorem p13108657 : Nat.Prime 13108657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 2), (37, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p61 .nil))))) (by decide +kernel)
private theorem p367042397 : Nat.Prime 367042397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13108657, 1)]) (.cons p2 (.cons p7 (.cons p13108657 .nil))) (by decide +kernel)
private theorem p6606763147 : Nat.Prime 6606763147 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (367042397, 1)]) (.cons p2 (.cons p3 (.cons p367042397 .nil))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p6606763897 : Nat.Prime 6606763897 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (43, 1), (97, 1), (2129, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p43 (.cons p97 (.cons p2129 .nil)))))) (by decide +kernel)
private theorem row20319 : Covered 20319 20320 :=
  one (certified_pair (j:=20319) (d:=375) p6606763147 p6606763897 (by decide +kernel))
private theorem p259033 : Nat.Prime 259033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p251 .nil)))) (by decide +kernel)
private theorem p471958127 : Nat.Prime 471958127 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1), (259033, 1)]) (.cons p2 (.cons p911 (.cons p259033 .nil))) (by decide +kernel)
private theorem p6607413779 : Nat.Prime 6607413779 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (471958127, 1)]) (.cons p2 (.cons p7 (.cons p471958127 .nil))) (by decide +kernel)
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p75787 : Nat.Prime 75787 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p743 .nil)))) (by decide +kernel)
private theorem p6607413809 : Nat.Prime 6607413809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5449, 1), (75787, 1)]) (.cons p2 (.cons p5449 (.cons p75787 .nil))) (by decide +kernel)
private theorem row20320 : Covered 20320 20321 :=
  one (certified_pair (j:=20320) (d:=15) p6607413779 p6607413809 (by decide +kernel))
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p20347 : Nat.Prime 20347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3391, 1)]) (.cons p2 (.cons p3 (.cons p3391 .nil))) (by decide +kernel)
private theorem p691799 : Nat.Prime 691799 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (20347, 1)]) (.cons p2 (.cons p17 (.cons p20347 .nil))) (by decide +kernel)
private theorem p1652016013 : Nat.Prime 1652016013 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (199, 1), (691799, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p691799 .nil)))) (by decide +kernel)
private theorem p6608064053 : Nat.Prime 6608064053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1652016013, 1)]) (.cons p2 (.cons p1652016013 .nil)) (by decide +kernel)
private theorem p998197 : Nat.Prime 998197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (193, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p431 .nil)))) (by decide +kernel)
private theorem p3304032071 : Nat.Prime 3304032071 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (331, 1), (998197, 1)]) (.cons p2 (.cons p5 (.cons p331 (.cons p998197 .nil)))) (by decide +kernel)
private theorem p6608064143 : Nat.Prime 6608064143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3304032071, 1)]) (.cons p2 (.cons p3304032071 .nil)) (by decide +kernel)
private theorem row20321 : Covered 20321 20322 :=
  one (certified_pair (j:=20321) (d:=45) p6608064053 p6608064143 (by decide +kernel))
private theorem p550726199 : Nat.Prime 550726199 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (43, 1), (67, 1), (8689, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p67 (.cons p8689 .nil))))) (by decide +kernel)
private theorem p6608714389 : Nat.Prime 6608714389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (550726199, 1)]) (.cons p2 (.cons p3 (.cons p550726199 .nil))) (by decide +kernel)
private theorem p6608714479 : Nat.Prime 6608714479 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (41, 1), (53, 1), (83, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p53 (.cons p83 (.cons p197 .nil))))))) (by decide +kernel)
private theorem row20322 : Covered 20322 20323 :=
  one (certified_pair (j:=20322) (d:=45) p6608714389 p6608714479 (by decide +kernel))
private theorem p120847 : Nat.Prime 120847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1831 .nil)))) (by decide +kernel)
private theorem p27311423 : Nat.Prime 27311423 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (120847, 1)]) (.cons p2 (.cons p113 (.cons p120847 .nil))) (by decide +kernel)
private theorem p6609364367 : Nat.Prime 6609364367 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 2), (27311423, 1)]) (.cons p2 (.cons p11 (.cons p27311423 .nil))) (by decide +kernel)
private theorem p30071 : Nat.Prime 30071 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1652341309 : Nat.Prime 1652341309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (241, 1), (30071, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p241 (.cons p30071 .nil))))) (by decide +kernel)
private theorem p6609365237 : Nat.Prime 6609365237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1652341309, 1)]) (.cons p2 (.cons p1652341309 .nil)) (by decide +kernel)
private theorem row20323 : Covered 20323 20324 :=
  one (certified_pair (j:=20323) (d:=435) p6609364367 p6609365237 (by decide +kernel))
private theorem p5330657 : Nat.Prime 5330657 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (41, 1), (239, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p239 .nil)))) (by decide +kernel)
private theorem p106613141 : Nat.Prime 106613141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5330657, 1)]) (.cons p2 (.cons p5 (.cons p5330657 .nil))) (by decide +kernel)
private theorem p6610014743 : Nat.Prime 6610014743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (106613141, 1)]) (.cons p2 (.cons p31 (.cons p106613141 .nil))) (by decide +kernel)
private theorem p5591 : Nat.Prime 5591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p59113 : Nat.Prime 59113 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (821, 1)]) (.cons p2 (.cons p3 (.cons p821 .nil))) (by decide +kernel)
private theorem p6610015661 : Nat.Prime 6610015661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (5591, 1), (59113, 1)]) (.cons p2 (.cons p5 (.cons p5591 (.cons p59113 .nil)))) (by decide +kernel)
private theorem row20324 : Covered 20324 20325 :=
  one (certified_pair (j:=20324) (d:=459) p6610014743 p6610015661 (by decide +kernel))
private theorem p3475639 : Nat.Prime 3475639 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (353, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p547 .nil)))) (by decide +kernel)
private theorem p6610665379 : Nat.Prime 6610665379 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (317, 1), (3475639, 1)]) (.cons p2 (.cons p3 (.cons p317 (.cons p3475639 .nil)))) (by decide +kernel)
private theorem p23209 : Nat.Prime 23209 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p967 .nil))) (by decide +kernel)
private theorem p6610665889 : Nat.Prime 6610665889 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 5), (3, 2), (23, 1), (43, 1), (23209, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p43 (.cons p23209 .nil))))) (by decide +kernel)
private theorem row20325 : Covered 20325 20326 :=
  one (certified_pair (j:=20325) (d:=255) p6610665379 p6610665889 (by decide +kernel))
private theorem p23297 : Nat.Prime 23297 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p6611315849 : Nat.Prime 6611315849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (1867, 1), (23297, 1)]) (.cons p2 (.cons p19 (.cons p1867 (.cons p23297 .nil)))) (by decide +kernel)
private theorem p1379657 : Nat.Prime 1379657 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p37 (.cons p59 (.cons p79 .nil)))) (by decide +kernel)
private theorem p3305658173 : Nat.Prime 3305658173 :=
  certified_prime (a:=2) (f:=[(2, 2), (599, 1), (1379657, 1)]) (.cons p2 (.cons p599 (.cons p1379657 .nil))) (by decide +kernel)
private theorem p6611316347 : Nat.Prime 6611316347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3305658173, 1)]) (.cons p2 (.cons p3305658173 .nil)) (by decide +kernel)
private theorem row20326 : Covered 20326 20327 :=
  one (certified_pair (j:=20326) (d:=249) p6611315849 p6611316347 (by decide +kernel))
private theorem p8443 : Nat.Prime 8443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6611966591 : Nat.Prime 6611966591 :=
  certified_prime_with_fuel (fuel:=33) (a:=67) (f:=[(2, 1), (5, 1), (71, 1), (1103, 1), (8443, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p1103 (.cons p8443 .nil))))) (by decide +kernel)
private theorem p6611966597 : Nat.Prime 6611966597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (109, 2), (373, 2)]) (.cons p2 (.cons p109 (.cons p373 .nil))) (by decide +kernel)
private theorem row20327 : Covered 20327 20328 :=
  one (certified_pair (j:=20327) (d:=3) p6611966591 p6611966597 (by decide +kernel))
private theorem p6612617113 : Nat.Prime 6612617113 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (191, 1), (409, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p409 (.cons p3527 .nil))))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p36277 : Nat.Prime 36277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p3023 .nil))) (by decide +kernel)
private theorem p145109 : Nat.Prime 145109 :=
  certified_prime (a:=2) (f:=[(2, 2), (36277, 1)]) (.cons p2 (.cons p36277 .nil)) (by decide +kernel)
private theorem p6612617131 : Nat.Prime 6612617131 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (31, 1), (145109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p145109 .nil)))))) (by decide +kernel)
private theorem row20328 : Covered 20328 20329 :=
  one (certified_pair (j:=20328) (d:=9) p6612617113 p6612617131 (by decide +kernel))
private theorem p73453 : Nat.Prime 73453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6121, 1)]) (.cons p2 (.cons p3 (.cons p6121 .nil))) (by decide +kernel)
private theorem p6613267403 : Nat.Prime 6613267403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (59, 1), (109, 1), (73453, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p109 (.cons p73453 .nil))))) (by decide +kernel)
private theorem p12717823 : Nat.Prime 12717823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (103, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 (.cons p1583 .nil))))) (by decide +kernel)
private theorem p6613267961 : Nat.Prime 6613267961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (12717823, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p12717823 .nil)))) (by decide +kernel)
private theorem row20329 : Covered 20329 20330 :=
  one (certified_pair (j:=20329) (d:=279) p6613267403 p6613267961 (by decide +kernel))
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p118571 : Nat.Prime 118571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p167 .nil)))) (by decide +kernel)
private theorem p237143 : Nat.Prime 237143 :=
  certified_prime (a:=5) (f:=[(2, 1), (118571, 1)]) (.cons p2 (.cons p118571 .nil)) (by decide +kernel)
private theorem p6613918271 : Nat.Prime 6613918271 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (2789, 1), (237143, 1)]) (.cons p2 (.cons p5 (.cons p2789 (.cons p237143 .nil)))) (by decide +kernel)
private theorem p6613918277 : Nat.Prime 6613918277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (37, 2), (157, 2)]) (.cons p2 (.cons p7 (.cons p37 (.cons p157 .nil)))) (by decide +kernel)
private theorem row20330 : Covered 20330 20331 :=
  one (certified_pair (j:=20330) (d:=3) p6613918271 p6613918277 (by decide +kernel))
private theorem p803519 : Nat.Prime 803519 :=
  certified_prime (a:=13) (f:=[(2, 1), (41, 2), (239, 1)]) (.cons p2 (.cons p41 (.cons p239 .nil))) (by decide +kernel)
private theorem p6614568409 : Nat.Prime 6614568409 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (7, 3), (803519, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p803519 .nil)))) (by decide +kernel)
private theorem p6614569387 : Nat.Prime 6614569387 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (101, 1), (241, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 (.cons p241 (.cons p487 .nil)))))) (by decide +kernel)
private theorem row20331 : Covered 20331 20332 :=
  one (certified_pair (j:=20331) (d:=489) p6614568409 p6614569387 (by decide +kernel))
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p1653804847 : Nat.Prime 1653804847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (71, 1), (163, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 (.cons p163 (.cons p467 .nil)))))) (by decide +kernel)
private theorem p6615219389 : Nat.Prime 6615219389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1653804847, 1)]) (.cons p2 (.cons p1653804847 .nil)) (by decide +kernel)
private theorem p33751121 : Nat.Prime 33751121 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (13, 1), (17, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p23 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p3307609859 : Nat.Prime 3307609859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (33751121, 1)]) (.cons p2 (.cons p7 (.cons p33751121 .nil))) (by decide +kernel)
private theorem p6615219719 : Nat.Prime 6615219719 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3307609859, 1)]) (.cons p2 (.cons p3307609859 .nil)) (by decide +kernel)
private theorem row20332 : Covered 20332 20333 :=
  one (certified_pair (j:=20332) (d:=165) p6615219389 p6615219719 (by decide +kernel))
private theorem p16493 : Nat.Prime 16493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6615870077 : Nat.Prime 6615870077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 2), (347, 1), (16493, 1)]) (.cons p2 (.cons p17 (.cons p347 (.cons p16493 .nil)))) (by decide +kernel)
private theorem p40751 : Nat.Prime 40751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 3), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p244507 : Nat.Prime 244507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (40751, 1)]) (.cons p2 (.cons p3 (.cons p40751 .nil))) (by decide +kernel)
private theorem p6615870407 : Nat.Prime 6615870407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (83, 1), (163, 1), (244507, 1)]) (.cons p2 (.cons p83 (.cons p163 (.cons p244507 .nil)))) (by decide +kernel)
private theorem row20333 : Covered 20333 20334 :=
  one (certified_pair (j:=20333) (d:=165) p6615870077 p6615870407 (by decide +kernel))
private theorem p10918351 : Nat.Prime 10918351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (19, 1), (1277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1277 .nil))))) (by decide +kernel)
private theorem p6616520707 : Nat.Prime 6616520707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (10918351, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p10918351 .nil)))) (by decide +kernel)
private theorem p6616521217 : Nat.Prime 6616521217 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 9), (3, 2), (29, 1), (67, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p67 (.cons p739 .nil))))) (by decide +kernel)
private theorem row20334 : Covered 20334 20335 :=
  one (certified_pair (j:=20334) (d:=255) p6616520707 p6616521217 (by decide +kernel))
private theorem p13681 : Nat.Prime 13681 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p120919 : Nat.Prime 120919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (2879, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2879 .nil)))) (by decide +kernel)
private theorem p6617171357 : Nat.Prime 6617171357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13681, 1), (120919, 1)]) (.cons p2 (.cons p13681 (.cons p120919 .nil))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p472993 : Nat.Prime 472993 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 1), (13, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p379 .nil)))) (by decide +kernel)
private theorem p6617172071 : Nat.Prime 6617172071 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (1399, 1), (472993, 1)]) (.cons p2 (.cons p5 (.cons p1399 (.cons p472993 .nil)))) (by decide +kernel)
private theorem row20335 : Covered 20335 20336 :=
  one (certified_pair (j:=20335) (d:=357) p6617171357 p6617172071 (by decide +kernel))
private theorem p315977 : Nat.Prime 315977 :=
  certified_prime (a:=3) (f:=[(2, 3), (127, 1), (311, 1)]) (.cons p2 (.cons p127 (.cons p311 .nil))) (by decide +kernel)
private theorem p150405053 : Nat.Prime 150405053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (315977, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p315977 .nil)))) (by decide +kernel)
private theorem p6617822333 : Nat.Prime 6617822333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (150405053, 1)]) (.cons p2 (.cons p11 (.cons p150405053 .nil))) (by decide +kernel)
private theorem p198817 : Nat.Prime 198817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p109 .nil)))) (by decide +kernel)
private theorem p6617822663 : Nat.Prime 6617822663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (89, 1), (198817, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p89 (.cons p198817 .nil))))) (by decide +kernel)
private theorem row20336 : Covered 20336 20337 :=
  one (certified_pair (j:=20336) (d:=165) p6617822333 p6617822663 (by decide +kernel))
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p6618472741 : Nat.Prime 6618472741 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 4), (5, 1), (11, 1), (137, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p137 (.cons p2711 .nil)))))) (by decide +kernel)
private theorem p1103078981 : Nat.Prime 1103078981 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (139, 1), (463, 1), (857, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p463 (.cons p857 .nil))))) (by decide +kernel)
private theorem p6618473887 : Nat.Prime 6618473887 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1103078981, 1)]) (.cons p2 (.cons p3 (.cons p1103078981 .nil))) (by decide +kernel)
private theorem row20337 : Covered 20337 20338 :=
  one (certified_pair (j:=20337) (d:=573) p6618472741 p6618473887 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p96469 : Nat.Prime 96469 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (8039, 1)]) (.cons p2 (.cons p3 (.cons p8039 .nil))) (by decide +kernel)
private theorem p6619123967 : Nat.Prime 6619123967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 2), (29, 1), (96469, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p96469 .nil))))) (by decide +kernel)
private theorem p6619124357 : Nat.Prime 6619124357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (223, 1), (283, 1), (2017, 1)]) (.cons p2 (.cons p13 (.cons p223 (.cons p283 (.cons p2017 .nil))))) (by decide +kernel)
private theorem row20338 : Covered 20338 20339 :=
  one (certified_pair (j:=20338) (d:=195) p6619123967 p6619124357 (by decide +kernel))
private theorem p141551 : Nat.Prime 141551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (19, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p149 .nil)))) (by decide +kernel)
private theorem p6619774067 : Nat.Prime 6619774067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (67, 1), (349, 1), (141551, 1)]) (.cons p2 (.cons p67 (.cons p349 (.cons p141551 .nil)))) (by decide +kernel)
private theorem p3110797 : Nat.Prime 3110797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (17, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p6619776017 : Nat.Prime 6619776017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (3110797, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p3110797 .nil)))) (by decide +kernel)
private theorem row20339 : Covered 20339 20340 :=
  one (certified_pair (j:=20339) (d:=975) p6619774067 p6619776017 (by decide +kernel))
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p22068083 : Nat.Prime 22068083 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (97, 1), (5987, 1)]) (.cons p2 (.cons p19 (.cons p97 (.cons p5987 .nil)))) (by decide +kernel)
private theorem p6620424901 : Nat.Prime 6620424901 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (22068083, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p22068083 .nil)))) (by decide +kernel)
private theorem p202757 : Nat.Prime 202757 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (293, 1)]) (.cons p2 (.cons p173 (.cons p293 .nil))) (by decide +kernel)
private theorem p1216543 : Nat.Prime 1216543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (202757, 1)]) (.cons p2 (.cons p3 (.cons p202757 .nil))) (by decide +kernel)
private theorem p6620427007 : Nat.Prime 6620427007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (907, 1), (1216543, 1)]) (.cons p2 (.cons p3 (.cons p907 (.cons p1216543 .nil)))) (by decide +kernel)
private theorem row20340 : Covered 20340 20341 :=
  one (certified_pair (j:=20340) (d:=1053) p6620424901 p6620427007 (by decide +kernel))
private theorem p11534977 : Nat.Prime 11534977 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (17, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p6621076799 : Nat.Prime 6621076799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (41, 1), (11534977, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p11534977 .nil)))) (by decide +kernel)
private theorem p338017 : Nat.Prime 338017 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p503 .nil)))) (by decide +kernel)
private theorem p6621076997 : Nat.Prime 6621076997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (83, 1), (338017, 1)]) (.cons p2 (.cons p59 (.cons p83 (.cons p338017 .nil)))) (by decide +kernel)
private theorem row20341 : Covered 20341 20342 :=
  one (certified_pair (j:=20341) (d:=99) p6621076799 p6621076997 (by decide +kernel))
private theorem p10169 : Nat.Prime 10169 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p24344587 : Nat.Prime 24344587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (10169, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p10169 .nil))))) (by decide +kernel)
private theorem p3310863833 : Nat.Prime 3310863833 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (24344587, 1)]) (.cons p2 (.cons p17 (.cons p24344587 .nil))) (by decide +kernel)
private theorem p6621727667 : Nat.Prime 6621727667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3310863833, 1)]) (.cons p2 (.cons p3310863833 .nil)) (by decide +kernel)
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6621728081 : Nat.Prime 6621728081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (1069, 1), (7039, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1069 (.cons p7039 .nil))))) (by decide +kernel)
private theorem row20342 : Covered 20342 20343 :=
  one (certified_pair (j:=20342) (d:=207) p6621727667 p6621728081 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p852301 : Nat.Prime 852301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p947 .nil)))) (by decide +kernel)
private theorem p6622378771 : Nat.Prime 6622378771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (37, 1), (852301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p852301 .nil)))))) (by decide +kernel)
private theorem p414313 : Nat.Prime 414313 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (61, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p283 .nil)))) (by decide +kernel)
private theorem p6622378993 : Nat.Prime 6622378993 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 3), (37, 1), (414313, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p414313 .nil)))) (by decide +kernel)
private theorem row20343 : Covered 20343 20344 :=
  one (certified_pair (j:=20343) (d:=111) p6622378771 p6622378993 (by decide +kernel))
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1162751 : Nat.Prime 1162751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (4651, 1)]) (.cons p2 (.cons p5 (.cons p4651 .nil))) (by decide +kernel)
private theorem p6623029697 : Nat.Prime 6623029697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (89, 1), (1162751, 1)]) (.cons p2 (.cons p89 (.cons p1162751 .nil))) (by decide +kernel)
private theorem p1628881 : Nat.Prime 1628881 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p617 .nil))))) (by decide +kernel)
private theorem p6623030147 : Nat.Prime 6623030147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (107, 1), (1628881, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p1628881 .nil)))) (by decide +kernel)
private theorem row20344 : Covered 20344 20345 :=
  one (certified_pair (j:=20344) (d:=225) p6623029697 p6623030147 (by decide +kernel))
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p44754601 : Nat.Prime 44754601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (11, 1), (6781, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p6781 .nil))))) (by decide +kernel)
private theorem p6623680949 : Nat.Prime 6623680949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (44754601, 1)]) (.cons p2 (.cons p37 (.cons p44754601 .nil))) (by decide +kernel)
private theorem p3069361 : Nat.Prime 3069361 :=
  certified_prime (a:=34) (f:=[(2, 4), (3, 3), (5, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p6623681039 : Nat.Prime 6623681039 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (13, 1), (83, 1), (3069361, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p3069361 .nil)))) (by decide +kernel)
private theorem row20345 : Covered 20345 20346 :=
  one (certified_pair (j:=20345) (d:=45) p6623680949 p6623681039 (by decide +kernel))
private theorem p71119 : Nat.Prime 71119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (439, 1)]) (.cons p2 (.cons p3 (.cons p439 .nil))) (by decide +kernel)
private theorem p284477 : Nat.Prime 284477 :=
  certified_prime (a:=2) (f:=[(2, 2), (71119, 1)]) (.cons p2 (.cons p71119 .nil)) (by decide +kernel)
private theorem p6624331423 : Nat.Prime 6624331423 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (3881, 1), (284477, 1)]) (.cons p2 (.cons p3 (.cons p3881 (.cons p284477 .nil)))) (by decide +kernel)
private theorem p464279 : Nat.Prime 464279 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (10093, 1)]) (.cons p2 (.cons p23 (.cons p10093 .nil))) (by decide +kernel)
private theorem p6624332773 : Nat.Prime 6624332773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (41, 1), (464279, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p464279 .nil))))) (by decide +kernel)
private theorem row20346 : Covered 20346 20347 :=
  one (certified_pair (j:=20346) (d:=675) p6624331423 p6624332773 (by decide +kernel))
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p27737 : Nat.Prime 27737 :=
  certified_prime (a:=3) (f:=[(2, 3), (3467, 1)]) (.cons p2 (.cons p3467 .nil)) (by decide +kernel)
private theorem p6624982451 : Nat.Prime 6624982451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (281, 1), (27737, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p281 (.cons p27737 .nil))))) (by decide +kernel)
private theorem p42433 : Nat.Prime 42433 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1442723 : Nat.Prime 1442723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (42433, 1)]) (.cons p2 (.cons p17 (.cons p42433 .nil))) (by decide +kernel)
private theorem p6624984017 : Nat.Prime 6624984017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (41, 1), (1442723, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p1442723 .nil)))) (by decide +kernel)
private theorem row20347 : Covered 20347 20348 :=
  one (certified_pair (j:=20347) (d:=783) p6624982451 p6624984017 (by decide +kernel))
private theorem p828204287 : Nat.Prime 828204287 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (23, 1), (67, 1), (2953, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p67 (.cons p2953 .nil)))))) (by decide +kernel)
private theorem p6625634297 : Nat.Prime 6625634297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (828204287, 1)]) (.cons p2 (.cons p828204287 .nil)) (by decide +kernel)
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p11093 : Nat.Prime 11093 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (59, 1)]) (.cons p2 (.cons p47 (.cons p59 .nil))) (by decide +kernel)
private theorem p887441 : Nat.Prime 887441 :=
  certified_prime (a:=17) (f:=[(2, 4), (5, 1), (11093, 1)]) (.cons p2 (.cons p5 (.cons p11093 .nil))) (by decide +kernel)
private theorem p6625634507 : Nat.Prime 6625634507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3733, 1), (887441, 1)]) (.cons p2 (.cons p3733 (.cons p887441 .nil))) (by decide +kernel)
private theorem row20348 : Covered 20348 20349 :=
  one (certified_pair (j:=20348) (d:=105) p6625634297 p6625634507 (by decide +kernel))
private theorem p1104380881 : Nat.Prime 1104380881 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (23, 1), (59, 1), (3391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p59 (.cons p3391 .nil)))))) (by decide +kernel)
private theorem p6626285287 : Nat.Prime 6626285287 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1104380881, 1)]) (.cons p2 (.cons p3 (.cons p1104380881 .nil))) (by decide +kernel)
private theorem p6626285917 : Nat.Prime 6626285917 :=
  certified_prime_with_fuel (fuel:=33) (a:=34) (f:=[(2, 2), (3, 1), (379, 1), (1021, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p1021 (.cons p1427 .nil))))) (by decide +kernel)
private theorem row20349 : Covered 20349 20350 :=
  one (certified_pair (j:=20349) (d:=315) p6626285287 p6626285917 (by decide +kernel))
private theorem p58979 : Nat.Prime 58979 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (797, 1)]) (.cons p2 (.cons p37 (.cons p797 .nil))) (by decide +kernel)
private theorem p117959 : Nat.Prime 117959 :=
  certified_prime (a:=7) (f:=[(2, 1), (58979, 1)]) (.cons p2 (.cons p58979 .nil)) (by decide +kernel)
private theorem p6626936621 : Nat.Prime 6626936621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 2), (117959, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p117959 .nil)))) (by decide +kernel)
private theorem p3313468523 : Nat.Prime 3313468523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (53, 1), (431, 1), (797, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p53 (.cons p431 (.cons p797 .nil)))))) (by decide +kernel)
private theorem p6626937047 : Nat.Prime 6626937047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3313468523, 1)]) (.cons p2 (.cons p3313468523 .nil)) (by decide +kernel)
private theorem row20350 : Covered 20350 20351 :=
  one (certified_pair (j:=20350) (d:=213) p6626936621 p6626937047 (by decide +kernel))
private theorem p48799 : Nat.Prime 48799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2711, 1)]) (.cons p2 (.cons p3 (.cons p2711 .nil))) (by decide +kernel)
private theorem p6627587387 : Nat.Prime 6627587387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (89, 1), (109, 1), (48799, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p109 (.cons p48799 .nil))))) (by decide +kernel)
private theorem p147937 : Nat.Prime 147937 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 .nil)))) (by decide +kernel)
private theorem p591749 : Nat.Prime 591749 :=
  certified_prime (a:=2) (f:=[(2, 2), (147937, 1)]) (.cons p2 (.cons p147937 .nil)) (by decide +kernel)
private theorem p828448601 : Nat.Prime 828448601 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 2), (7, 1), (591749, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p591749 .nil)))) (by decide +kernel)
private theorem p6627588809 : Nat.Prime 6627588809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (828448601, 1)]) (.cons p2 (.cons p828448601 .nil)) (by decide +kernel)
private theorem row20351 : Covered 20351 20352 :=
  one (certified_pair (j:=20351) (d:=711) p6627587387 p6627588809 (by decide +kernel))
private theorem p6628238641 : Nat.Prime 6628238641 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (353, 1), (8693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 (.cons p8693 .nil))))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p211873 : Nat.Prime 211873 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (2207, 1)]) (.cons p2 (.cons p3 (.cons p2207 .nil))) (by decide +kernel)
private theorem p1271239 : Nat.Prime 1271239 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (211873, 1)]) (.cons p2 (.cons p3 (.cons p211873 .nil))) (by decide +kernel)
private theorem p6628240147 : Nat.Prime 6628240147 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (79, 1), (1271239, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 (.cons p1271239 .nil))))) (by decide +kernel)
private theorem row20352 : Covered 20352 20353 :=
  one (certified_pair (j:=20352) (d:=753) p6628238641 p6628240147 (by decide +kernel))
private theorem p177101 : Nat.Prime 177101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p6628890431 : Nat.Prime 6628890431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (197, 1), (177101, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p197 (.cons p177101 .nil))))) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1112977 : Nat.Prime 1112977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (59, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p131 .nil)))) (by decide +kernel)
private theorem p6628891013 : Nat.Prime 6628891013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1489, 1), (1112977, 1)]) (.cons p2 (.cons p1489 (.cons p1112977 .nil))) (by decide +kernel)
private theorem row20353 : Covered 20353 20354 :=
  one (certified_pair (j:=20353) (d:=291) p6628890431 p6628891013 (by decide +kernel))
private theorem p18149 : Nat.Prime 18149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (349, 1)]) (.cons p2 (.cons p13 (.cons p349 .nil))) (by decide +kernel)
private theorem p2431967 : Nat.Prime 2431967 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (18149, 1)]) (.cons p2 (.cons p67 (.cons p18149 .nil))) (by decide +kernel)
private theorem p6629542043 : Nat.Prime 6629542043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (47, 1), (2431967, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p2431967 .nil)))) (by decide +kernel)
private theorem p132697 : Nat.Prime 132697 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 .nil)))) (by decide +kernel)
private theorem p6629542121 : Nat.Prime 6629542121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (1249, 1), (132697, 1)]) (.cons p2 (.cons p5 (.cons p1249 (.cons p132697 .nil)))) (by decide +kernel)
private theorem row20354 : Covered 20354 20355 :=
  one (certified_pair (j:=20354) (d:=39) p6629542043 p6629542121 (by decide +kernel))
private theorem p13567 : Nat.Prime 13567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p73668811 : Nat.Prime 73668811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1), (13567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p13567 .nil))))) (by decide +kernel)
private theorem p6630192991 : Nat.Prime 6630192991 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73668811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73668811 .nil)))) (by decide +kernel)
private theorem p20249 : Nat.Prime 20249 :=
  certified_prime (a:=3) (f:=[(2, 3), (2531, 1)]) (.cons p2 (.cons p2531 .nil)) (by decide +kernel)
private theorem p283487 : Nat.Prime 283487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (20249, 1)]) (.cons p2 (.cons p7 (.cons p20249 .nil))) (by decide +kernel)
private theorem p6630193957 : Nat.Prime 6630193957 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (1949, 1), (283487, 1)]) (.cons p2 (.cons p3 (.cons p1949 (.cons p283487 .nil)))) (by decide +kernel)
private theorem row20355 : Covered 20355 20356 :=
  one (certified_pair (j:=20355) (d:=483) p6630192991 p6630193957 (by decide +kernel))
private theorem p34297 : Nat.Prime 34297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p1429 .nil))) (by decide +kernel)
private theorem p6630844793 : Nat.Prime 6630844793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 3), (34297, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p34297 .nil)))) (by decide +kernel)
private theorem p492487 : Nat.Prime 492487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p195024853 : Nat.Prime 195024853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (492487, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p492487 .nil)))) (by decide +kernel)
private theorem p6630845003 : Nat.Prime 6630845003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (195024853, 1)]) (.cons p2 (.cons p17 (.cons p195024853 .nil))) (by decide +kernel)
private theorem row20356 : Covered 20356 20357 :=
  one (certified_pair (j:=20356) (d:=105) p6630844793 p6630845003 (by decide +kernel))
private theorem p11783 : Nat.Prime 11783 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p16553 : Nat.Prime 16553 :=
  certified_prime (a:=3) (f:=[(2, 3), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p6631495967 : Nat.Prime 6631495967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (11783, 1), (16553, 1)]) (.cons p2 (.cons p17 (.cons p11783 (.cons p16553 .nil)))) (by decide +kernel)
private theorem p6631496741 : Nat.Prime 6631496741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (53, 1), (197, 1), (2887, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p197 (.cons p2887 .nil)))))) (by decide +kernel)
private theorem row20357 : Covered 20357 20358 :=
  one (certified_pair (j:=20357) (d:=387) p6631495967 p6631496741 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p6632147617 : Nat.Prime 6632147617 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 1), (107, 1), (179, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p179 (.cons p3607 .nil))))) (by decide +kernel)
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p19889 : Nat.Prime 19889 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p159113 : Nat.Prime 159113 :=
  certified_prime (a:=3) (f:=[(2, 3), (19889, 1)]) (.cons p2 (.cons p19889 .nil)) (by decide +kernel)
private theorem p6632148067 : Nat.Prime 6632148067 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (3, 1), (6947, 1), (159113, 1)]) (.cons p2 (.cons p3 (.cons p6947 (.cons p159113 .nil)))) (by decide +kernel)
private theorem row20358 : Covered 20358 20359 :=
  one (certified_pair (j:=20358) (d:=225) p6632147617 p6632148067 (by decide +kernel))
private theorem p105517 : Nat.Prime 105517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (977, 1)]) (.cons p2 (.cons p3 (.cons p977 .nil))) (by decide +kernel)
private theorem p6632798621 : Nat.Prime 6632798621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (449, 1), (105517, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p449 (.cons p105517 .nil))))) (by decide +kernel)
private theorem p30994393 : Nat.Prime 30994393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 2), (13, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p821 .nil))))) (by decide +kernel)
private theorem p6632800103 : Nat.Prime 6632800103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (107, 1), (30994393, 1)]) (.cons p2 (.cons p107 (.cons p30994393 .nil))) (by decide +kernel)
private theorem row20359 : Covered 20359 20360 :=
  one (certified_pair (j:=20359) (d:=741) p6632798621 p6632800103 (by decide +kernel))
private theorem p2301683 : Nat.Prime 2301683 :=
  certified_prime (a:=2) (f:=[(2, 1), (727, 1), (1583, 1)]) (.cons p2 (.cons p727 (.cons p1583 .nil))) (by decide +kernel)
private theorem p6633450407 : Nat.Prime 6633450407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (131, 1), (2301683, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p2301683 .nil)))) (by decide +kernel)
private theorem p6633451421 : Nat.Prime 6633451421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (673, 1), (8353, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p673 (.cons p8353 .nil))))) (by decide +kernel)
private theorem row20360 : Covered 20360 20361 :=
  one (certified_pair (j:=20360) (d:=507) p6633450407 p6633451421 (by decide +kernel))
private theorem p2902057 : Nat.Prime 2902057 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (120919, 1)]) (.cons p2 (.cons p3 (.cons p120919 .nil))) (by decide +kernel)
private theorem p6634102303 : Nat.Prime 6634102303 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (127, 1), (2902057, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p2902057 .nil)))) (by decide +kernel)
private theorem p6634102693 : Nat.Prime 6634102693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (103, 1), (751, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p751 (.cons p1021 .nil)))))) (by decide +kernel)
private theorem row20361 : Covered 20361 20362 :=
  one (certified_pair (j:=20361) (d:=195) p6634102303 p6634102693 (by decide +kernel))
private theorem p222389 : Nat.Prime 222389 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (1049, 1)]) (.cons p2 (.cons p53 (.cons p1049 .nil))) (by decide +kernel)
private theorem p6634753427 : Nat.Prime 6634753427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (2131, 1), (222389, 1)]) (.cons p2 (.cons p7 (.cons p2131 (.cons p222389 .nil)))) (by decide +kernel)
private theorem p721169 : Nat.Prime 721169 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (47, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p137 .nil)))) (by decide +kernel)
private theorem p6634754801 : Nat.Prime 6634754801 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (23, 1), (721169, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p721169 .nil)))) (by decide +kernel)
private theorem row20362 : Covered 20362 20363 :=
  one (certified_pair (j:=20362) (d:=687) p6634753427 p6634754801 (by decide +kernel))
private theorem p81173 : Nat.Prime 81173 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (223, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p223 .nil)))) (by decide +kernel)
private theorem p1658851429 : Nat.Prime 1658851429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (131, 1), (81173, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p131 (.cons p81173 .nil))))) (by decide +kernel)
private theorem p6635405717 : Nat.Prime 6635405717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1658851429, 1)]) (.cons p2 (.cons p1658851429 .nil)) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1123883 : Nat.Prime 1123883 :=
  certified_prime (a:=2) (f:=[(2, 1), (269, 1), (2089, 1)]) (.cons p2 (.cons p269 (.cons p2089 .nil))) (by decide +kernel)
private theorem p13486597 : Nat.Prime 13486597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1123883, 1)]) (.cons p2 (.cons p3 (.cons p1123883 .nil))) (by decide +kernel)
private theorem p80919583 : Nat.Prime 80919583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13486597, 1)]) (.cons p2 (.cons p3 (.cons p13486597 .nil))) (by decide +kernel)
private theorem p6635405807 : Nat.Prime 6635405807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (80919583, 1)]) (.cons p2 (.cons p41 (.cons p80919583 .nil))) (by decide +kernel)
private theorem row20363 : Covered 20363 20364 :=
  one (certified_pair (j:=20363) (d:=45) p6635405717 p6635405807 (by decide +kernel))
private theorem p35449 : Nat.Prime 35449 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p1843349 : Nat.Prime 1843349 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (35449, 1)]) (.cons p2 (.cons p13 (.cons p35449 .nil))) (by decide +kernel)
private theorem p44240377 : Nat.Prime 44240377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1843349, 1)]) (.cons p2 (.cons p3 (.cons p1843349 .nil))) (by decide +kernel)
private theorem p6636056551 : Nat.Prime 6636056551 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (44240377, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p44240377 .nil)))) (by decide +kernel)
private theorem p86111 : Nat.Prime 86111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (79, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p109 .nil)))) (by decide +kernel)
private theorem p29105519 : Nat.Prime 29105519 :=
  certified_prime (a:=14) (f:=[(2, 1), (13, 2), (86111, 1)]) (.cons p2 (.cons p13 (.cons p86111 .nil))) (by decide +kernel)
private theorem p6636058333 : Nat.Prime 6636058333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (29105519, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29105519 .nil)))) (by decide +kernel)
private theorem row20364 : Covered 20364 20365 :=
  one (certified_pair (j:=20364) (d:=891) p6636056551 p6636058333 (by decide +kernel))
private theorem p60607 : Nat.Prime 60607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p6636708929 : Nat.Prime 6636708929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (29, 1), (59, 1), (60607, 1)]) (.cons p2 (.cons p29 (.cons p59 (.cons p60607 .nil)))) (by decide +kernel)
private theorem p292727 : Nat.Prime 292727 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (29, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p103 .nil)))) (by decide +kernel)
private theorem p2341817 : Nat.Prime 2341817 :=
  certified_prime (a:=3) (f:=[(2, 3), (292727, 1)]) (.cons p2 (.cons p292727 .nil)) (by decide +kernel)
private theorem p6636709379 : Nat.Prime 6636709379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (109, 1), (2341817, 1)]) (.cons p2 (.cons p13 (.cons p109 (.cons p2341817 .nil)))) (by decide +kernel)
private theorem row20365 : Covered 20365 20366 :=
  one (certified_pair (j:=20365) (d:=225) p6636708929 p6636709379 (by decide +kernel))
private theorem p4768219 : Nat.Prime 4768219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (41, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p41 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p1659340213 : Nat.Prime 1659340213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (4768219, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p4768219 .nil)))) (by decide +kernel)
private theorem p6637360853 : Nat.Prime 6637360853 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1659340213, 1)]) (.cons p2 (.cons p1659340213 .nil)) (by decide +kernel)
private theorem p47409721 : Nat.Prime 47409721 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (97, 1), (4073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p4073 .nil))))) (by decide +kernel)
private theorem p3318680471 : Nat.Prime 3318680471 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (7, 1), (47409721, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47409721 .nil)))) (by decide +kernel)
private theorem p6637360943 : Nat.Prime 6637360943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3318680471, 1)]) (.cons p2 (.cons p3318680471 .nil)) (by decide +kernel)
private theorem row20366 : Covered 20366 20367 :=
  one (certified_pair (j:=20366) (d:=45) p6637360853 p6637360943 (by decide +kernel))
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p10159 : Nat.Prime 10159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p1693 .nil))) (by decide +kernel)
private theorem p6638012509 : Nat.Prime 6638012509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (3203, 1), (10159, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3203 (.cons p10159 .nil))))) (by decide +kernel)
private theorem p147629 : Nat.Prime 147629 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (167, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p167 .nil)))) (by decide +kernel)
private theorem p295259 : Nat.Prime 295259 :=
  certified_prime (a:=2) (f:=[(2, 1), (147629, 1)]) (.cons p2 (.cons p147629 .nil)) (by decide +kernel)
private theorem p6638012839 : Nat.Prime 6638012839 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (1249, 1), (295259, 1)]) (.cons p2 (.cons p3 (.cons p1249 (.cons p295259 .nil)))) (by decide +kernel)
private theorem row20367 : Covered 20367 20368 :=
  one (certified_pair (j:=20367) (d:=165) p6638012509 p6638012839 (by decide +kernel))
private theorem p6638664341 : Nat.Prime 6638664341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (23, 2), (29, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p29 (.cons p281 .nil))))))) (by decide +kernel)
private theorem p23053 : Nat.Prime 23053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 .nil)))) (by decide +kernel)
private theorem p6638664623 : Nat.Prime 6638664623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (137, 1), (1051, 1), (23053, 1)]) (.cons p2 (.cons p137 (.cons p1051 (.cons p23053 .nil)))) (by decide +kernel)
private theorem row20368 : Covered 20368 20369 :=
  one (certified_pair (j:=20368) (d:=141) p6638664341 p6638664623 (by decide +kernel))
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p82991453 : Nat.Prime 82991453 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (127, 1), (7103, 1)]) (.cons p2 (.cons p23 (.cons p127 (.cons p7103 .nil)))) (by decide +kernel)
private theorem p6639316241 : Nat.Prime 6639316241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (82991453, 1)]) (.cons p2 (.cons p5 (.cons p82991453 .nil))) (by decide +kernel)
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p31024843 : Nat.Prime 31024843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1), (5701, 1)]) (.cons p2 (.cons p3 (.cons p907 (.cons p5701 .nil)))) (by decide +kernel)
private theorem p6639316403 : Nat.Prime 6639316403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (107, 1), (31024843, 1)]) (.cons p2 (.cons p107 (.cons p31024843 .nil))) (by decide +kernel)
private theorem row20369 : Covered 20369 20370 :=
  one (certified_pair (j:=20369) (d:=81) p6639316241 p6639316403 (by decide +kernel))
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p5320487 : Nat.Prime 5320487 :=
  certified_prime (a:=5) (f:=[(2, 1), (1487, 1), (1789, 1)]) (.cons p2 (.cons p1487 (.cons p1789 .nil))) (by decide +kernel)
private theorem p6639967777 : Nat.Prime 6639967777 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 1), (13, 1), (5320487, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5320487 .nil)))) (by decide +kernel)
private theorem p6639968611 : Nat.Prime 6639968611 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (677, 1), (9907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p677 (.cons p9907 .nil)))))) (by decide +kernel)
private theorem row20370 : Covered 20370 20371 :=
  one (certified_pair (j:=20370) (d:=417) p6639967777 p6639968611 (by decide +kernel))
private theorem p3316993 : Nat.Prime 3316993 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (7, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p617 .nil)))) (by decide +kernel)
private theorem p6640619987 : Nat.Prime 6640619987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (3316993, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p3316993 .nil))))) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p2643559 : Nat.Prime 2643559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (149, 1), (2957, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p2957 .nil)))) (by decide +kernel)
private theorem p6640620209 : Nat.Prime 6640620209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (157, 1), (2643559, 1)]) (.cons p2 (.cons p157 (.cons p2643559 .nil))) (by decide +kernel)
private theorem row20371 : Covered 20371 20372 :=
  one (certified_pair (j:=20371) (d:=111) p6640619987 p6640620209 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p882913 : Nat.Prime 882913 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (17, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p541 .nil)))) (by decide +kernel)
private theorem p6641271587 : Nat.Prime 6641271587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3761, 1), (882913, 1)]) (.cons p2 (.cons p3761 (.cons p882913 .nil))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p123169 : Nat.Prime 123169 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p6641272481 : Nat.Prime 6641272481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (337, 1), (123169, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p123169 .nil)))) (by decide +kernel)
private theorem row20372 : Covered 20372 20373 :=
  one (certified_pair (j:=20372) (d:=447) p6641271587 p6641272481 (by decide +kernel))
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p55829 : Nat.Prime 55829 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (821, 1)]) (.cons p2 (.cons p17 (.cons p821 .nil))) (by decide +kernel)
private theorem p111659 : Nat.Prime 111659 :=
  certified_prime (a:=2) (f:=[(2, 1), (55829, 1)]) (.cons p2 (.cons p55829 .nil)) (by decide +kernel)
private theorem p1106987327 : Nat.Prime 1106987327 :=
  certified_prime (a:=5) (f:=[(2, 1), (4957, 1), (111659, 1)]) (.cons p2 (.cons p4957 (.cons p111659 .nil))) (by decide +kernel)
private theorem p6641923963 : Nat.Prime 6641923963 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (1106987327, 1)]) (.cons p2 (.cons p3 (.cons p1106987327 .nil))) (by decide +kernel)
private theorem p207301 : Nat.Prime 207301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p691 .nil)))) (by decide +kernel)
private theorem p6641924041 : Nat.Prime 6641924041 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (89, 1), (207301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p207301 .nil))))) (by decide +kernel)
private theorem row20373 : Covered 20373 20374 :=
  one (certified_pair (j:=20373) (d:=39) p6641923963 p6641924041 (by decide +kernel))
private theorem p2298469 : Nat.Prime 2298469 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (17, 1), (19, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p593 .nil))))) (by decide +kernel)
private theorem p6642575411 : Nat.Prime 6642575411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 2), (2298469, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2298469 .nil)))) (by decide +kernel)
private theorem p20369 : Nat.Prime 20369 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (67, 1)]) (.cons p2 (.cons p19 (.cons p67 .nil))) (by decide +kernel)
private theorem p5255203 : Nat.Prime 5255203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (20369, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p20369 .nil)))) (by decide +kernel)
private theorem p6642576593 : Nat.Prime 6642576593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (79, 1), (5255203, 1)]) (.cons p2 (.cons p79 (.cons p5255203 .nil))) (by decide +kernel)
private theorem row20374 : Covered 20374 20375 :=
  one (certified_pair (j:=20374) (d:=591) p6642575411 p6642576593 (by decide +kernel))
private theorem p254257 : Nat.Prime 254257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (5297, 1)]) (.cons p2 (.cons p3 (.cons p5297 .nil))) (by decide +kernel)
private theorem p6643226897 : Nat.Prime 6643226897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (23, 1), (71, 1), (254257, 1)]) (.cons p2 (.cons p23 (.cons p71 (.cons p254257 .nil)))) (by decide +kernel)
private theorem p8179 : Nat.Prime 8179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p13537 : Nat.Prime 13537 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p81223 : Nat.Prime 81223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13537, 1)]) (.cons p2 (.cons p3 (.cons p13537 .nil))) (by decide +kernel)
private theorem p6643229171 : Nat.Prime 6643229171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (8179, 1), (81223, 1)]) (.cons p2 (.cons p5 (.cons p8179 (.cons p81223 .nil)))) (by decide +kernel)
private theorem row20375 : Covered 20375 20376 :=
  one (certified_pair (j:=20375) (d:=1137) p6643226897 p6643229171 (by decide +kernel))
private theorem p144709 : Nat.Prime 144709 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (31, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p389 .nil)))) (by decide +kernel)
private theorem p6643879609 : Nat.Prime 6643879609 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (1913, 1), (144709, 1)]) (.cons p2 (.cons p3 (.cons p1913 (.cons p144709 .nil)))) (by decide +kernel)
private theorem p32569 : Nat.Prime 32569 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 .nil)))) (by decide +kernel)
private theorem p6643880587 : Nat.Prime 6643880587 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (1619, 1), (32569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1619 (.cons p32569 .nil))))) (by decide +kernel)
private theorem row20376 : Covered 20376 20377 :=
  one (certified_pair (j:=20376) (d:=489) p6643879609 p6643880587 (by decide +kernel))
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p87428053 : Nat.Prime 87428053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (241, 1), (3359, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p3359 .nil)))) (by decide +kernel)
private theorem p6644532029 : Nat.Prime 6644532029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (87428053, 1)]) (.cons p2 (.cons p19 (.cons p87428053 .nil))) (by decide +kernel)
private theorem p17239 : Nat.Prime 17239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5757827 : Nat.Prime 5757827 :=
  certified_prime (a:=2) (f:=[(2, 1), (167, 1), (17239, 1)]) (.cons p2 (.cons p167 (.cons p17239 .nil))) (by decide +kernel)
private theorem p6644532359 : Nat.Prime 6644532359 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (577, 1), (5757827, 1)]) (.cons p2 (.cons p577 (.cons p5757827 .nil))) (by decide +kernel)
private theorem row20377 : Covered 20377 20378 :=
  one (certified_pair (j:=20377) (d:=165) p6644532029 p6644532359 (by decide +kernel))
private theorem p12613 : Nat.Prime 12613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p131713 : Nat.Prime 131713 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6645184277 : Nat.Prime 6645184277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (12613, 1), (131713, 1)]) (.cons p2 (.cons p12613 (.cons p131713 .nil))) (by decide +kernel)
private theorem p88799 : Nat.Prime 88799 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (1531, 1)]) (.cons p2 (.cons p29 (.cons p1531 .nil))) (by decide +kernel)
private theorem p6645184367 : Nat.Prime 6645184367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (31, 1), (71, 1), (88799, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p71 (.cons p88799 .nil))))) (by decide +kernel)
private theorem row20378 : Covered 20378 20379 :=
  one (certified_pair (j:=20378) (d:=45) p6645184277 p6645184367 (by decide +kernel))
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9377 : Nat.Prime 9377 :=
  certified_prime (a:=3) (f:=[(2, 5), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p6645836227 : Nat.Prime 6645836227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (6217, 1), (9377, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6217 (.cons p9377 .nil))))) (by decide +kernel)
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6645836737 : Nat.Prime 6645836737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 2), (7, 1), (11, 1), (29, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p5167 .nil)))))) (by decide +kernel)
private theorem row20379 : Covered 20379 20380 :=
  one (certified_pair (j:=20379) (d:=255) p6645836227 p6645836737 (by decide +kernel))
private theorem p322051 : Nat.Prime 322051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p113 .nil))))) (by decide +kernel)
private theorem p6646488539 : Nat.Prime 6646488539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (607, 1), (322051, 1)]) (.cons p2 (.cons p17 (.cons p607 (.cons p322051 .nil)))) (by decide +kernel)
private theorem p62467 : Nat.Prime 62467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p359 .nil)))) (by decide +kernel)
private theorem p830811101 : Nat.Prime 830811101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (19, 1), (62467, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p62467 .nil))))) (by decide +kernel)
private theorem p6646488809 : Nat.Prime 6646488809 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (830811101, 1)]) (.cons p2 (.cons p830811101 .nil)) (by decide +kernel)
private theorem row20380 : Covered 20380 20381 :=
  one (certified_pair (j:=20380) (d:=135) p6646488539 p6646488809 (by decide +kernel))
private theorem p46187 : Nat.Prime 46187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3299, 1)]) (.cons p2 (.cons p7 (.cons p3299 .nil))) (by decide +kernel)
private theorem p6647140667 : Nat.Prime 6647140667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (227, 1), (317, 1), (46187, 1)]) (.cons p2 (.cons p227 (.cons p317 (.cons p46187 .nil)))) (by decide +kernel)
private theorem p36125767 : Nat.Prime 36125767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (509, 1), (3943, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p3943 .nil)))) (by decide +kernel)
private theorem p6647141129 : Nat.Prime 6647141129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (36125767, 1)]) (.cons p2 (.cons p23 (.cons p36125767 .nil))) (by decide +kernel)
private theorem row20381 : Covered 20381 20382 :=
  one (certified_pair (j:=20381) (d:=231) p6647140667 p6647141129 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p27983 : Nat.Prime 27983 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (823, 1)]) (.cons p2 (.cons p17 (.cons p823 .nil))) (by decide +kernel)
private theorem p167899 : Nat.Prime 167899 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (27983, 1)]) (.cons p2 (.cons p3 (.cons p27983 .nil))) (by decide +kernel)
private theorem p6647793007 : Nat.Prime 6647793007 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (6599, 1), (167899, 1)]) (.cons p2 (.cons p3 (.cons p6599 (.cons p167899 .nil)))) (by decide +kernel)
private theorem p6647793301 : Nat.Prime 6647793301 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (41, 1), (257, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p257 (.cons p701 .nil)))))) (by decide +kernel)
private theorem row20382 : Covered 20382 20383 :=
  one (certified_pair (j:=20382) (d:=147) p6647793007 p6647793301 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6648444941 : Nat.Prime 6648444941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (181, 1), (683, 1), (2689, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p683 (.cons p2689 .nil))))) (by decide +kernel)
private theorem p14177 : Nat.Prime 14177 :=
  certified_prime (a:=3) (f:=[(2, 5), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p332422297 : Nat.Prime 332422297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (977, 1), (14177, 1)]) (.cons p2 (.cons p3 (.cons p977 (.cons p14177 .nil)))) (by decide +kernel)
private theorem p3324222971 : Nat.Prime 3324222971 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (332422297, 1)]) (.cons p2 (.cons p5 (.cons p332422297 .nil))) (by decide +kernel)
private theorem p6648445943 : Nat.Prime 6648445943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3324222971, 1)]) (.cons p2 (.cons p3324222971 .nil)) (by decide +kernel)
private theorem row20383 : Covered 20383 20384 :=
  one (certified_pair (j:=20383) (d:=501) p6648444941 p6648445943 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p6649097447 : Nat.Prime 6649097447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (109, 1), (127, 1), (137, 1), (1753, 1)]) (.cons p2 (.cons p109 (.cons p127 (.cons p137 (.cons p1753 .nil))))) (by decide +kernel)
private theorem p5731981 : Nat.Prime 5731981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (83, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p1151 .nil))))) (by decide +kernel)
private theorem p57319811 : Nat.Prime 57319811 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (5731981, 1)]) (.cons p2 (.cons p5 (.cons p5731981 .nil))) (by decide +kernel)
private theorem p6649098077 : Nat.Prime 6649098077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (57319811, 1)]) (.cons p2 (.cons p29 (.cons p57319811 .nil))) (by decide +kernel)
private theorem row20384 : Covered 20384 20385 :=
  one (certified_pair (j:=20384) (d:=315) p6649097447 p6649098077 (by decide +kernel))
private theorem p126923 : Nat.Prime 126923 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (3733, 1)]) (.cons p2 (.cons p17 (.cons p3733 .nil))) (by decide +kernel)
private theorem p6649749817 : Nat.Prime 6649749817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (59, 1), (126923, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 (.cons p126923 .nil))))) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p187687 : Nat.Prime 187687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (10427, 1)]) (.cons p2 (.cons p3 (.cons p10427 .nil))) (by decide +kernel)
private theorem p6649750411 : Nat.Prime 6649750411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1181, 1), (187687, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1181 (.cons p187687 .nil))))) (by decide +kernel)
private theorem row20385 : Covered 20385 20386 :=
  one (certified_pair (j:=20385) (d:=297) p6649749817 p6649750411 (by decide +kernel))
private theorem p49169 : Nat.Prime 49169 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (439, 1)]) (.cons p2 (.cons p7 (.cons p439 .nil))) (by decide +kernel)
private theorem p151145507 : Nat.Prime 151145507 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (53, 1), (49169, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p49169 .nil)))) (by decide +kernel)
private theorem p6650402309 : Nat.Prime 6650402309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (151145507, 1)]) (.cons p2 (.cons p11 (.cons p151145507 .nil))) (by decide +kernel)
private theorem p13763 : Nat.Prime 13763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (983, 1)]) (.cons p2 (.cons p7 (.cons p983 .nil))) (by decide +kernel)
private theorem p605573 : Nat.Prime 605573 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13763, 1)]) (.cons p2 (.cons p11 (.cons p13763 .nil))) (by decide +kernel)
private theorem p6650402687 : Nat.Prime 6650402687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 2), (19, 1), (605573, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p605573 .nil)))) (by decide +kernel)
private theorem row20386 : Covered 20386 20387 :=
  one (certified_pair (j:=20386) (d:=189) p6650402309 p6650402687 (by decide +kernel))
private theorem p6651054797 : Nat.Prime 6651054797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (113, 1), (997, 1), (14759, 1)]) (.cons p2 (.cons p113 (.cons p997 (.cons p14759 .nil)))) (by decide +kernel)
private theorem p83357 : Nat.Prime 83357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (229, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p229 .nil)))) (by decide +kernel)
private theorem p6651055031 : Nat.Prime 6651055031 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (79, 1), (101, 1), (83357, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p101 (.cons p83357 .nil))))) (by decide +kernel)
private theorem row20387 : Covered 20387 20388 :=
  one (certified_pair (j:=20387) (d:=117) p6651054797 p6651055031 (by decide +kernel))
private theorem p9181 : Nat.Prime 9181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p91811 : Nat.Prime 91811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (9181, 1)]) (.cons p2 (.cons p5 (.cons p9181 .nil))) (by decide +kernel)
private theorem p6651706951 : Nat.Prime 6651706951 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (23, 1), (91811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p91811 .nil)))))) (by decide +kernel)
private theorem p17431 : Nat.Prime 17431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 .nil))))) (by decide +kernel)
private theorem p174311 : Nat.Prime 174311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17431, 1)]) (.cons p2 (.cons p5 (.cons p17431 .nil))) (by decide +kernel)
private theorem p554308981 : Nat.Prime 554308981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (53, 1), (174311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p174311 .nil))))) (by decide +kernel)
private theorem p6651707773 : Nat.Prime 6651707773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (554308981, 1)]) (.cons p2 (.cons p3 (.cons p554308981 .nil))) (by decide +kernel)
private theorem row20388 : Covered 20388 20389 :=
  one (certified_pair (j:=20388) (d:=411) p6651706951 p6651707773 (by decide +kernel))
private theorem p14849017 : Nat.Prime 14849017 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (13, 2), (523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p523 .nil))))) (by decide +kernel)
private theorem p6652359617 : Nat.Prime 6652359617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (14849017, 1)]) (.cons p2 (.cons p7 (.cons p14849017 .nil))) (by decide +kernel)
private theorem p936161 : Nat.Prime 936161 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (5851, 1)]) (.cons p2 (.cons p5 (.cons p5851 .nil))) (by decide +kernel)
private theorem p6652360067 : Nat.Prime 6652360067 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (17, 1), (19, 1), (936161, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p936161 .nil))))) (by decide +kernel)
private theorem row20389 : Covered 20389 20390 :=
  one (certified_pair (j:=20389) (d:=225) p6652359617 p6652360067 (by decide +kernel))
private theorem p8894401 : Nat.Prime 8894401 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 2), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p109 .nil))))) (by decide +kernel)
private theorem p6653011949 : Nat.Prime 6653011949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (8894401, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p8894401 .nil)))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p21283 : Nat.Prime 21283 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (3547, 1)]) (.cons p2 (.cons p3 (.cons p3547 .nil))) (by decide +kernel)
private theorem p85133 : Nat.Prime 85133 :=
  certified_prime (a:=2) (f:=[(2, 2), (21283, 1)]) (.cons p2 (.cons p21283 .nil)) (by decide +kernel)
private theorem p170267 : Nat.Prime 170267 :=
  certified_prime (a:=2) (f:=[(2, 1), (85133, 1)]) (.cons p2 (.cons p85133 .nil)) (by decide +kernel)
private theorem p6653012759 : Nat.Prime 6653012759 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (2791, 1), (170267, 1)]) (.cons p2 (.cons p7 (.cons p2791 (.cons p170267 .nil)))) (by decide +kernel)
private theorem row20390 : Covered 20390 20391 :=
  one (certified_pair (j:=20390) (d:=405) p6653011949 p6653012759 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p12757 : Nat.Prime 12757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p306169 : Nat.Prime 306169 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (12757, 1)]) (.cons p2 (.cons p3 (.cons p12757 .nil))) (by decide +kernel)
private theorem p6653664709 : Nat.Prime 6653664709 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (1811, 1), (306169, 1)]) (.cons p2 (.cons p3 (.cons p1811 (.cons p306169 .nil)))) (by decide +kernel)
private theorem p1337689 : Nat.Prime 1337689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (11, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p563 .nil)))) (by decide +kernel)
private theorem p6653665087 : Nat.Prime 6653665087 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (829, 1), (1337689, 1)]) (.cons p2 (.cons p3 (.cons p829 (.cons p1337689 .nil)))) (by decide +kernel)
private theorem row20391 : Covered 20391 20392 :=
  one (certified_pair (j:=20391) (d:=189) p6653664709 p6653665087 (by decide +kernel))
private theorem p8831 : Nat.Prime 8831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p883 .nil))) (by decide +kernel)
private theorem p6977 : Nat.Prime 6977 :=
  certified_prime (a:=3) (f:=[(2, 6), (109, 1)]) (.cons p2 (.cons p109 .nil)) (by decide +kernel)
private theorem p376759 : Nat.Prime 376759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (6977, 1)]) (.cons p2 (.cons p3 (.cons p6977 .nil))) (by decide +kernel)
private theorem p6654317459 : Nat.Prime 6654317459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (8831, 1), (376759, 1)]) (.cons p2 (.cons p8831 (.cons p376759 .nil))) (by decide +kernel)
private theorem p9871 : Nat.Prime 9871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p6654317489 : Nat.Prime 6654317489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (463, 1), (9871, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p463 (.cons p9871 .nil))))) (by decide +kernel)
private theorem row20392 : Covered 20392 20393 :=
  one (certified_pair (j:=20392) (d:=15) p6654317459 p6654317489 (by decide +kernel))
private theorem p86491 : Nat.Prime 86491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (31, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1037893 : Nat.Prime 1037893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (86491, 1)]) (.cons p2 (.cons p3 (.cons p86491 .nil))) (by decide +kernel)
private theorem p6654969917 : Nat.Prime 6654969917 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (229, 1), (1037893, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p1037893 .nil)))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p6654970247 : Nat.Prime 6654970247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (113, 1), (1097, 1), (1579, 1)]) (.cons p2 (.cons p17 (.cons p113 (.cons p1097 (.cons p1579 .nil))))) (by decide +kernel)
private theorem row20393 : Covered 20393 20394 :=
  one (certified_pair (j:=20393) (d:=165) p6654969917 p6654970247 (by decide +kernel))
private theorem p11173 : Nat.Prime 11173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p111731 : Nat.Prime 111731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11173, 1)]) (.cons p2 (.cons p5 (.cons p11173 .nil))) (by decide +kernel)
private theorem p223463 : Nat.Prime 223463 :=
  certified_prime (a:=5) (f:=[(2, 1), (111731, 1)]) (.cons p2 (.cons p111731 .nil)) (by decide +kernel)
private theorem p6655621993 : Nat.Prime 6655621993 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (73, 1), (223463, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p223463 .nil))))) (by decide +kernel)
private theorem p129361 : Nat.Prime 129361 :=
  certified_prime (a:=52) (f:=[(2, 4), (3, 1), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p6655623451 : Nat.Prime 6655623451 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 2), (7, 3), (129361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p129361 .nil))))) (by decide +kernel)
private theorem row20394 : Covered 20394 20395 :=
  one (certified_pair (j:=20394) (d:=729) p6655621993 p6655623451 (by decide +kernel))
private theorem p23909 : Nat.Prime 23909 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (139, 1)]) (.cons p2 (.cons p43 (.cons p139 .nil))) (by decide +kernel)
private theorem p717271 : Nat.Prime 717271 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (23909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23909 .nil)))) (by decide +kernel)
private theorem p6656274881 : Nat.Prime 6656274881 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 6), (5, 1), (29, 1), (717271, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p717271 .nil)))) (by decide +kernel)
private theorem p13499 : Nat.Prime 13499 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (397, 1)]) (.cons p2 (.cons p17 (.cons p397 .nil))) (by decide +kernel)
private theorem p35221 : Nat.Prime 35221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p587 .nil)))) (by decide +kernel)
private theorem p6656275907 : Nat.Prime 6656275907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13499, 1), (35221, 1)]) (.cons p2 (.cons p7 (.cons p13499 (.cons p35221 .nil)))) (by decide +kernel)
private theorem row20395 : Covered 20395 20396 :=
  one (certified_pair (j:=20395) (d:=513) p6656274881 p6656275907 (by decide +kernel))
private theorem p18311 : Nat.Prime 18311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1831, 1)]) (.cons p2 (.cons p5 (.cons p1831 .nil))) (by decide +kernel)
private theorem p90887 : Nat.Prime 90887 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1567, 1)]) (.cons p2 (.cons p29 (.cons p1567 .nil))) (by decide +kernel)
private theorem p6656927429 : Nat.Prime 6656927429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (18311, 1), (90887, 1)]) (.cons p2 (.cons p18311 (.cons p90887 .nil))) (by decide +kernel)
private theorem p18043 : Nat.Prime 18043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p97 .nil)))) (by decide +kernel)
private theorem p23059 : Nat.Prime 23059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p92237 : Nat.Prime 92237 :=
  certified_prime (a:=2) (f:=[(2, 2), (23059, 1)]) (.cons p2 (.cons p23059 .nil)) (by decide +kernel)
private theorem p3328464383 : Nat.Prime 3328464383 :=
  certified_prime (a:=5) (f:=[(2, 1), (18043, 1), (92237, 1)]) (.cons p2 (.cons p18043 (.cons p92237 .nil))) (by decide +kernel)
private theorem p6656928767 : Nat.Prime 6656928767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3328464383, 1)]) (.cons p2 (.cons p3328464383 .nil)) (by decide +kernel)
private theorem row20396 : Covered 20396 20397 :=
  one (certified_pair (j:=20396) (d:=669) p6656927429 p6656928767 (by decide +kernel))
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p152837 : Nat.Prime 152837 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (2011, 1)]) (.cons p2 (.cons p19 (.cons p2011 .nil))) (by decide +kernel)
private theorem p6724829 : Nat.Prime 6724829 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (152837, 1)]) (.cons p2 (.cons p11 (.cons p152837 .nil))) (by decide +kernel)
private theorem p6657580711 : Nat.Prime 6657580711 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (6724829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p6724829 .nil))))) (by decide +kernel)
private theorem p6657580957 : Nat.Prime 6657580957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (31, 1), (389, 1), (3539, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p389 (.cons p3539 .nil)))))) (by decide +kernel)
private theorem row20397 : Covered 20397 20398 :=
  one (certified_pair (j:=20397) (d:=123) p6657580711 p6657580957 (by decide +kernel))
private theorem p45604337 : Nat.Prime 45604337 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (167663, 1)]) (.cons p2 (.cons p17 (.cons p167663 .nil))) (by decide +kernel)
private theorem p6658233203 : Nat.Prime 6658233203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (73, 1), (45604337, 1)]) (.cons p2 (.cons p73 (.cons p45604337 .nil))) (by decide +kernel)
private theorem p50441 : Nat.Prime 50441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p302647 : Nat.Prime 302647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (50441, 1)]) (.cons p2 (.cons p3 (.cons p50441 .nil))) (by decide +kernel)
private theorem p6658234001 : Nat.Prime 6658234001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 3), (11, 1), (302647, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p302647 .nil)))) (by decide +kernel)
private theorem row20398 : Covered 20398 20399 :=
  one (certified_pair (j:=20398) (d:=399) p6658233203 p6658234001 (by decide +kernel))
private theorem p39023 : Nat.Prime 39023 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (179, 1)]) (.cons p2 (.cons p109 (.cons p179 .nil))) (by decide +kernel)
private theorem p8428969 : Nat.Prime 8428969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (39023, 1)]) (.cons p2 (.cons p3 (.cons p39023 .nil))) (by decide +kernel)
private theorem p6658885511 : Nat.Prime 6658885511 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (79, 1), (8428969, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p8428969 .nil)))) (by decide +kernel)
private theorem p38714461 : Nat.Prime 38714461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (607, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p607 (.cons p1063 .nil))))) (by decide +kernel)
private theorem p6658887293 : Nat.Prime 6658887293 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (43, 1), (38714461, 1)]) (.cons p2 (.cons p43 (.cons p38714461 .nil))) (by decide +kernel)
private theorem row20399 : Covered 20399 20400 :=
  one (certified_pair (j:=20399) (d:=891) p6658885511 p6658887293 (by decide +kernel))
private theorem p10570697 : Nat.Prime 10570697 :=
  certified_prime (a:=3) (f:=[(2, 3), (587, 1), (2251, 1)]) (.cons p2 (.cons p587 (.cons p2251 .nil))) (by decide +kernel)
private theorem p6659539111 : Nat.Prime 6659539111 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (10570697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p10570697 .nil))))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p8597 : Nat.Prime 8597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p307 .nil))) (by decide +kernel)
private theorem p68777 : Nat.Prime 68777 :=
  certified_prime (a:=3) (f:=[(2, 3), (8597, 1)]) (.cons p2 (.cons p8597 .nil)) (by decide +kernel)
private theorem p6659539357 : Nat.Prime 6659539357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (8069, 1), (68777, 1)]) (.cons p2 (.cons p3 (.cons p8069 (.cons p68777 .nil)))) (by decide +kernel)
private theorem row20400 : Covered 20400 20401 :=
  one (certified_pair (j:=20400) (d:=123) p6659539111 p6659539357 (by decide +kernel))
private theorem p302791 : Nat.Prime 302791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (10093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10093 .nil)))) (by decide +kernel)
private theorem p5450239 : Nat.Prime 5450239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (302791, 1)]) (.cons p2 (.cons p3 (.cons p302791 .nil))) (by decide +kernel)
private theorem p6660192059 : Nat.Prime 6660192059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (47, 1), (5450239, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p5450239 .nil)))) (by decide +kernel)
private theorem p3767077 : Nat.Prime 3767077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (269, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p389 .nil)))) (by decide +kernel)
private theorem p6660192137 : Nat.Prime 6660192137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (17, 1), (3767077, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p3767077 .nil)))) (by decide +kernel)
private theorem row20401 : Covered 20401 20402 :=
  one (certified_pair (j:=20401) (d:=39) p6660192059 p6660192137 (by decide +kernel))
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p233993 : Nat.Prime 233993 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (2659, 1)]) (.cons p2 (.cons p11 (.cons p2659 .nil))) (by decide +kernel)
private theorem p6660844739 : Nat.Prime 6660844739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (331, 1), (233993, 1)]) (.cons p2 (.cons p43 (.cons p331 (.cons p233993 .nil)))) (by decide +kernel)
private theorem p6660845249 : Nat.Prime 6660845249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (109, 1), (821, 1), (1163, 1)]) (.cons p2 (.cons p109 (.cons p821 (.cons p1163 .nil)))) (by decide +kernel)
private theorem row20402 : Covered 20402 20403 :=
  one (certified_pair (j:=20402) (d:=255) p6660844739 p6660845249 (by decide +kernel))
private theorem p192251 : Nat.Prime 192251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p6661497151 : Nat.Prime 6661497151 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (192251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p192251 .nil)))))) (by decide +kernel)
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p92413 : Nat.Prime 92413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p151 .nil)))) (by decide +kernel)
private theorem p6661498693 : Nat.Prime 6661498693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (6007, 1), (92413, 1)]) (.cons p2 (.cons p3 (.cons p6007 (.cons p92413 .nil)))) (by decide +kernel)
private theorem row20403 : Covered 20403 20404 :=
  one (certified_pair (j:=20403) (d:=771) p6661497151 p6661498693 (by decide +kernel))
private theorem p7675289 : Nat.Prime 7675289 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (137, 1), (149, 1)]) (.cons p2 (.cons p47 (.cons p137 (.cons p149 .nil)))) (by decide +kernel)
private theorem p475867919 : Nat.Prime 475867919 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (7675289, 1)]) (.cons p2 (.cons p31 (.cons p7675289 .nil))) (by decide +kernel)
private theorem p6662150867 : Nat.Prime 6662150867 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (475867919, 1)]) (.cons p2 (.cons p7 (.cons p475867919 .nil))) (by decide +kernel)
private theorem p6662150897 : Nat.Prime 6662150897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (67, 1), (79, 1), (97, 1), (811, 1)]) (.cons p2 (.cons p67 (.cons p79 (.cons p97 (.cons p811 .nil))))) (by decide +kernel)
private theorem row20404 : Covered 20404 20405 :=
  one (certified_pair (j:=20404) (d:=15) p6662150867 p6662150897 (by decide +kernel))
private theorem p12503 : Nat.Prime 12503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1525367 : Nat.Prime 1525367 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (12503, 1)]) (.cons p2 (.cons p61 (.cons p12503 .nil))) (by decide +kernel)
private theorem p128130829 : Nat.Prime 128130829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (1525367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1525367 .nil)))) (by decide +kernel)
private theorem p6662803109 : Nat.Prime 6662803109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (128130829, 1)]) (.cons p2 (.cons p13 (.cons p128130829 .nil))) (by decide +kernel)
private theorem p475914617 : Nat.Prime 475914617 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1), (233, 1), (1949, 1)]) (.cons p2 (.cons p131 (.cons p233 (.cons p1949 .nil)))) (by decide +kernel)
private theorem p6662804639 : Nat.Prime 6662804639 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (475914617, 1)]) (.cons p2 (.cons p7 (.cons p475914617 .nil))) (by decide +kernel)
private theorem row20405 : Covered 20405 20406 :=
  one (certified_pair (j:=20405) (d:=765) p6662803109 p6662804639 (by decide +kernel))
private theorem p115781 : Nat.Prime 115781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p827 .nil)))) (by decide +kernel)
private theorem p231563 : Nat.Prime 231563 :=
  certified_prime (a:=2) (f:=[(2, 1), (115781, 1)]) (.cons p2 (.cons p115781 .nil)) (by decide +kernel)
private theorem p6663456889 : Nat.Prime 6663456889 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (109, 1), (231563, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 (.cons p231563 .nil))))) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p10477133 : Nat.Prime 10477133 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1), (4447, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p4447 .nil)))) (by decide +kernel)
private theorem p20954267 : Nat.Prime 20954267 :=
  certified_prime (a:=2) (f:=[(2, 1), (10477133, 1)]) (.cons p2 (.cons p10477133 .nil)) (by decide +kernel)
private theorem p6663456907 : Nat.Prime 6663456907 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (20954267, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p20954267 .nil)))) (by decide +kernel)
private theorem row20406 : Covered 20406 20407 :=
  one (certified_pair (j:=20406) (d:=9) p6663456889 p6663456907 (by decide +kernel))
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p26371 : Nat.Prime 26371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p6664109927 : Nat.Prime 6664109927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (4357, 1), (26371, 1)]) (.cons p2 (.cons p29 (.cons p4357 (.cons p26371 .nil)))) (by decide +kernel)
private theorem p30291409 : Nat.Prime 30291409 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 6), (7, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p6664109981 : Nat.Prime 6664109981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (30291409, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p30291409 .nil)))) (by decide +kernel)
private theorem row20407 : Covered 20407 20408 :=
  one (certified_pair (j:=20407) (d:=27) p6664109927 p6664109981 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p6664762961 : Nat.Prime 6664762961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (1223, 1), (4007, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1223 (.cons p4007 .nil))))) (by decide +kernel)
private theorem p838757 : Nat.Prime 838757 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1), (757, 1)]) (.cons p2 (.cons p277 (.cons p757 .nil))) (by decide +kernel)
private theorem p6664763123 : Nat.Prime 6664763123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (137, 1), (838757, 1)]) (.cons p2 (.cons p29 (.cons p137 (.cons p838757 .nil)))) (by decide +kernel)
private theorem row20408 : Covered 20408 20409 :=
  one (certified_pair (j:=20408) (d:=81) p6664762961 p6664763123 (by decide +kernel))
private theorem p46287611 : Nat.Prime 46287611 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (19, 1), (179, 1), (1361, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p179 (.cons p1361 .nil))))) (by decide +kernel)
private theorem p555451333 : Nat.Prime 555451333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (46287611, 1)]) (.cons p2 (.cons p3 (.cons p46287611 .nil))) (by decide +kernel)
private theorem p6665415997 : Nat.Prime 6665415997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (555451333, 1)]) (.cons p2 (.cons p3 (.cons p555451333 .nil))) (by decide +kernel)
private theorem p6665416327 : Nat.Prime 6665416327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (491, 1), (17539, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p491 (.cons p17539 .nil))))) (by decide +kernel)
private theorem row20409 : Covered 20409 20410 :=
  one (certified_pair (j:=20409) (d:=165) p6665415997 p6665416327 (by decide +kernel))
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p8609 : Nat.Prime 8609 :=
  certified_prime (a:=3) (f:=[(2, 5), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p6666069227 : Nat.Prime 6666069227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (191, 1), (2027, 1), (8609, 1)]) (.cons p2 (.cons p191 (.cons p2027 (.cons p8609 .nil)))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p305783 : Nat.Prime 305783 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (3253, 1)]) (.cons p2 (.cons p47 (.cons p3253 .nil))) (by decide +kernel)
private theorem p6666069401 : Nat.Prime 6666069401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (109, 1), (305783, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p305783 .nil)))) (by decide +kernel)
private theorem row20410 : Covered 20410 20411 :=
  one (certified_pair (j:=20410) (d:=87) p6666069227 p6666069401 (by decide +kernel))
private theorem p45959 : Nat.Prime 45959 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (2089, 1)]) (.cons p2 (.cons p11 (.cons p2089 .nil))) (by decide +kernel)
private theorem p6666720623 : Nat.Prime 6666720623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (41, 1), (61, 1), (45959, 1)]) (.cons p2 (.cons p29 (.cons p41 (.cons p61 (.cons p45959 .nil))))) (by decide +kernel)
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p214309 : Nat.Prime 214309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5953, 1)]) (.cons p2 (.cons p3 (.cons p5953 .nil))) (by decide +kernel)
private theorem p6666724373 : Nat.Prime 6666724373 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (101, 1), (214309, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p101 (.cons p214309 .nil))))) (by decide +kernel)
private theorem row20411 : Covered 20411 20412 :=
  one (certified_pair (j:=20411) (d:=1875) p6666720623 p6666724373 (by decide +kernel))
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12983 : Nat.Prime 12983 :=
  certified_prime (a:=5) (f:=[(2, 1), (6491, 1)]) (.cons p2 (.cons p6491 .nil)) (by decide +kernel)
private theorem p77899 : Nat.Prime 77899 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (12983, 1)]) (.cons p2 (.cons p3 (.cons p12983 .nil))) (by decide +kernel)
private theorem p6667375411 : Nat.Prime 6667375411 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (317, 1), (77899, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 (.cons p77899 .nil))))) (by decide +kernel)
private theorem p19843381 : Nat.Prime 19843381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 6), (5, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p6667376017 : Nat.Prime 6667376017 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 4), (3, 1), (7, 1), (19843381, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19843381 .nil)))) (by decide +kernel)
private theorem row20412 : Covered 20412 20413 :=
  one (certified_pair (j:=20412) (d:=303) p6667375411 p6667376017 (by decide +kernel))
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p6668028683 : Nat.Prime 6668028683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (19, 1), (1499, 1), (2389, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1499 (.cons p2389 .nil))))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p116411 : Nat.Prime 116411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p931289 : Nat.Prime 931289 :=
  certified_prime (a:=3) (f:=[(2, 3), (116411, 1)]) (.cons p2 (.cons p116411 .nil)) (by decide +kernel)
private theorem p6668029241 : Nat.Prime 6668029241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (179, 1), (931289, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p931289 .nil)))) (by decide +kernel)
private theorem row20413 : Covered 20413 20414 :=
  one (certified_pair (j:=20413) (d:=279) p6668028683 p6668029241 (by decide +kernel))
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p42206849 : Nat.Prime 42206849 :=
  certified_prime (a:=3) (f:=[(2, 7), (73, 1), (4517, 1)]) (.cons p2 (.cons p73 (.cons p4517 .nil))) (by decide +kernel)
private theorem p6668682143 : Nat.Prime 6668682143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (79, 1), (42206849, 1)]) (.cons p2 (.cons p79 (.cons p42206849 .nil))) (by decide +kernel)
private theorem p4387291 : Nat.Prime 4387291 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (43, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p43 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p333434117 : Nat.Prime 333434117 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (4387291, 1)]) (.cons p2 (.cons p19 (.cons p4387291 .nil))) (by decide +kernel)
private theorem p6668682341 : Nat.Prime 6668682341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (333434117, 1)]) (.cons p2 (.cons p5 (.cons p333434117 .nil))) (by decide +kernel)
private theorem row20414 : Covered 20414 20415 :=
  one (certified_pair (j:=20414) (d:=99) p6668682143 p6668682341 (by decide +kernel))
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p11213 : Nat.Prime 11213 :=
  certified_prime (a:=2) (f:=[(2, 2), (2803, 1)]) (.cons p2 (.cons p2803 .nil)) (by decide +kernel)
private theorem p99131 : Nat.Prime 99131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (23, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p431 .nil)))) (by decide +kernel)
private theorem p6669335419 : Nat.Prime 6669335419 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (11213, 1), (99131, 1)]) (.cons p2 (.cons p3 (.cons p11213 (.cons p99131 .nil)))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p6669335689 : Nat.Prime 6669335689 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 3), (3, 1), (17, 1), (3079, 1), (5309, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3079 (.cons p5309 .nil))))) (by decide +kernel)
private theorem row20415 : Covered 20415 20416 :=
  one (certified_pair (j:=20415) (d:=135) p6669335419 p6669335689 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p196176139 : Nat.Prime 196176139 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (101, 1), (127, 1), (2549, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p127 (.cons p2549 .nil))))) (by decide +kernel)
private theorem p6669988727 : Nat.Prime 6669988727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (196176139, 1)]) (.cons p2 (.cons p17 (.cons p196176139 .nil))) (by decide +kernel)
private theorem p330787 : Nat.Prime 330787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p47 .nil))))) (by decide +kernel)
private theorem p6669989069 : Nat.Prime 6669989069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (71, 2), (330787, 1)]) (.cons p2 (.cons p71 (.cons p330787 .nil))) (by decide +kernel)
private theorem row20416 : Covered 20416 20417 :=
  one (certified_pair (j:=20416) (d:=171) p6669988727 p6669989069 (by decide +kernel))
private theorem p151937 : Nat.Prime 151937 :=
  certified_prime (a:=3) (f:=[(2, 7), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p6670642049 : Nat.Prime 6670642049 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (7, 3), (151937, 1)]) (.cons p2 (.cons p7 (.cons p151937 .nil))) (by decide +kernel)
private theorem p878641 : Nat.Prime 878641 :=
  certified_prime (a:=41) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p523 .nil))))) (by decide +kernel)
private theorem p256563173 : Nat.Prime 256563173 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (878641, 1)]) (.cons p2 (.cons p73 (.cons p878641 .nil))) (by decide +kernel)
private theorem p6670642499 : Nat.Prime 6670642499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (256563173, 1)]) (.cons p2 (.cons p13 (.cons p256563173 .nil))) (by decide +kernel)
private theorem row20417 : Covered 20417 20418 :=
  one (certified_pair (j:=20417) (d:=225) p6670642049 p6670642499 (by decide +kernel))
private theorem p55823 : Nat.Prime 55823 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p113 .nil)))) (by decide +kernel)
private theorem p48342719 : Nat.Prime 48342719 :=
  certified_prime (a:=17) (f:=[(2, 1), (433, 1), (55823, 1)]) (.cons p2 (.cons p433 (.cons p55823 .nil))) (by decide +kernel)
private theorem p6671295223 : Nat.Prime 6671295223 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (48342719, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p48342719 .nil)))) (by decide +kernel)
private theorem p6671296141 : Nat.Prime 6671296141 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (41, 1), (653, 1), (4153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p653 (.cons p4153 .nil)))))) (by decide +kernel)
private theorem row20418 : Covered 20418 20419 :=
  one (certified_pair (j:=20418) (d:=459) p6671295223 p6671296141 (by decide +kernel))
private theorem p20809 : Nat.Prime 20809 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p9613759 : Nat.Prime 9613759 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (20809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p20809 .nil))))) (by decide +kernel)
private theorem p6671948747 : Nat.Prime 6671948747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (347, 1), (9613759, 1)]) (.cons p2 (.cons p347 (.cons p9613759 .nil))) (by decide +kernel)
private theorem p6671949497 : Nat.Prime 6671949497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (29, 1), (151, 1), (227, 1), (839, 1)]) (.cons p2 (.cons p29 (.cons p151 (.cons p227 (.cons p839 .nil))))) (by decide +kernel)
private theorem row20419 : Covered 20419 20420 :=
  one (certified_pair (j:=20419) (d:=375) p6671948747 p6671949497 (by decide +kernel))
private theorem p11071 : Nat.Prime 11071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p60271 : Nat.Prime 60271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 .nil))))) (by decide +kernel)
private theorem p6672602411 : Nat.Prime 6672602411 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11071, 1), (60271, 1)]) (.cons p2 (.cons p5 (.cons p11071 (.cons p60271 .nil)))) (by decide +kernel)
private theorem p83911 : Nat.Prime 83911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2797 .nil)))) (by decide +kernel)
private theorem p119153621 : Nat.Prime 119153621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (71, 1), (83911, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p83911 .nil)))) (by decide +kernel)
private theorem p6672602777 : Nat.Prime 6672602777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (119153621, 1)]) (.cons p2 (.cons p7 (.cons p119153621 .nil))) (by decide +kernel)
private theorem row20420 : Covered 20420 20421 :=
  one (certified_pair (j:=20420) (d:=183) p6672602411 p6672602777 (by decide +kernel))
private theorem p18731 : Nat.Prime 18731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p1873 .nil))) (by decide +kernel)
private theorem p6673255909 : Nat.Prime 6673255909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (2699, 1), (18731, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2699 (.cons p18731 .nil))))) (by decide +kernel)
private theorem p39709 : Nat.Prime 39709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p6673256287 : Nat.Prime 6673256287 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (757, 1), (39709, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p757 (.cons p39709 .nil))))) (by decide +kernel)
private theorem row20421 : Covered 20421 20422 :=
  one (certified_pair (j:=20421) (d:=189) p6673255909 p6673256287 (by decide +kernel))
private theorem p13841 : Nat.Prime 13841 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p9218107 : Nat.Prime 9218107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (13841, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p13841 .nil)))) (by decide +kernel)
private theorem p6673909469 : Nat.Prime 6673909469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (181, 1), (9218107, 1)]) (.cons p2 (.cons p181 (.cons p9218107 .nil))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p30763 : Nat.Prime 30763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1709, 1)]) (.cons p2 (.cons p3 (.cons p1709 .nil))) (by decide +kernel)
private theorem p6673909799 : Nat.Prime 6673909799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (67, 1), (1619, 1), (30763, 1)]) (.cons p2 (.cons p67 (.cons p1619 (.cons p30763 .nil)))) (by decide +kernel)
private theorem row20422 : Covered 20422 20423 :=
  one (certified_pair (j:=20422) (d:=165) p6673909469 p6673909799 (by decide +kernel))
private theorem p23337631 : Nat.Prime 23337631 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (349, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 (.cons p743 .nil))))) (by decide +kernel)
private theorem p6674562467 : Nat.Prime 6674562467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (23337631, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23337631 .nil)))) (by decide +kernel)
private theorem p533453 : Nat.Prime 533453 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1), (691, 1)]) (.cons p2 (.cons p193 (.cons p691 .nil))) (by decide +kernel)
private theorem p6674563937 : Nat.Prime 6674563937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (17, 1), (23, 1), (533453, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p533453 .nil)))) (by decide +kernel)
private theorem row20423 : Covered 20423 20424 :=
  one (certified_pair (j:=20423) (d:=735) p6674562467 p6674563937 (by decide +kernel))
private theorem p122203 : Nat.Prime 122203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (31, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p73 .nil)))) (by decide +kernel)
private theorem p6675216673 : Nat.Prime 6675216673 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (569, 1), (122203, 1)]) (.cons p2 (.cons p3 (.cons p569 (.cons p122203 .nil)))) (by decide +kernel)
private theorem p1257103 : Nat.Prime 1257103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p907 .nil))))) (by decide +kernel)
private theorem p6675216931 : Nat.Prime 6675216931 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (59, 1), (1257103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p1257103 .nil))))) (by decide +kernel)
private theorem row20424 : Covered 20424 20425 :=
  one (certified_pair (j:=20424) (d:=129) p6675216673 p6675216931 (by decide +kernel))
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p1668967567 : Nat.Prime 1668967567 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (709, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p709 (.cons p1367 .nil)))))) (by decide +kernel)
private theorem p6675870269 : Nat.Prime 6675870269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1668967567, 1)]) (.cons p2 (.cons p1668967567 .nil)) (by decide +kernel)
private theorem p6675870599 : Nat.Prime 6675870599 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (89, 1), (107, 1), (409, 1), (857, 1)]) (.cons p2 (.cons p89 (.cons p107 (.cons p409 (.cons p857 .nil))))) (by decide +kernel)
private theorem row20425 : Covered 20425 20426 :=
  one (certified_pair (j:=20425) (d:=165) p6675870269 p6675870599 (by decide +kernel))
private theorem p13789 : Nat.Prime 13789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p15131 : Nat.Prime 15131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p6676523489 : Nat.Prime 6676523489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (13789, 1), (15131, 1)]) (.cons p2 (.cons p13789 (.cons p15131 .nil))) (by decide +kernel)
private theorem p24793 : Nat.Prime 24793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p99173 : Nat.Prime 99173 :=
  certified_prime (a:=2) (f:=[(2, 2), (24793, 1)]) (.cons p2 (.cons p24793 .nil)) (by decide +kernel)
private theorem p6676524707 : Nat.Prime 6676524707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (821, 1), (99173, 1)]) (.cons p2 (.cons p41 (.cons p821 (.cons p99173 .nil)))) (by decide +kernel)
private theorem row20426 : Covered 20426 20427 :=
  one (certified_pair (j:=20426) (d:=609) p6676523489 p6676524707 (by decide +kernel))
private theorem p6955393 : Nat.Prime 6955393 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (59, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p307 .nil)))) (by decide +kernel)
private theorem p111286289 : Nat.Prime 111286289 :=
  certified_prime (a:=3) (f:=[(2, 4), (6955393, 1)]) (.cons p2 (.cons p6955393 .nil)) (by decide +kernel)
private theorem p222572579 : Nat.Prime 222572579 :=
  certified_prime (a:=2) (f:=[(2, 1), (111286289, 1)]) (.cons p2 (.cons p111286289 .nil)) (by decide +kernel)
private theorem p6677177371 : Nat.Prime 6677177371 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (222572579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p222572579 .nil)))) (by decide +kernel)
private theorem p92033 : Nat.Prime 92033 :=
  certified_prime (a:=3) (f:=[(2, 7), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p6677178217 : Nat.Prime 6677178217 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (3023, 1), (92033, 1)]) (.cons p2 (.cons p3 (.cons p3023 (.cons p92033 .nil)))) (by decide +kernel)
private theorem row20427 : Covered 20427 20428 :=
  one (certified_pair (j:=20427) (d:=423) p6677177371 p6677178217 (by decide +kernel))
private theorem p12695497 : Nat.Prime 12695497 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (19, 1), (2531, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p2531 .nil))))) (by decide +kernel)
private theorem p6677831423 : Nat.Prime 6677831423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (263, 1), (12695497, 1)]) (.cons p2 (.cons p263 (.cons p12695497 .nil))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p112687 : Nat.Prime 112687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2683 .nil)))) (by decide +kernel)
private theorem p6677831621 : Nat.Prime 6677831621 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (2963, 1), (112687, 1)]) (.cons p2 (.cons p5 (.cons p2963 (.cons p112687 .nil)))) (by decide +kernel)
private theorem row20428 : Covered 20428 20429 :=
  one (certified_pair (j:=20428) (d:=99) p6677831423 p6677831621 (by decide +kernel))
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p1444309 : Nat.Prime 1444309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (5233, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5233 .nil)))) (by decide +kernel)
private theorem p6678484817 : Nat.Prime 6678484817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17, 2), (1444309, 1)]) (.cons p2 (.cons p17 (.cons p1444309 .nil))) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p23741 : Nat.Prime 23741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p1187 .nil))) (by decide +kernel)
private theorem p6678485747 : Nat.Prime 6678485747 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (3271, 1), (23741, 1)]) (.cons p2 (.cons p43 (.cons p3271 (.cons p23741 .nil)))) (by decide +kernel)
private theorem row20429 : Covered 20429 20430 :=
  one (certified_pair (j:=20429) (d:=465) p6678484817 p6678485747 (by decide +kernel))
private theorem p6679138801 : Nat.Prime 6679138801 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 1), (5, 2), (823, 1), (6763, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p823 (.cons p6763 .nil))))) (by decide +kernel)
private theorem p32687 : Nat.Prime 32687 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (277, 1)]) (.cons p2 (.cons p59 (.cons p277 .nil))) (by decide +kernel)
private theorem p784489 : Nat.Prime 784489 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (32687, 1)]) (.cons p2 (.cons p3 (.cons p32687 .nil))) (by decide +kernel)
private theorem p6679139347 : Nat.Prime 6679139347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (43, 1), (784489, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p784489 .nil))))) (by decide +kernel)
private theorem row20430 : Covered 20430 20431 :=
  one (certified_pair (j:=20430) (d:=273) p6679138801 p6679139347 (by decide +kernel))
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3587429 : Nat.Prime 3587429 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (19, 1), (3631, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p3631 .nil)))) (by decide +kernel)
private theorem p6679792799 : Nat.Prime 6679792799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 2), (19, 1), (3587429, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p3587429 .nil)))) (by decide +kernel)
private theorem p18251 : Nat.Prime 18251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p91499 : Nat.Prime 91499 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (4159, 1)]) (.cons p2 (.cons p11 (.cons p4159 .nil))) (by decide +kernel)
private theorem p6679792997 : Nat.Prime 6679792997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (18251, 1), (91499, 1)]) (.cons p2 (.cons p18251 (.cons p91499 .nil))) (by decide +kernel)
private theorem row20431 : Covered 20431 20432 :=
  one (certified_pair (j:=20431) (d:=99) p6679792799 p6679792997 (by decide +kernel))
private theorem p48409 : Nat.Prime 48409 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p2017 .nil))) (by decide +kernel)
private theorem p1452271 : Nat.Prime 1452271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (48409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p48409 .nil)))) (by decide +kernel)
private theorem p6680446601 : Nat.Prime 6680446601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (23, 1), (1452271, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1452271 .nil)))) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p2422207 : Nat.Prime 2422207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (53, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p2539 .nil)))) (by decide +kernel)
private theorem p6680446907 : Nat.Prime 6680446907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (197, 1), (2422207, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p2422207 .nil)))) (by decide +kernel)
private theorem row20432 : Covered 20432 20433 :=
  one (certified_pair (j:=20432) (d:=153) p6680446601 p6680446907 (by decide +kernel))
private theorem p265123 : Nat.Prime 265123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p103 .nil))))) (by decide +kernel)
private theorem p7953691 : Nat.Prime 7953691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (265123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p265123 .nil)))) (by decide +kernel)
private theorem p6681100441 : Nat.Prime 6681100441 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (7953691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p7953691 .nil))))) (by decide +kernel)
private theorem p6681100843 : Nat.Prime 6681100843 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (31, 1), (571, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p571 (.cons p1613 .nil)))))) (by decide +kernel)
private theorem row20433 : Covered 20433 20434 :=
  one (certified_pair (j:=20433) (d:=201) p6681100441 p6681100843 (by decide +kernel))
private theorem p127529 : Nat.Prime 127529 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (839, 1)]) (.cons p2 (.cons p19 (.cons p839 .nil))) (by decide +kernel)
private theorem p6681754427 : Nat.Prime 6681754427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (67, 1), (127529, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p67 (.cons p127529 .nil))))) (by decide +kernel)
private theorem p20431 : Nat.Prime 20431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p14914631 : Nat.Prime 14914631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (73, 1), (20431, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p20431 .nil)))) (by decide +kernel)
private theorem p835219337 : Nat.Prime 835219337 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (14914631, 1)]) (.cons p2 (.cons p7 (.cons p14914631 .nil))) (by decide +kernel)
private theorem p6681754697 : Nat.Prime 6681754697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (835219337, 1)]) (.cons p2 (.cons p835219337 .nil)) (by decide +kernel)
private theorem row20434 : Covered 20434 20435 :=
  one (certified_pair (j:=20434) (d:=135) p6681754427 p6681754697 (by decide +kernel))
private theorem p98899 : Nat.Prime 98899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p311 .nil)))) (by decide +kernel)
private theorem p8109719 : Nat.Prime 8109719 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (98899, 1)]) (.cons p2 (.cons p41 (.cons p98899 .nil))) (by decide +kernel)
private theorem p6682408457 : Nat.Prime 6682408457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (103, 1), (8109719, 1)]) (.cons p2 (.cons p103 (.cons p8109719 .nil))) (by decide +kernel)
private theorem p6889081 : Nat.Prime 6889081 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (17, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p307 .nil)))))) (by decide +kernel)
private theorem p6682408571 : Nat.Prime 6682408571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (97, 1), (6889081, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p6889081 .nil)))) (by decide +kernel)
private theorem row20435 : Covered 20435 20436 :=
  one (certified_pair (j:=20435) (d:=57) p6682408457 p6682408571 (by decide +kernel))
private theorem p43711 : Nat.Prime 43711 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p6683062213 : Nat.Prime 6683062213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (137, 1), (43711, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p137 (.cons p43711 .nil))))) (by decide +kernel)
private theorem p305917 : Nat.Prime 305917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p53 .nil))))) (by decide +kernel)
private theorem p6683062783 : Nat.Prime 6683062783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (331, 1), (305917, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p331 (.cons p305917 .nil))))) (by decide +kernel)
private theorem row20436 : Covered 20436 20437 :=
  one (certified_pair (j:=20436) (d:=285) p6683062213 p6683062783 (by decide +kernel))
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p6683716199 : Nat.Prime 6683716199 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (61, 1), (6803, 1), (8053, 1)]) (.cons p2 (.cons p61 (.cons p6803 (.cons p8053 .nil)))) (by decide +kernel)
private theorem p12703 : Nat.Prime 12703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p838399 : Nat.Prime 838399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (12703, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p12703 .nil)))) (by decide +kernel)
private theorem p6683716829 : Nat.Prime 6683716829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1993, 1), (838399, 1)]) (.cons p2 (.cons p1993 (.cons p838399 .nil))) (by decide +kernel)
private theorem row20437 : Covered 20437 20438 :=
  one (certified_pair (j:=20437) (d:=315) p6683716199 p6683716829 (by decide +kernel))
private theorem p76163 : Nat.Prime 76163 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (337, 1)]) (.cons p2 (.cons p113 (.cons p337 .nil))) (by decide +kernel)
private theorem p6684369533 : Nat.Prime 6684369533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (593, 1), (76163, 1)]) (.cons p2 (.cons p37 (.cons p593 (.cons p76163 .nil)))) (by decide +kernel)
private theorem p15217 : Nat.Prime 15217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p6684371591 : Nat.Prime 6684371591 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (31, 1), (109, 1), (15217, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 (.cons p109 (.cons p15217 .nil)))))) (by decide +kernel)
private theorem row20438 : Covered 20438 20439 :=
  one (certified_pair (j:=20438) (d:=1029) p6684369533 p6684371591 (by decide +kernel))
private theorem p377557 : Nat.Prime 377557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p431 .nil)))) (by decide +kernel)
private theorem p6685024243 : Nat.Prime 6685024243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (227, 1), (377557, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p227 (.cons p377557 .nil))))) (by decide +kernel)
private theorem p17099 : Nat.Prime 17099 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (103, 1)]) (.cons p2 (.cons p83 (.cons p103 .nil))) (by decide +kernel)
private theorem p6685025041 : Nat.Prime 6685025041 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 4), (3, 3), (5, 1), (181, 1), (17099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p17099 .nil))))) (by decide +kernel)
private theorem row20439 : Covered 20439 20440 :=
  one (certified_pair (j:=20439) (d:=399) p6685024243 p6685025041 (by decide +kernel))
private theorem p95509693 : Nat.Prime 95509693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (97, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p6685678511 : Nat.Prime 6685678511 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (95509693, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p95509693 .nil)))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p856699 : Nat.Prime 856699 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (17, 1), (37, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p227 .nil))))) (by decide +kernel)
private theorem p6685678997 : Nat.Prime 6685678997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1951, 1), (856699, 1)]) (.cons p2 (.cons p1951 (.cons p856699 .nil))) (by decide +kernel)
private theorem row20440 : Covered 20440 20441 :=
  one (certified_pair (j:=20440) (d:=243) p6685678511 p6685678997 (by decide +kernel))
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p59029 : Nat.Prime 59029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p4919 .nil))) (by decide +kernel)
private theorem p6686332889 : Nat.Prime 6686332889 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (14159, 1), (59029, 1)]) (.cons p2 (.cons p14159 (.cons p59029 .nil))) (by decide +kernel)
private theorem p20441 : Nat.Prime 20441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p40883 : Nat.Prime 40883 :=
  certified_prime (a:=2) (f:=[(2, 1), (20441, 1)]) (.cons p2 (.cons p20441 .nil)) (by decide +kernel)
private theorem p303924223 : Nat.Prime 303924223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (59, 1), (40883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p40883 .nil))))) (by decide +kernel)
private theorem p6686332907 : Nat.Prime 6686332907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (303924223, 1)]) (.cons p2 (.cons p11 (.cons p303924223 .nil))) (by decide +kernel)
private theorem row20441 : Covered 20441 20442 :=
  one (certified_pair (j:=20441) (d:=9) p6686332889 p6686332907 (by decide +kernel))
private theorem p69656113 : Nat.Prime 69656113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (71, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p757 .nil)))) (by decide +kernel)
private theorem p6686986849 : Nat.Prime 6686986849 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 5), (3, 1), (69656113, 1)]) (.cons p2 (.cons p3 (.cons p69656113 .nil))) (by decide +kernel)
private theorem p65558699 : Nat.Prime 65558699 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (277, 1), (6961, 1)]) (.cons p2 (.cons p17 (.cons p277 (.cons p6961 .nil)))) (by decide +kernel)
private theorem p6686987299 : Nat.Prime 6686987299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (65558699, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p65558699 .nil)))) (by decide +kernel)
private theorem row20442 : Covered 20442 20443 :=
  one (certified_pair (j:=20442) (d:=225) p6686986849 p6686987299 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p7727 : Nat.Prime 7727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3863, 1)]) (.cons p2 (.cons p3863 .nil)) (by decide +kernel)
private theorem p6687641231 : Nat.Prime 6687641231 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (53, 1), (71, 1), (7727, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p53 (.cons p71 (.cons p7727 .nil)))))) (by decide +kernel)
private theorem p17236189 : Nat.Prime 17236189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (683, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p683 (.cons p701 .nil)))) (by decide +kernel)
private theorem p6687641333 : Nat.Prime 6687641333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (17236189, 1)]) (.cons p2 (.cons p97 (.cons p17236189 .nil))) (by decide +kernel)
private theorem row20443 : Covered 20443 20444 :=
  one (certified_pair (j:=20443) (d:=51) p6687641231 p6687641333 (by decide +kernel))
private theorem p477735329 : Nat.Prime 477735329 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (29, 1), (251, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p251 (.cons p293 .nil))))) (by decide +kernel)
private theorem p6688294607 : Nat.Prime 6688294607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (477735329, 1)]) (.cons p2 (.cons p7 (.cons p477735329 .nil))) (by decide +kernel)
private theorem p12497 : Nat.Prime 12497 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p3324203 : Nat.Prime 3324203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (12497, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p12497 .nil)))) (by decide +kernel)
private theorem p6688296437 : Nat.Prime 6688296437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (503, 1), (3324203, 1)]) (.cons p2 (.cons p503 (.cons p3324203 .nil))) (by decide +kernel)
private theorem row20444 : Covered 20444 20445 :=
  one (certified_pair (j:=20444) (d:=915) p6688294607 p6688296437 (by decide +kernel))
private theorem p7177 : Nat.Prime 7177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p38833 : Nat.Prime 38833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p155333 : Nat.Prime 155333 :=
  certified_prime (a:=2) (f:=[(2, 2), (38833, 1)]) (.cons p2 (.cons p38833 .nil)) (by decide +kernel)
private theorem p6688949647 : Nat.Prime 6688949647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7177, 1), (155333, 1)]) (.cons p2 (.cons p3 (.cons p7177 (.cons p155333 .nil)))) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p6569 : Nat.Prime 6569 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1)]) (.cons p2 (.cons p821 .nil)) (by decide +kernel)
private theorem p6688949941 : Nat.Prime 6688949941 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (5657, 1), (6569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5657 (.cons p6569 .nil))))) (by decide +kernel)
private theorem row20445 : Covered 20445 20446 :=
  one (certified_pair (j:=20445) (d:=147) p6688949647 p6688949941 (by decide +kernel))
private theorem p11654359 : Nat.Prime 11654359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1301, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p1301 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p6689602067 : Nat.Prime 6689602067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (11654359, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p11654359 .nil)))) (by decide +kernel)
private theorem p3292129 : Nat.Prime 3292129 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (7, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p71 .nil))))) (by decide +kernel)
private theorem p6689606129 : Nat.Prime 6689606129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (127, 1), (3292129, 1)]) (.cons p2 (.cons p127 (.cons p3292129 .nil))) (by decide +kernel)
private theorem row20446 : Covered 20446 20447 :=
  one (certified_pair (j:=20446) (d:=2031) p6689602067 p6689606129 (by decide +kernel))
private theorem p6091 : Nat.Prime 6091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p7163017 : Nat.Prime 7163017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (6091, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6091 .nil)))) (by decide +kernel)
private theorem p6690257879 : Nat.Prime 6690257879 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (467, 1), (7163017, 1)]) (.cons p2 (.cons p467 (.cons p7163017 .nil))) (by decide +kernel)
private theorem p2365721 : Nat.Prime 2365721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (17, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p71 .nil))))) (by decide +kernel)
private theorem p6690258989 : Nat.Prime 6690258989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (101, 1), (2365721, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p2365721 .nil)))) (by decide +kernel)
private theorem row20447 : Covered 20447 20448 :=
  one (certified_pair (j:=20447) (d:=555) p6690257879 p6690258989 (by decide +kernel))
private theorem p6690912517 : Nat.Prime 6690912517 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (223, 1), (263, 1), (3169, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p263 (.cons p3169 .nil))))) (by decide +kernel)
private theorem p6690913087 : Nat.Prime 6690913087 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (31, 1), (107, 1), (2351, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p31 (.cons p107 (.cons p2351 .nil))))))) (by decide +kernel)
private theorem row20448 : Covered 20448 20449 :=
  one (certified_pair (j:=20448) (d:=285) p6690912517 p6690913087 (by decide +kernel))
private theorem p154897 : Nat.Prime 154897 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p461 .nil)))) (by decide +kernel)
private theorem p619589 : Nat.Prime 619589 :=
  certified_prime (a:=2) (f:=[(2, 2), (154897, 1)]) (.cons p2 (.cons p154897 .nil)) (by decide +kernel)
private theorem p1239179 : Nat.Prime 1239179 :=
  certified_prime (a:=2) (f:=[(2, 1), (619589, 1)]) (.cons p2 (.cons p619589 .nil)) (by decide +kernel)
private theorem p111526111 : Nat.Prime 111526111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (1239179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1239179 .nil)))) (by decide +kernel)
private theorem p669156667 : Nat.Prime 669156667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (111526111, 1)]) (.cons p2 (.cons p3 (.cons p111526111 .nil))) (by decide +kernel)
private theorem p6691566671 : Nat.Prime 6691566671 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (669156667, 1)]) (.cons p2 (.cons p5 (.cons p669156667 .nil))) (by decide +kernel)
private theorem p39089 : Nat.Prime 39089 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p349 .nil))) (by decide +kernel)
private theorem p42797 : Nat.Prime 42797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (823, 1)]) (.cons p2 (.cons p13 (.cons p823 .nil))) (by decide +kernel)
private theorem p6691567733 : Nat.Prime 6691567733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (39089, 1), (42797, 1)]) (.cons p2 (.cons p39089 (.cons p42797 .nil))) (by decide +kernel)
private theorem row20449 : Covered 20449 20450 :=
  one (certified_pair (j:=20449) (d:=531) p6691566671 p6691567733 (by decide +kernel))
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p23831 : Nat.Prime 23831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2383, 1)]) (.cons p2 (.cons p5 (.cons p2383 .nil))) (by decide +kernel)
private theorem p6692221421 : Nat.Prime 6692221421 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (739, 1), (23831, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p739 (.cons p23831 .nil))))) (by decide +kernel)
private theorem p290209 : Nat.Prime 290209 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p3023 .nil))) (by decide +kernel)
private theorem p2902091 : Nat.Prime 2902091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (290209, 1)]) (.cons p2 (.cons p5 (.cons p290209 .nil))) (by decide +kernel)
private theorem p6692221847 : Nat.Prime 6692221847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1153, 1), (2902091, 1)]) (.cons p2 (.cons p1153 (.cons p2902091 .nil))) (by decide +kernel)
private theorem row20450 : Covered 20450 20451 :=
  one (certified_pair (j:=20450) (d:=213) p6692221421 p6692221847 (by decide +kernel))
private theorem p33827 : Nat.Prime 33827 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1301, 1)]) (.cons p2 (.cons p13 (.cons p1301 .nil))) (by decide +kernel)
private theorem p6692874913 : Nat.Prime 6692874913 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 5), (3, 3), (229, 1), (33827, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p33827 .nil)))) (by decide +kernel)
private theorem p207763 : Nat.Prime 207763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p6692877283 : Nat.Prime 6692877283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (59, 1), (207763, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p59 (.cons p207763 .nil)))))) (by decide +kernel)
private theorem row20451 : Covered 20451 20452 :=
  one (certified_pair (j:=20451) (d:=1185) p6692874913 p6692877283 (by decide +kernel))
private theorem p10973 : Nat.Prime 10973 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (211, 1)]) (.cons p2 (.cons p13 (.cons p211 .nil))) (by decide +kernel)
private theorem p13716251 : Nat.Prime 13716251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (10973, 1)]) (.cons p2 (.cons p5 (.cons p10973 .nil))) (by decide +kernel)
private theorem p6693530489 : Nat.Prime 6693530489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (61, 1), (13716251, 1)]) (.cons p2 (.cons p61 (.cons p13716251 .nil))) (by decide +kernel)
private theorem p15786629 : Nat.Prime 15786629 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 2), (13, 2), (193, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p193 .nil)))) (by decide +kernel)
private theorem p3346765349 : Nat.Prime 3346765349 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (15786629, 1)]) (.cons p2 (.cons p53 (.cons p15786629 .nil))) (by decide +kernel)
private theorem p6693530699 : Nat.Prime 6693530699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3346765349, 1)]) (.cons p2 (.cons p3346765349 .nil)) (by decide +kernel)
private theorem row20452 : Covered 20452 20453 :=
  one (certified_pair (j:=20452) (d:=105) p6693530489 p6693530699 (by decide +kernel))
private theorem p11131 : Nat.Prime 11131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p4318829 : Nat.Prime 4318829 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (11131, 1)]) (.cons p2 (.cons p97 (.cons p11131 .nil))) (by decide +kernel)
private theorem p6694184951 : Nat.Prime 6694184951 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (31, 1), (4318829, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p4318829 .nil)))) (by decide +kernel)
private theorem p207199 : Nat.Prime 207199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (1279, 1)]) (.cons p2 (.cons p3 (.cons p1279 .nil))) (by decide +kernel)
private theorem p6694185293 : Nat.Prime 6694185293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (197, 1), (207199, 1)]) (.cons p2 (.cons p41 (.cons p197 (.cons p207199 .nil)))) (by decide +kernel)
private theorem row20453 : Covered 20453 20454 :=
  one (certified_pair (j:=20453) (d:=171) p6694184951 p6694185293 (by decide +kernel))
private theorem p1662901 : Nat.Prime 1662901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (23, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p241 .nil))))) (by decide +kernel)
private theorem p6694839427 : Nat.Prime 6694839427 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1), (1662901, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p1662901 .nil))))) (by decide +kernel)
private theorem p135151 : Nat.Prime 135151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p6694839937 : Nat.Prime 6694839937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 7), (3, 2), (43, 1), (135151, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p135151 .nil)))) (by decide +kernel)
private theorem row20454 : Covered 20454 20455 :=
  one (certified_pair (j:=20454) (d:=255) p6694839427 p6694839937 (by decide +kernel))
private theorem p5683781 : Nat.Prime 5683781 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (17, 1), (73, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p73 (.cons p229 .nil))))) (by decide +kernel)
private theorem p6695494019 : Nat.Prime 6695494019 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (31, 1), (5683781, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p5683781 .nil)))) (by decide +kernel)
private theorem p18169 : Nat.Prime 18169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p6695494529 : Nat.Prime 6695494529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (2879, 1), (18169, 1)]) (.cons p2 (.cons p2879 (.cons p18169 .nil))) (by decide +kernel)
private theorem row20455 : Covered 20455 20456 :=
  one (certified_pair (j:=20455) (d:=255) p6695494019 p6695494529 (by decide +kernel))
private theorem p29137 : Nat.Prime 29137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p6696148793 : Nat.Prime 6696148793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (1249, 1), (29137, 1)]) (.cons p2 (.cons p23 (.cons p1249 (.cons p29137 .nil)))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p6696149003 : Nat.Prime 6696149003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 1), (83, 1), (223, 1), (3413, 1)]) (.cons p2 (.cons p53 (.cons p83 (.cons p223 (.cons p3413 .nil))))) (by decide +kernel)
private theorem row20456 : Covered 20456 20457 :=
  one (certified_pair (j:=20456) (d:=105) p6696148793 p6696149003 (by decide +kernel))
private theorem p6696803167 : Nat.Prime 6696803167 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (163, 1), (193, 1), (2087, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p163 (.cons p193 (.cons p2087 .nil)))))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p111613399 : Nat.Prime 111613399 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (41, 1), (2053, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p41 (.cons p2053 .nil)))))) (by decide +kernel)
private theorem p6696803941 : Nat.Prime 6696803941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (111613399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p111613399 .nil)))) (by decide +kernel)
private theorem row20457 : Covered 20457 20458 :=
  one (certified_pair (j:=20457) (d:=387) p6696803167 p6696803941 (by decide +kernel))
private theorem p99251 : Nat.Prime 99251 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 3), (397, 1)]) (.cons p2 (.cons p5 (.cons p397 .nil))) (by decide +kernel)
private theorem p3348728741 : Nat.Prime 3348728741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (241, 1), (99251, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p241 (.cons p99251 .nil))))) (by decide +kernel)
private theorem p6697457483 : Nat.Prime 6697457483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3348728741, 1)]) (.cons p2 (.cons p3348728741 .nil)) (by decide +kernel)
private theorem p6697459 : Nat.Prime 6697459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1699 .nil)))) (by decide +kernel)
private theorem p6697459001 : Nat.Prime 6697459001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 3), (6697459, 1)]) (.cons p2 (.cons p5 (.cons p6697459 .nil))) (by decide +kernel)
private theorem row20458 : Covered 20458 20459 :=
  one (certified_pair (j:=20458) (d:=759) p6697457483 p6697459001 (by decide +kernel))
private theorem p12641 : Nat.Prime 12641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p20175037 : Nat.Prime 20175037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (12641, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p12641 .nil))))) (by decide +kernel)
private theorem p3349056143 : Nat.Prime 3349056143 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (20175037, 1)]) (.cons p2 (.cons p83 (.cons p20175037 .nil))) (by decide +kernel)
private theorem p6698112287 : Nat.Prime 6698112287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3349056143, 1)]) (.cons p2 (.cons p3349056143 .nil)) (by decide +kernel)
private theorem p377231 : Nat.Prime 377231 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p317 .nil))))) (by decide +kernel)
private theorem p6698113637 : Nat.Prime 6698113637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (193, 1), (377231, 1)]) (.cons p2 (.cons p23 (.cons p193 (.cons p377231 .nil)))) (by decide +kernel)
private theorem row20459 : Covered 20459 20460 :=
  one (certified_pair (j:=20459) (d:=675) p6698112287 p6698113637 (by decide +kernel))
private theorem p421943 : Nat.Prime 421943 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (1867, 1)]) (.cons p2 (.cons p113 (.cons p1867 .nil))) (by decide +kernel)
private theorem p17721607 : Nat.Prime 17721607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (421943, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421943 .nil)))) (by decide +kernel)
private theorem p6698767447 : Nat.Prime 6698767447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (17721607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17721607 .nil)))) (by decide +kernel)
private theorem p111646133 : Nat.Prime 111646133 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (317, 1), (521, 1)]) (.cons p2 (.cons p13 (.cons p317 (.cons p521 .nil)))) (by decide +kernel)
private theorem p6698767981 : Nat.Prime 6698767981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (111646133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p111646133 .nil)))) (by decide +kernel)
private theorem row20460 : Covered 20460 20461 :=
  one (certified_pair (j:=20460) (d:=267) p6698767447 p6698767981 (by decide +kernel))
private theorem p1674855577 : Nat.Prime 1674855577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (41, 1), (379, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p379 (.cons p499 .nil))))) (by decide +kernel)
private theorem p6699422309 : Nat.Prime 6699422309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1674855577, 1)]) (.cons p2 (.cons p1674855577 .nil)) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p6699422687 : Nat.Prime 6699422687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (37, 1), (71, 1), (6101, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p37 (.cons p71 (.cons p6101 .nil)))))) (by decide +kernel)
private theorem row20461 : Covered 20461 20462 :=
  one (certified_pair (j:=20461) (d:=189) p6699422309 p6699422687 (by decide +kernel))
private theorem p21911 : Nat.Prime 21911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p6700077047 : Nat.Prime 6700077047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (619, 1), (21911, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p619 (.cons p21911 .nil))))) (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p6700077581 : Nat.Prime 6700077581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (5107, 1), (9371, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5107 (.cons p9371 .nil))))) (by decide +kernel)
private theorem row20462 : Covered 20462 20463 :=
  one (certified_pair (j:=20462) (d:=267) p6700077047 p6700077581 (by decide +kernel))
private theorem p83617 : Nat.Prime 83617 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6700731913 : Nat.Prime 6700731913 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 3), (7, 1), (53, 1), (83617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p83617 .nil))))) (by decide +kernel)
private theorem p49957 : Nat.Prime 49957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p181 .nil)))) (by decide +kernel)
private theorem p6700732411 : Nat.Prime 6700732411 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (263, 1), (49957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p263 (.cons p49957 .nil)))))) (by decide +kernel)
private theorem row20463 : Covered 20463 20464 :=
  one (certified_pair (j:=20463) (d:=249) p6700731913 p6700732411 (by decide +kernel))
private theorem p1338671 : Nat.Prime 1338671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (263, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p263 (.cons p509 .nil)))) (by decide +kernel)
private theorem p6701387027 : Nat.Prime 6701387027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2503, 1), (1338671, 1)]) (.cons p2 (.cons p2503 (.cons p1338671 .nil))) (by decide +kernel)
private theorem p148471 : Nat.Prime 148471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 .nil))))) (by decide +kernel)
private theorem p6701387057 : Nat.Prime 6701387057 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (7, 1), (13, 1), (31, 1), (148471, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p148471 .nil))))) (by decide +kernel)
private theorem row20464 : Covered 20464 20465 :=
  one (certified_pair (j:=20464) (d:=15) p6701387027 p6701387057 (by decide +kernel))
private theorem p15231913 : Nat.Prime 15231913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (59, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p59 (.cons p347 .nil))))) (by decide +kernel)
private theorem p60927653 : Nat.Prime 60927653 :=
  certified_prime (a:=2) (f:=[(2, 2), (15231913, 1)]) (.cons p2 (.cons p15231913 .nil)) (by decide +kernel)
private theorem p6702041831 : Nat.Prime 6702041831 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (60927653, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p60927653 .nil)))) (by decide +kernel)
private theorem p266971 : Nat.Prime 266971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p809 .nil))))) (by decide +kernel)
private theorem p3203653 : Nat.Prime 3203653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (266971, 1)]) (.cons p2 (.cons p3 (.cons p266971 .nil))) (by decide +kernel)
private theorem p6702042077 : Nat.Prime 6702042077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (523, 1), (3203653, 1)]) (.cons p2 (.cons p523 (.cons p3203653 .nil))) (by decide +kernel)
private theorem row20465 : Covered 20465 20466 :=
  one (certified_pair (j:=20465) (d:=123) p6702041831 p6702042077 (by decide +kernel))
private theorem p103093 : Nat.Prime 103093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4329907 : Nat.Prime 4329907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (103093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103093 .nil)))) (by decide +kernel)
private theorem p6702696037 : Nat.Prime 6702696037 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (43, 1), (4329907, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p4329907 .nil)))) (by decide +kernel)
private theorem p1086689 : Nat.Prime 1086689 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (1171, 1)]) (.cons p2 (.cons p29 (.cons p1171 .nil))) (by decide +kernel)
private theorem p1117116293 : Nat.Prime 1117116293 :=
  certified_prime (a:=2) (f:=[(2, 2), (257, 1), (1086689, 1)]) (.cons p2 (.cons p257 (.cons p1086689 .nil))) (by decide +kernel)
private theorem p6702697759 : Nat.Prime 6702697759 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1117116293, 1)]) (.cons p2 (.cons p3 (.cons p1117116293 .nil))) (by decide +kernel)
private theorem row20466 : Covered 20466 20467 :=
  one (certified_pair (j:=20466) (d:=861) p6702696037 p6702697759 (by decide +kernel))
private theorem p194729 : Nat.Prime 194729 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1), (241, 1)]) (.cons p2 (.cons p101 (.cons p241 .nil))) (by decide +kernel)
private theorem p6703351097 : Nat.Prime 6703351097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (331, 1), (194729, 1)]) (.cons p2 (.cons p13 (.cons p331 (.cons p194729 .nil)))) (by decide +kernel)
private theorem p4788109 : Nat.Prime 4788109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (787, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p787 .nil)))) (by decide +kernel)
private theorem p134067053 : Nat.Prime 134067053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4788109, 1)]) (.cons p2 (.cons p7 (.cons p4788109 .nil))) (by decide +kernel)
private theorem p6703352651 : Nat.Prime 6703352651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (134067053, 1)]) (.cons p2 (.cons p5 (.cons p134067053 .nil))) (by decide +kernel)
private theorem row20467 : Covered 20467 20468 :=
  one (certified_pair (j:=20467) (d:=777) p6703351097 p6703352651 (by decide +kernel))
private theorem p6704006591 : Nat.Prime 6704006591 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (43, 1), (97, 2), (1657, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p97 (.cons p1657 .nil))))) (by decide +kernel)
private theorem p17278369 : Nat.Prime 17278369 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (211, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p853 .nil)))) (by decide +kernel)
private theorem p6704007173 : Nat.Prime 6704007173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (17278369, 1)]) (.cons p2 (.cons p97 (.cons p17278369 .nil))) (by decide +kernel)
private theorem row20468 : Covered 20468 20469 :=
  one (certified_pair (j:=20468) (d:=291) p6704006591 p6704007173 (by decide +kernel))
private theorem p29023 : Nat.Prime 29023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p691 .nil)))) (by decide +kernel)
private theorem p6704661277 : Nat.Prime 6704661277 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 4), (23, 1), (31, 1), (29023, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p29023 .nil))))) (by decide +kernel)
private theorem p576299 : Nat.Prime 576299 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (1493, 1)]) (.cons p2 (.cons p193 (.cons p1493 .nil))) (by decide +kernel)
private theorem p6704662567 : Nat.Prime 6704662567 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (277, 1), (576299, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 (.cons p576299 .nil))))) (by decide +kernel)
private theorem row20469 : Covered 20469 20470 :=
  one (certified_pair (j:=20469) (d:=645) p6704661277 p6704662567 (by decide +kernel))
private theorem p38561 : Nat.Prime 38561 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p308489 : Nat.Prime 308489 :=
  certified_prime (a:=3) (f:=[(2, 3), (38561, 1)]) (.cons p2 (.cons p38561 .nil)) (by decide +kernel)
private theorem p152393567 : Nat.Prime 152393567 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (308489, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p308489 .nil)))) (by decide +kernel)
private theorem p6705316949 : Nat.Prime 6705316949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (152393567, 1)]) (.cons p2 (.cons p11 (.cons p152393567 .nil))) (by decide +kernel)
private theorem p687161 : Nat.Prime 687161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p419 .nil)))) (by decide +kernel)
private theorem p6705317039 : Nat.Prime 6705317039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (41, 1), (687161, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p41 (.cons p687161 .nil))))) (by decide +kernel)
private theorem row20470 : Covered 20470 20471 :=
  one (certified_pair (j:=20470) (d:=45) p6705316949 p6705317039 (by decide +kernel))
private theorem p478997969 : Nat.Prime 478997969 :=
  certified_prime (a:=3) (f:=[(2, 4), (73, 1), (397, 1), (1033, 1)]) (.cons p2 (.cons p73 (.cons p397 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p6705971567 : Nat.Prime 6705971567 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (478997969, 1)]) (.cons p2 (.cons p7 (.cons p478997969 .nil))) (by decide +kernel)
private theorem p237733 : Nat.Prime 237733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1801 .nil)))) (by decide +kernel)
private theorem p40890077 : Nat.Prime 40890077 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (237733, 1)]) (.cons p2 (.cons p43 (.cons p237733 .nil))) (by decide +kernel)
private theorem p6705972629 : Nat.Prime 6705972629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (40890077, 1)]) (.cons p2 (.cons p41 (.cons p40890077 .nil))) (by decide +kernel)
private theorem row20471 : Covered 20471 20472 :=
  one (certified_pair (j:=20471) (d:=531) p6705971567 p6705972629 (by decide +kernel))
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p223554223 : Nat.Prime 223554223 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (37, 1), (41, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 (.cons p2729 .nil))))) (by decide +kernel)
private theorem p6706626691 : Nat.Prime 6706626691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (223554223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223554223 .nil)))) (by decide +kernel)
private theorem p10771 : Nat.Prime 10771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 .nil)))) (by decide +kernel)
private theorem p6706627777 : Nat.Prime 6706627777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 2), (23, 1), (47, 1), (10771, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 (.cons p10771 .nil))))) (by decide +kernel)
private theorem row20472 : Covered 20472 20473 :=
  one (certified_pair (j:=20472) (d:=543) p6706626691 p6706627777 (by decide +kernel))
private theorem p35251 : Nat.Prime 35251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1692049 : Nat.Prime 1692049 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (35251, 1)]) (.cons p2 (.cons p3 (.cons p35251 .nil))) (by decide +kernel)
private theorem p6707282237 : Nat.Prime 6707282237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (991, 1), (1692049, 1)]) (.cons p2 (.cons p991 (.cons p1692049 .nil))) (by decide +kernel)
private theorem p36307 : Nat.Prime 36307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2017, 1)]) (.cons p2 (.cons p3 (.cons p2017 .nil))) (by decide +kernel)
private theorem p92369 : Nat.Prime 92369 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (251, 1)]) (.cons p2 (.cons p23 (.cons p251 .nil))) (by decide +kernel)
private theorem p6707282567 : Nat.Prime 6707282567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (36307, 1), (92369, 1)]) (.cons p2 (.cons p36307 (.cons p92369 .nil))) (by decide +kernel)
private theorem row20473 : Covered 20473 20474 :=
  one (certified_pair (j:=20473) (d:=165) p6707282237 p6707282567 (by decide +kernel))
private theorem p1676984359 : Nat.Prime 1676984359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (331, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p331 (.cons p1699 .nil)))))) (by decide +kernel)
private theorem p6707937437 : Nat.Prime 6707937437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1676984359, 1)]) (.cons p2 (.cons p1676984359 .nil)) (by decide +kernel)
private theorem p38321 : Nat.Prime 38321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p479 .nil))) (by decide +kernel)
private theorem p87523 : Nat.Prime 87523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p503 .nil)))) (by decide +kernel)
private theorem p6707937767 : Nat.Prime 6707937767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (38321, 1), (87523, 1)]) (.cons p2 (.cons p38321 (.cons p87523 .nil))) (by decide +kernel)
private theorem row20474 : Covered 20474 20475 :=
  one (certified_pair (j:=20474) (d:=165) p6707937437 p6707937767 (by decide +kernel))
private theorem p6708592801 : Nat.Prime 6708592801 :=
  certified_prime_with_fuel (fuel:=33) (a:=43) (f:=[(2, 5), (3, 3), (5, 2), (7, 1), (13, 1), (3413, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p3413 .nil)))))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p1118098811 : Nat.Prime 1118098811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (83, 1), (389, 1), (3463, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p389 (.cons p3463 .nil))))) (by decide +kernel)
private theorem p6708592867 : Nat.Prime 6708592867 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (1118098811, 1)]) (.cons p2 (.cons p3 (.cons p1118098811 .nil))) (by decide +kernel)
private theorem row20475 : Covered 20475 20476 :=
  one (certified_pair (j:=20475) (d:=33) p6708592801 p6708592867 (by decide +kernel))
private theorem p216371 : Nat.Prime 216371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p281 .nil))))) (by decide +kernel)
private theorem p432743 : Nat.Prime 432743 :=
  certified_prime (a:=5) (f:=[(2, 1), (216371, 1)]) (.cons p2 (.cons p216371 .nil)) (by decide +kernel)
private theorem p88279573 : Nat.Prime 88279573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (432743, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p432743 .nil)))) (by decide +kernel)
private theorem p6709247549 : Nat.Prime 6709247549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (88279573, 1)]) (.cons p2 (.cons p19 (.cons p88279573 .nil))) (by decide +kernel)
private theorem p131317 : Nat.Prime 131317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (31, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p353 .nil)))) (by decide +kernel)
private theorem p13919603 : Nat.Prime 13919603 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (131317, 1)]) (.cons p2 (.cons p53 (.cons p131317 .nil))) (by decide +kernel)
private theorem p6709248647 : Nat.Prime 6709248647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (241, 1), (13919603, 1)]) (.cons p2 (.cons p241 (.cons p13919603 .nil))) (by decide +kernel)
private theorem row20476 : Covered 20476 20477 :=
  one (certified_pair (j:=20476) (d:=549) p6709247549 p6709248647 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p96451 : Nat.Prime 96451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p643 .nil)))) (by decide +kernel)
private theorem p6709903169 : Nat.Prime 6709903169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (1087, 1), (96451, 1)]) (.cons p2 (.cons p1087 (.cons p96451 .nil))) (by decide +kernel)
private theorem p14633 : Nat.Prime 14633 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p6709903619 : Nat.Prime 6709903619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (1097, 1), (14633, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1097 (.cons p14633 .nil))))) (by decide +kernel)
private theorem row20477 : Covered 20477 20478 :=
  one (certified_pair (j:=20477) (d:=225) p6709903169 p6709903619 (by decide +kernel))
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p279606589 : Nat.Prime 279606589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (137, 1), (3209, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p137 (.cons p3209 .nil))))) (by decide +kernel)
private theorem p6710558137 : Nat.Prime 6710558137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (279606589, 1)]) (.cons p2 (.cons p3 (.cons p279606589 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p425419 : Nat.Prime 425419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (1447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p6710559307 : Nat.Prime 6710559307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (239, 1), (425419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p239 (.cons p425419 .nil))))) (by decide +kernel)
private theorem row20478 : Covered 20478 20479 :=
  one (certified_pair (j:=20478) (d:=585) p6710558137 p6710559307 (by decide +kernel))
private theorem p5683 : Nat.Prime 5683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p3355606913 : Nat.Prime 3355606913 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (659, 1), (5683, 1)]) (.cons p2 (.cons p7 (.cons p659 (.cons p5683 .nil)))) (by decide +kernel)
private theorem p6711213827 : Nat.Prime 6711213827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3355606913, 1)]) (.cons p2 (.cons p3355606913 .nil)) (by decide +kernel)
private theorem p21023 : Nat.Prime 21023 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p23 (.cons p457 .nil))) (by decide +kernel)
private theorem p6711214337 : Nat.Prime 6711214337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (29, 1), (43, 1), (21023, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p21023 .nil)))) (by decide +kernel)
private theorem row20479 : Covered 20479 20480 :=
  one (certified_pair (j:=20479) (d:=255) p6711213827 p6711214337 (by decide +kernel))

theorem block19968 : Covered 19968 20480 :=
  (join (join (join (join (join (join (join (join (join row19968 row19969) (join row19970 row19971)) (join (join row19972 row19973) (join row19974 row19975))) (join (join (join row19976 row19977) (join row19978 row19979)) (join (join row19980 row19981) (join row19982 row19983)))) (join (join (join (join row19984 row19985) (join row19986 row19987)) (join (join row19988 row19989) (join row19990 row19991))) (join (join (join row19992 row19993) (join row19994 row19995)) (join (join row19996 row19997) (join row19998 row19999))))) (join (join (join (join (join row20000 row20001) (join row20002 row20003)) (join (join row20004 row20005) (join row20006 row20007))) (join (join (join row20008 row20009) (join row20010 row20011)) (join (join row20012 row20013) (join row20014 row20015)))) (join (join (join (join row20016 row20017) (join row20018 row20019)) (join (join row20020 row20021) (join row20022 row20023))) (join (join (join row20024 row20025) (join row20026 row20027)) (join (join row20028 row20029) (join row20030 row20031)))))) (join (join (join (join (join (join row20032 row20033) (join row20034 row20035)) (join (join row20036 row20037) (join row20038 row20039))) (join (join (join row20040 row20041) (join row20042 row20043)) (join (join row20044 row20045) (join row20046 row20047)))) (join (join (join (join row20048 row20049) (join row20050 row20051)) (join (join row20052 row20053) (join row20054 row20055))) (join (join (join row20056 row20057) (join row20058 row20059)) (join (join row20060 row20061) (join row20062 row20063))))) (join (join (join (join (join row20064 row20065) (join row20066 row20067)) (join (join row20068 row20069) (join row20070 row20071))) (join (join (join row20072 row20073) (join row20074 row20075)) (join (join row20076 row20077) (join row20078 row20079)))) (join (join (join (join row20080 row20081) (join row20082 row20083)) (join (join row20084 row20085) (join row20086 row20087))) (join (join (join row20088 row20089) (join row20090 row20091)) (join (join row20092 row20093) (join row20094 row20095))))))) (join (join (join (join (join (join (join row20096 row20097) (join row20098 row20099)) (join (join row20100 row20101) (join row20102 row20103))) (join (join (join row20104 row20105) (join row20106 row20107)) (join (join row20108 row20109) (join row20110 row20111)))) (join (join (join (join row20112 row20113) (join row20114 row20115)) (join (join row20116 row20117) (join row20118 row20119))) (join (join (join row20120 row20121) (join row20122 row20123)) (join (join row20124 row20125) (join row20126 row20127))))) (join (join (join (join (join row20128 row20129) (join row20130 row20131)) (join (join row20132 row20133) (join row20134 row20135))) (join (join (join row20136 row20137) (join row20138 row20139)) (join (join row20140 row20141) (join row20142 row20143)))) (join (join (join (join row20144 row20145) (join row20146 row20147)) (join (join row20148 row20149) (join row20150 row20151))) (join (join (join row20152 row20153) (join row20154 row20155)) (join (join row20156 row20157) (join row20158 row20159)))))) (join (join (join (join (join (join row20160 row20161) (join row20162 row20163)) (join (join row20164 row20165) (join row20166 row20167))) (join (join (join row20168 row20169) (join row20170 row20171)) (join (join row20172 row20173) (join row20174 row20175)))) (join (join (join (join row20176 row20177) (join row20178 row20179)) (join (join row20180 row20181) (join row20182 row20183))) (join (join (join row20184 row20185) (join row20186 row20187)) (join (join row20188 row20189) (join row20190 row20191))))) (join (join (join (join (join row20192 row20193) (join row20194 row20195)) (join (join row20196 row20197) (join row20198 row20199))) (join (join (join row20200 row20201) (join row20202 row20203)) (join (join row20204 row20205) (join row20206 row20207)))) (join (join (join (join row20208 row20209) (join row20210 row20211)) (join (join row20212 row20213) (join row20214 row20215))) (join (join (join row20216 row20217) (join row20218 row20219)) (join (join row20220 row20221) (join row20222 row20223)))))))) (join (join (join (join (join (join (join (join row20224 row20225) (join row20226 row20227)) (join (join row20228 row20229) (join row20230 row20231))) (join (join (join row20232 row20233) (join row20234 row20235)) (join (join row20236 row20237) (join row20238 row20239)))) (join (join (join (join row20240 row20241) (join row20242 row20243)) (join (join row20244 row20245) (join row20246 row20247))) (join (join (join row20248 row20249) (join row20250 row20251)) (join (join row20252 row20253) (join row20254 row20255))))) (join (join (join (join (join row20256 row20257) (join row20258 row20259)) (join (join row20260 row20261) (join row20262 row20263))) (join (join (join row20264 row20265) (join row20266 row20267)) (join (join row20268 row20269) (join row20270 row20271)))) (join (join (join (join row20272 row20273) (join row20274 row20275)) (join (join row20276 row20277) (join row20278 row20279))) (join (join (join row20280 row20281) (join row20282 row20283)) (join (join row20284 row20285) (join row20286 row20287)))))) (join (join (join (join (join (join row20288 row20289) (join row20290 row20291)) (join (join row20292 row20293) (join row20294 row20295))) (join (join (join row20296 row20297) (join row20298 row20299)) (join (join row20300 row20301) (join row20302 row20303)))) (join (join (join (join row20304 row20305) (join row20306 row20307)) (join (join row20308 row20309) (join row20310 row20311))) (join (join (join row20312 row20313) (join row20314 row20315)) (join (join row20316 row20317) (join row20318 row20319))))) (join (join (join (join (join row20320 row20321) (join row20322 row20323)) (join (join row20324 row20325) (join row20326 row20327))) (join (join (join row20328 row20329) (join row20330 row20331)) (join (join row20332 row20333) (join row20334 row20335)))) (join (join (join (join row20336 row20337) (join row20338 row20339)) (join (join row20340 row20341) (join row20342 row20343))) (join (join (join row20344 row20345) (join row20346 row20347)) (join (join row20348 row20349) (join row20350 row20351))))))) (join (join (join (join (join (join (join row20352 row20353) (join row20354 row20355)) (join (join row20356 row20357) (join row20358 row20359))) (join (join (join row20360 row20361) (join row20362 row20363)) (join (join row20364 row20365) (join row20366 row20367)))) (join (join (join (join row20368 row20369) (join row20370 row20371)) (join (join row20372 row20373) (join row20374 row20375))) (join (join (join row20376 row20377) (join row20378 row20379)) (join (join row20380 row20381) (join row20382 row20383))))) (join (join (join (join (join row20384 row20385) (join row20386 row20387)) (join (join row20388 row20389) (join row20390 row20391))) (join (join (join row20392 row20393) (join row20394 row20395)) (join (join row20396 row20397) (join row20398 row20399)))) (join (join (join (join row20400 row20401) (join row20402 row20403)) (join (join row20404 row20405) (join row20406 row20407))) (join (join (join row20408 row20409) (join row20410 row20411)) (join (join row20412 row20413) (join row20414 row20415)))))) (join (join (join (join (join (join row20416 row20417) (join row20418 row20419)) (join (join row20420 row20421) (join row20422 row20423))) (join (join (join row20424 row20425) (join row20426 row20427)) (join (join row20428 row20429) (join row20430 row20431)))) (join (join (join (join row20432 row20433) (join row20434 row20435)) (join (join row20436 row20437) (join row20438 row20439))) (join (join (join row20440 row20441) (join row20442 row20443)) (join (join row20444 row20445) (join row20446 row20447))))) (join (join (join (join (join row20448 row20449) (join row20450 row20451)) (join (join row20452 row20453) (join row20454 row20455))) (join (join (join row20456 row20457) (join row20458 row20459)) (join (join row20460 row20461) (join row20462 row20463)))) (join (join (join (join row20464 row20465) (join row20466 row20467)) (join (join row20468 row20469) (join row20470 row20471))) (join (join (join row20472 row20473) (join row20474 row20475)) (join (join row20476 row20477) (join row20478 row20479)))))))))

end Erdos470PrimePairs.Finite
