module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p108971 : Nat.Prime 108971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p641 .nil)))) (by decide +kernel)
private theorem p9664855933 : Nat.Prime 9664855933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (389, 1), (108971, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p389 (.cons p108971 .nil))))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p34543 : Nat.Prime 34543 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (19, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p101 .nil)))) (by decide +kernel)
private theorem p8013977 : Nat.Prime 8013977 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (34543, 1)]) (.cons p2 (.cons p29 (.cons p34543 .nil))) (by decide +kernel)
private theorem p9664856263 : Nat.Prime 9664856263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (67, 1), (8013977, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p8013977 .nil)))) (by decide +kernel)
private theorem row24576 : Covered 24576 24577 :=
  one (certified_pair (j:=24576) (d:=165) p9664855933 p9664856263 (by decide +kernel))
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p8929 : Nat.Prime 8929 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p9665642501 : Nat.Prime 9665642501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 4), (433, 1), (8929, 1)]) (.cons p2 (.cons p5 (.cons p433 (.cons p8929 .nil)))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p18127 : Nat.Prime 18127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p9665642687 : Nat.Prime 9665642687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (5441, 1), (18127, 1)]) (.cons p2 (.cons p7 (.cons p5441 (.cons p18127 .nil)))) (by decide +kernel)
private theorem row24577 : Covered 24577 24578 :=
  one (certified_pair (j:=24577) (d:=93) p9665642501 p9665642687 (by decide +kernel))
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p22921 : Nat.Prime 22921 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 .nil)))) (by decide +kernel)
private theorem p8755823 : Nat.Prime 8755823 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1), (22921, 1)]) (.cons p2 (.cons p191 (.cons p22921 .nil))) (by decide +kernel)
private theorem p52534939 : Nat.Prime 52534939 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (8755823, 1)]) (.cons p2 (.cons p3 (.cons p8755823 .nil))) (by decide +kernel)
private theorem p9666428777 : Nat.Prime 9666428777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (52534939, 1)]) (.cons p2 (.cons p23 (.cons p52534939 .nil))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p5839 : Nat.Prime 5839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p9666429467 : Nat.Prime 9666429467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (29, 1), (73, 1), (5839, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p29 (.cons p73 (.cons p5839 .nil)))))) (by decide +kernel)
private theorem row24578 : Covered 24578 24579 :=
  one (certified_pair (j:=24578) (d:=345) p9666428777 p9666429467 (by decide +kernel))
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p9667215541 : Nat.Prime 9667215541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 5), (5, 1), (29, 1), (113, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p113 (.cons p607 .nil)))))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p9667215823 : Nat.Prime 9667215823 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (73, 1), (499, 1), (4021, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p499 (.cons p4021 .nil)))))) (by decide +kernel)
private theorem row24579 : Covered 24579 24580 :=
  one (certified_pair (j:=24579) (d:=141) p9667215541 p9667215823 (by decide +kernel))
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p403607 : Nat.Prime 403607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (127, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p227 .nil)))) (by decide +kernel)
private theorem p9668002079 : Nat.Prime 9668002079 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (59, 1), (403607, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p59 (.cons p403607 .nil))))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p65324341 : Nat.Prime 65324341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (137, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p883 .nil))))) (by decide +kernel)
private theorem p9668002469 : Nat.Prime 9668002469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (65324341, 1)]) (.cons p2 (.cons p37 (.cons p65324341 .nil))) (by decide +kernel)
private theorem row24580 : Covered 24580 24581 :=
  one (certified_pair (j:=24580) (d:=195) p9668002079 p9668002469 (by decide +kernel))
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p193283 : Nat.Prime 193283 :=
  certified_prime (a:=2) (f:=[(2, 1), (241, 1), (401, 1)]) (.cons p2 (.cons p241 (.cons p401 .nil))) (by decide +kernel)
private theorem p9668788793 : Nat.Prime 9668788793 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 2), (37, 1), (193283, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p193283 .nil)))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p93581 : Nat.Prime 93581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (4679, 1)]) (.cons p2 (.cons p5 (.cons p4679 .nil))) (by decide +kernel)
private theorem p117912061 : Nat.Prime 117912061 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (93581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p93581 .nil))))) (by decide +kernel)
private theorem p9668789003 : Nat.Prime 9668789003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (117912061, 1)]) (.cons p2 (.cons p41 (.cons p117912061 .nil))) (by decide +kernel)
private theorem row24581 : Covered 24581 24582 :=
  one (certified_pair (j:=24581) (d:=105) p9668788793 p9668789003 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p10891 : Nat.Prime 10891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9669574351 : Nat.Prime 9669574351 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (1973, 1), (10891, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1973 (.cons p10891 .nil))))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p52999 : Nat.Prime 52999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p635989 : Nat.Prime 635989 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (52999, 1)]) (.cons p2 (.cons p3 (.cons p52999 .nil))) (by decide +kernel)
private theorem p9669576757 : Nat.Prime 9669576757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (181, 1), (635989, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p635989 .nil))))) (by decide +kernel)
private theorem row24582 : Covered 24582 24583 :=
  one (certified_pair (j:=24582) (d:=1203) p9669574351 p9669576757 (by decide +kernel))
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p9781 : Nat.Prime 9781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p117373 : Nat.Prime 117373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (9781, 1)]) (.cons p2 (.cons p3 (.cons p9781 .nil))) (by decide +kernel)
private theorem p9670361471 : Nat.Prime 9670361471 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (107, 1), (117373, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p107 (.cons p117373 .nil)))))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p259621 : Nat.Prime 259621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (4327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4327 .nil)))) (by decide +kernel)
private theorem p2417590753 : Nat.Prime 2417590753 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (97, 1), (259621, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p259621 .nil)))) (by decide +kernel)
private theorem p9670363013 : Nat.Prime 9670363013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2417590753, 1)]) (.cons p2 (.cons p2417590753 .nil)) (by decide +kernel)
private theorem row24583 : Covered 24583 24584 :=
  one (certified_pair (j:=24583) (d:=771) p9670361471 p9670363013 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3099727 : Nat.Prime 3099727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (73, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p337 .nil))))) (by decide +kernel)
private theorem p241778707 : Nat.Prime 241778707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (3099727, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3099727 .nil)))) (by decide +kernel)
private theorem p9671148281 : Nat.Prime 9671148281 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (241778707, 1)]) (.cons p2 (.cons p5 (.cons p241778707 .nil))) (by decide +kernel)
private theorem p201281 : Nat.Prime 201281 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p62799673 : Nat.Prime 62799673 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (201281, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p201281 .nil)))) (by decide +kernel)
private theorem p9671149643 : Nat.Prime 9671149643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (62799673, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p62799673 .nil)))) (by decide +kernel)
private theorem row24584 : Covered 24584 24585 :=
  one (certified_pair (j:=24584) (d:=681) p9671148281 p9671149643 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6311 : Nat.Prime 6311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p631 .nil))) (by decide +kernel)
private theorem p201953 : Nat.Prime 201953 :=
  certified_prime (a:=3) (f:=[(2, 5), (6311, 1)]) (.cons p2 (.cons p6311 .nil)) (by decide +kernel)
private theorem p5250779 : Nat.Prime 5250779 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (201953, 1)]) (.cons p2 (.cons p13 (.cons p201953 .nil))) (by decide +kernel)
private theorem p9671934919 : Nat.Prime 9671934919 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (307, 1), (5250779, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p5250779 .nil)))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p16573 : Nat.Prime 16573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p9671936509 : Nat.Prime 9671936509 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (29, 1), (43, 1), (16573, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p43 (.cons p16573 .nil)))))) (by decide +kernel)
private theorem row24585 : Covered 24585 24586 :=
  one (certified_pair (j:=24585) (d:=795) p9671934919 p9671936509 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p578789 : Nat.Prime 578789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (2953, 1)]) (.cons p2 (.cons p7 (.cons p2953 .nil))) (by decide +kernel)
private theorem p9672721769 : Nat.Prime 9672721769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (2089, 1), (578789, 1)]) (.cons p2 (.cons p2089 (.cons p578789 .nil))) (by decide +kernel)
private theorem p1719901 : Nat.Prime 1719901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p4836361613 : Nat.Prime 4836361613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (37, 1), (1719901, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p1719901 .nil)))) (by decide +kernel)
private theorem p9672723227 : Nat.Prime 9672723227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4836361613, 1)]) (.cons p2 (.cons p4836361613 .nil)) (by decide +kernel)
private theorem row24586 : Covered 24586 24587 :=
  one (certified_pair (j:=24586) (d:=729) p9672721769 p9672723227 (by decide +kernel))
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p9673509179 : Nat.Prime 9673509179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (37, 1), (67, 1), (3541, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p37 (.cons p67 (.cons p3541 .nil)))))) (by decide +kernel)
private theorem p653969 : Nat.Prime 653969 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (5839, 1)]) (.cons p2 (.cons p7 (.cons p5839 .nil))) (by decide +kernel)
private theorem p9673509449 : Nat.Prime 9673509449 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (43, 2), (653969, 1)]) (.cons p2 (.cons p43 (.cons p653969 .nil))) (by decide +kernel)
private theorem row24587 : Covered 24587 24588 :=
  one (certified_pair (j:=24587) (d:=135) p9673509179 p9673509449 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p9674295661 : Nat.Prime 9674295661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (43, 1), (311, 1), (4019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p311 (.cons p4019 .nil)))))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p9674296663 : Nat.Prime 9674296663 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (281, 1), (317, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p281 (.cons p317 (.cons p787 .nil)))))) (by decide +kernel)
private theorem row24588 : Covered 24588 24589 :=
  one (certified_pair (j:=24588) (d:=501) p9674295661 p9674296663 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1757827 : Nat.Prime 1757827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (1993, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1993 .nil)))) (by decide +kernel)
private theorem p7031309 : Nat.Prime 7031309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1757827, 1)]) (.cons p2 (.cons p1757827 .nil)) (by decide +kernel)
private theorem p14062619 : Nat.Prime 14062619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7031309, 1)]) (.cons p2 (.cons p7031309 .nil)) (by decide +kernel)
private theorem p28125239 : Nat.Prime 28125239 :=
  certified_prime (a:=7) (f:=[(2, 1), (14062619, 1)]) (.cons p2 (.cons p14062619 .nil)) (by decide +kernel)
private theorem p9675082217 : Nat.Prime 9675082217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (43, 1), (28125239, 1)]) (.cons p2 (.cons p43 (.cons p28125239 .nil))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4401767 : Nat.Prime 4401767 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (107, 1), (307, 1)]) (.cons p2 (.cons p67 (.cons p107 (.cons p307 .nil)))) (by decide +kernel)
private theorem p9675083867 : Nat.Prime 9675083867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (157, 1), (4401767, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p4401767 .nil)))) (by decide +kernel)
private theorem row24589 : Covered 24589 24590 :=
  one (certified_pair (j:=24589) (d:=825) p9675082217 p9675083867 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p49169 : Nat.Prime 49169 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (439, 1)]) (.cons p2 (.cons p7 (.cons p439 .nil))) (by decide +kernel)
private theorem p210344983 : Nat.Prime 210344983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (31, 1), (49169, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p49169 .nil))))) (by decide +kernel)
private theorem p9675869219 : Nat.Prime 9675869219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (210344983, 1)]) (.cons p2 (.cons p23 (.cons p210344983 .nil))) (by decide +kernel)
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p85103 : Nat.Prime 85103 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (2503, 1)]) (.cons p2 (.cons p17 (.cons p2503 .nil))) (by decide +kernel)
private theorem p9675870689 : Nat.Prime 9675870689 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (17, 1), (19, 1), (85103, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p85103 .nil))))) (by decide +kernel)
private theorem row24590 : Covered 24590 24591 :=
  one (certified_pair (j:=24590) (d:=735) p9675869219 p9675870689 (by decide +kernel))
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p12527 : Nat.Prime 12527 :=
  certified_prime (a:=5) (f:=[(2, 1), (6263, 1)]) (.cons p2 (.cons p6263 .nil)) (by decide +kernel)
private theorem p84882953 : Nat.Prime 84882953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 2), (12527, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p12527 .nil)))) (by decide +kernel)
private theorem p9676656643 : Nat.Prime 9676656643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (84882953, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p84882953 .nil)))) (by decide +kernel)
private theorem p15217 : Nat.Prime 15217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p91303 : Nat.Prime 91303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (15217, 1)]) (.cons p2 (.cons p3 (.cons p15217 .nil))) (by decide +kernel)
private theorem p9676657153 : Nat.Prime 9676657153 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 9), (3, 2), (23, 1), (91303, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p91303 .nil)))) (by decide +kernel)
private theorem row24591 : Covered 24591 24592 :=
  one (certified_pair (j:=24591) (d:=255) p9676656643 p9676657153 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7842337 : Nat.Prime 7842337 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (151, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p541 .nil)))) (by decide +kernel)
private theorem p9677443859 : Nat.Prime 9677443859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (617, 1), (7842337, 1)]) (.cons p2 (.cons p617 (.cons p7842337 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p9677443889 : Nat.Prime 9677443889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (409, 1), (11119, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p409 (.cons p11119 .nil))))) (by decide +kernel)
private theorem row24592 : Covered 24592 24593 :=
  one (certified_pair (j:=24592) (d:=15) p9677443859 p9677443889 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p104183 : Nat.Prime 104183 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (4007, 1)]) (.cons p2 (.cons p13 (.cons p4007 .nil))) (by decide +kernel)
private theorem p208367 : Nat.Prime 208367 :=
  certified_prime (a:=5) (f:=[(2, 1), (104183, 1)]) (.cons p2 (.cons p104183 .nil)) (by decide +kernel)
private theorem p9678230417 : Nat.Prime 9678230417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (2903, 1), (208367, 1)]) (.cons p2 (.cons p2903 (.cons p208367 .nil))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p25423 : Nat.Prime 25423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p223 .nil)))) (by decide +kernel)
private theorem p31422829 : Nat.Prime 31422829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1), (25423, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p25423 .nil)))) (by decide +kernel)
private theorem p691302239 : Nat.Prime 691302239 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (31422829, 1)]) (.cons p2 (.cons p11 (.cons p31422829 .nil))) (by decide +kernel)
private theorem p9678231347 : Nat.Prime 9678231347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (691302239, 1)]) (.cons p2 (.cons p7 (.cons p691302239 .nil))) (by decide +kernel)
private theorem row24593 : Covered 24593 24594 :=
  one (certified_pair (j:=24593) (d:=465) p9678230417 p9678231347 (by decide +kernel))
private theorem p10111 : Nat.Prime 10111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p26591 : Nat.Prime 26591 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (2659, 1)]) (.cons p2 (.cons p5 (.cons p2659 .nil))) (by decide +kernel)
private theorem p9679017637 : Nat.Prime 9679017637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (10111, 1), (26591, 1)]) (.cons p2 (.cons p3 (.cons p10111 (.cons p26591 .nil)))) (by decide +kernel)
private theorem p1025537 : Nat.Prime 1025537 :=
  certified_prime (a:=3) (f:=[(2, 9), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p9679018207 : Nat.Prime 9679018207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (13, 1), (1025537, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p1025537 .nil))))) (by decide +kernel)
private theorem row24594 : Covered 24594 24595 :=
  one (certified_pair (j:=24594) (d:=285) p9679017637 p9679018207 (by decide +kernel))
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p67219 : Nat.Prime 67219 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (17, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p659 .nil)))) (by decide +kernel)
private theorem p9679804877 : Nat.Prime 9679804877 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (37, 1), (139, 1), (67219, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p139 (.cons p67219 .nil))))) (by decide +kernel)
private theorem p32029 : Nat.Prime 32029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p157 .nil)))) (by decide +kernel)
private theorem p13260007 : Nat.Prime 13260007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (32029, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p32029 .nil)))) (by decide +kernel)
private theorem p9679805111 : Nat.Prime 9679805111 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (73, 1), (13260007, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p13260007 .nil)))) (by decide +kernel)
private theorem row24595 : Covered 24595 24596 :=
  one (certified_pair (j:=24595) (d:=117) p9679804877 p9679805111 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p6301 : Nat.Prime 6301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9680591759 : Nat.Prime 9680591759 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (17, 1), (73, 1), (619, 1), (6301, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p619 (.cons p6301 .nil))))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p2143621 : Nat.Prime 2143621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11909, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11909 .nil)))) (by decide +kernel)
private theorem p9680592437 : Nat.Prime 9680592437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1129, 1), (2143621, 1)]) (.cons p2 (.cons p1129 (.cons p2143621 .nil))) (by decide +kernel)
private theorem row24596 : Covered 24596 24597 :=
  one (certified_pair (j:=24596) (d:=339) p9680591759 p9680592437 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p548831 : Nat.Prime 548831 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (71, 1), (773, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p773 .nil)))) (by decide +kernel)
private theorem p322712629 : Nat.Prime 322712629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (548831, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p548831 .nil)))) (by decide +kernel)
private theorem p9681378871 : Nat.Prime 9681378871 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (322712629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p322712629 .nil)))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p1038329 : Nat.Prime 1038329 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1), (1213, 1)]) (.cons p2 (.cons p107 (.cons p1213 .nil))) (by decide +kernel)
private theorem p9681379597 : Nat.Prime 9681379597 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (37, 1), (1038329, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p1038329 .nil))))) (by decide +kernel)
private theorem row24597 : Covered 24597 24598 :=
  one (certified_pair (j:=24597) (d:=363) p9681378871 p9681379597 (by decide +kernel))
private theorem p29201 : Nat.Prime 29201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p58403 : Nat.Prime 58403 :=
  certified_prime (a:=2) (f:=[(2, 1), (29201, 1)]) (.cons p2 (.cons p29201 .nil)) (by decide +kernel)
private theorem p82891 : Nat.Prime 82891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p307 .nil)))) (by decide +kernel)
private theorem p9682166147 : Nat.Prime 9682166147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (58403, 1), (82891, 1)]) (.cons p2 (.cons p58403 (.cons p82891 .nil))) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1990577 : Nat.Prime 1990577 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (2539, 1)]) (.cons p2 (.cons p7 (.cons p2539 .nil))) (by decide +kernel)
private theorem p75641927 : Nat.Prime 75641927 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1990577, 1)]) (.cons p2 (.cons p19 (.cons p1990577 .nil))) (by decide +kernel)
private theorem p9682166657 : Nat.Prime 9682166657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (75641927, 1)]) (.cons p2 (.cons p75641927 .nil)) (by decide +kernel)
private theorem row24598 : Covered 24598 24599 :=
  one (certified_pair (j:=24598) (d:=255) p9682166147 p9682166657 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p63703639 : Nat.Prime 63703639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (313, 1), (3769, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p3769 .nil)))) (by decide +kernel)
private theorem p254814557 : Nat.Prime 254814557 :=
  certified_prime (a:=2) (f:=[(2, 2), (63703639, 1)]) (.cons p2 (.cons p63703639 .nil)) (by decide +kernel)
private theorem p9682953167 : Nat.Prime 9682953167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (254814557, 1)]) (.cons p2 (.cons p19 (.cons p254814557 .nil))) (by decide +kernel)
private theorem p154937 : Nat.Prime 154937 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1), (181, 1)]) (.cons p2 (.cons p107 (.cons p181 .nil))) (by decide +kernel)
private theorem p929623 : Nat.Prime 929623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (154937, 1)]) (.cons p2 (.cons p3 (.cons p154937 .nil))) (by decide +kernel)
private theorem p11155477 : Nat.Prime 11155477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (929623, 1)]) (.cons p2 (.cons p3 (.cons p929623 .nil))) (by decide +kernel)
private theorem p9682954037 : Nat.Prime 9682954037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (11155477, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p11155477 .nil)))) (by decide +kernel)
private theorem row24599 : Covered 24599 24600 :=
  one (certified_pair (j:=24599) (d:=435) p9682953167 p9682954037 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p922261 : Nat.Prime 922261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p809 .nil))))) (by decide +kernel)
private theorem p9683740501 : Nat.Prime 9683740501 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (7, 1), (922261, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p922261 .nil))))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p2934467 : Nat.Prime 2934467 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (67, 1), (359, 1)]) (.cons p2 (.cons p61 (.cons p67 (.cons p359 .nil)))) (by decide +kernel)
private theorem p146723351 : Nat.Prime 146723351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (2934467, 1)]) (.cons p2 (.cons p5 (.cons p2934467 .nil))) (by decide +kernel)
private theorem p9683741167 : Nat.Prime 9683741167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (146723351, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p146723351 .nil)))) (by decide +kernel)
private theorem row24600 : Covered 24600 24601 :=
  one (certified_pair (j:=24600) (d:=333) p9683740501 p9683741167 (by decide +kernel))
private theorem p580607 : Nat.Prime 580607 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (137, 1), (163, 1)]) (.cons p2 (.cons p13 (.cons p137 (.cons p163 .nil)))) (by decide +kernel)
private theorem p3483643 : Nat.Prime 3483643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (580607, 1)]) (.cons p2 (.cons p3 (.cons p580607 .nil))) (by decide +kernel)
private theorem p4842263771 : Nat.Prime 4842263771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (139, 1), (3483643, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p3483643 .nil)))) (by decide +kernel)
private theorem p9684527543 : Nat.Prime 9684527543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4842263771, 1)]) (.cons p2 (.cons p4842263771 .nil)) (by decide +kernel)
private theorem p14431 : Nat.Prime 14431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p9684528653 : Nat.Prime 9684528653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (71, 1), (139, 1), (14431, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p139 (.cons p14431 .nil))))) (by decide +kernel)
private theorem row24601 : Covered 24601 24602 :=
  one (certified_pair (j:=24601) (d:=555) p9684527543 p9684528653 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p10131083 : Nat.Prime 10131083 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (22921, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p22921 .nil)))) (by decide +kernel)
private theorem p9685315349 : Nat.Prime 9685315349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (239, 1), (10131083, 1)]) (.cons p2 (.cons p239 (.cons p10131083 .nil))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8087 : Nat.Prime 8087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p13 (.cons p311 .nil))) (by decide +kernel)
private theorem p12777461 : Nat.Prime 12777461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (79, 1), (8087, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p8087 .nil)))) (by decide +kernel)
private theorem p9685315439 : Nat.Prime 9685315439 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (379, 1), (12777461, 1)]) (.cons p2 (.cons p379 (.cons p12777461 .nil))) (by decide +kernel)
private theorem row24602 : Covered 24602 24603 :=
  one (certified_pair (j:=24602) (d:=45) p9685315349 p9685315439 (by decide +kernel))
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p9686102161 : Nat.Prime 9686102161 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (47, 1), (61, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p61 (.cons p2011 .nil))))))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p22943 : Nat.Prime 22943 :=
  certified_prime (a:=5) (f:=[(2, 1), (11471, 1)]) (.cons p2 (.cons p11471 .nil)) (by decide +kernel)
private theorem p45887 : Nat.Prime 45887 :=
  certified_prime (a:=5) (f:=[(2, 1), (22943, 1)]) (.cons p2 (.cons p22943 .nil)) (by decide +kernel)
private theorem p9686103283 : Nat.Prime 9686103283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (1303, 1), (45887, 1)]) (.cons p2 (.cons p3 (.cons p1303 (.cons p45887 .nil)))) (by decide +kernel)
private theorem row24603 : Covered 24603 24604 :=
  one (certified_pair (j:=24603) (d:=561) p9686102161 p9686103283 (by decide +kernel))
private theorem p968689 : Nat.Prime 968689 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1), (31, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9686890001 : Nat.Prime 9686890001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 4), (968689, 1)]) (.cons p2 (.cons p5 (.cons p968689 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p632221 : Nat.Prime 632221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (41, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p257 .nil))))) (by decide +kernel)
private theorem p9686890163 : Nat.Prime 9686890163 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (163, 1), (632221, 1)]) (.cons p2 (.cons p47 (.cons p163 (.cons p632221 .nil)))) (by decide +kernel)
private theorem row24604 : Covered 24604 24605 :=
  one (certified_pair (j:=24604) (d:=81) p9686890001 p9686890163 (by decide +kernel))
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p27427 : Nat.Prime 27427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p653 .nil)))) (by decide +kernel)
private theorem p438833 : Nat.Prime 438833 :=
  certified_prime (a:=3) (f:=[(2, 4), (27427, 1)]) (.cons p2 (.cons p27427 .nil)) (by decide +kernel)
private theorem p9687677309 : Nat.Prime 9687677309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5519, 1), (438833, 1)]) (.cons p2 (.cons p5519 (.cons p438833 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p60449 : Nat.Prime 60449 :=
  certified_prime (a:=3) (f:=[(2, 5), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p9687677639 : Nat.Prime 9687677639 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (227, 1), (353, 1), (60449, 1)]) (.cons p2 (.cons p227 (.cons p353 (.cons p60449 .nil)))) (by decide +kernel)
private theorem row24605 : Covered 24605 24606 :=
  one (certified_pair (j:=24605) (d:=165) p9687677309 p9687677639 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p98101 : Nat.Prime 98101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p981011 : Nat.Prime 981011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (98101, 1)]) (.cons p2 (.cons p5 (.cons p98101 .nil))) (by decide +kernel)
private theorem p9688464637 : Nat.Prime 9688464637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (823, 1), (981011, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p981011 .nil)))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p6607 : Nat.Prime 6607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p244399 : Nat.Prime 244399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p9688465159 : Nat.Prime 9688465159 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (6607, 1), (244399, 1)]) (.cons p2 (.cons p3 (.cons p6607 (.cons p244399 .nil)))) (by decide +kernel)
private theorem row24606 : Covered 24606 24607 :=
  one (certified_pair (j:=24606) (d:=261) p9688464637 p9688465159 (by decide +kernel))
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p128549 : Nat.Prime 128549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4591, 1)]) (.cons p2 (.cons p7 (.cons p4591 .nil))) (by decide +kernel)
private theorem p9689252327 : Nat.Prime 9689252327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 2), (223, 1), (128549, 1)]) (.cons p2 (.cons p13 (.cons p223 (.cons p128549 .nil)))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p242231309 : Nat.Prime 242231309 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (107, 1), (2237, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p107 (.cons p2237 .nil))))) (by decide +kernel)
private theorem p484462619 : Nat.Prime 484462619 :=
  certified_prime (a:=2) (f:=[(2, 1), (242231309, 1)]) (.cons p2 (.cons p242231309 .nil)) (by decide +kernel)
private theorem p9689252381 : Nat.Prime 9689252381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (484462619, 1)]) (.cons p2 (.cons p5 (.cons p484462619 .nil))) (by decide +kernel)
private theorem row24607 : Covered 24607 24608 :=
  one (certified_pair (j:=24607) (d:=27) p9689252327 p9689252381 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p9439 : Nat.Prime 9439 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p156290963 : Nat.Prime 156290963 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (487, 1), (9439, 1)]) (.cons p2 (.cons p17 (.cons p487 (.cons p9439 .nil)))) (by decide +kernel)
private theorem p9690039707 : Nat.Prime 9690039707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (156290963, 1)]) (.cons p2 (.cons p31 (.cons p156290963 .nil))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p9690039977 : Nat.Prime 9690039977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 2), (439, 1), (7643, 1)]) (.cons p2 (.cons p19 (.cons p439 (.cons p7643 .nil)))) (by decide +kernel)
private theorem row24608 : Covered 24608 24609 :=
  one (certified_pair (j:=24608) (d:=135) p9690039707 p9690039977 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p17939 : Nat.Prime 17939 :=
  certified_prime (a:=2) (f:=[(2, 1), (8969, 1)]) (.cons p2 (.cons p8969 .nil)) (by decide +kernel)
private theorem p9690827191 : Nat.Prime 9690827191 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (1637, 1), (17939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1637 (.cons p17939 .nil)))))) (by decide +kernel)
private theorem p38237 : Nat.Prime 38237 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (79, 1)]) (.cons p2 (.cons p11 (.cons p79 .nil))) (by decide +kernel)
private theorem p229423 : Nat.Prime 229423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (38237, 1)]) (.cons p2 (.cons p3 (.cons p38237 .nil))) (by decide +kernel)
private theorem p807568961 : Nat.Prime 807568961 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (11, 1), (229423, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p229423 .nil)))) (by decide +kernel)
private theorem p9690827533 : Nat.Prime 9690827533 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (807568961, 1)]) (.cons p2 (.cons p3 (.cons p807568961 .nil))) (by decide +kernel)
private theorem row24609 : Covered 24609 24610 :=
  one (certified_pair (j:=24609) (d:=171) p9690827191 p9690827533 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6389 : Nat.Prime 6389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1597, 1)]) (.cons p2 (.cons p1597 .nil)) (by decide +kernel)
private theorem p9691614659 : Nat.Prime 9691614659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (19, 2), (191, 1), (6389, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p191 (.cons p6389 .nil))))) (by decide +kernel)
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p151431487 : Nat.Prime 151431487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4583, 1), (5507, 1)]) (.cons p2 (.cons p3 (.cons p4583 (.cons p5507 .nil)))) (by decide +kernel)
private theorem p9691615169 : Nat.Prime 9691615169 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (151431487, 1)]) (.cons p2 (.cons p151431487 .nil)) (by decide +kernel)
private theorem row24610 : Covered 24610 24611 :=
  one (certified_pair (j:=24610) (d:=255) p9691614659 p9691615169 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p9692402459 : Nat.Prime 9692402459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (683, 1), (1163, 1), (6101, 1)]) (.cons p2 (.cons p683 (.cons p1163 (.cons p6101 .nil)))) (by decide +kernel)
private theorem p96461 : Nat.Prime 96461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p7716881 : Nat.Prime 7716881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (96461, 1)]) (.cons p2 (.cons p5 (.cons p96461 .nil))) (by decide +kernel)
private theorem p9692402537 : Nat.Prime 9692402537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (157, 1), (7716881, 1)]) (.cons p2 (.cons p157 (.cons p7716881 .nil))) (by decide +kernel)
private theorem row24611 : Covered 24611 24612 :=
  one (certified_pair (j:=24611) (d:=39) p9692402459 p9692402537 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p9693189661 : Nat.Prime 9693189661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (41, 1), (73, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p41 (.cons p73 (.cons p701 .nil)))))))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p179503529 : Nat.Prime 179503529 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (599, 1), (797, 1)]) (.cons p2 (.cons p47 (.cons p599 (.cons p797 .nil)))) (by decide +kernel)
private theorem p9693190567 : Nat.Prime 9693190567 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (179503529, 1)]) (.cons p2 (.cons p3 (.cons p179503529 .nil))) (by decide +kernel)
private theorem row24612 : Covered 24612 24613 :=
  one (certified_pair (j:=24612) (d:=453) p9693189661 p9693190567 (by decide +kernel))
private theorem p21001 : Nat.Prime 21001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p115399 : Nat.Prime 115399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (2137, 1)]) (.cons p2 (.cons p3 (.cons p2137 .nil))) (by decide +kernel)
private theorem p9693977597 : Nat.Prime 9693977597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (21001, 1), (115399, 1)]) (.cons p2 (.cons p21001 (.cons p115399 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p29437 : Nat.Prime 29437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p223 .nil)))) (by decide +kernel)
private theorem p470993 : Nat.Prime 470993 :=
  certified_prime (a:=3) (f:=[(2, 4), (29437, 1)]) (.cons p2 (.cons p29437 .nil)) (by decide +kernel)
private theorem p9693977927 : Nat.Prime 9693977927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (251, 1), (470993, 1)]) (.cons p2 (.cons p41 (.cons p251 (.cons p470993 .nil)))) (by decide +kernel)
private theorem row24613 : Covered 24613 24614 :=
  one (certified_pair (j:=24613) (d:=165) p9693977597 p9693977927 (by decide +kernel))
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p9694765043 : Nat.Prime 9694765043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (151, 1), (5077, 1), (6323, 1)]) (.cons p2 (.cons p151 (.cons p5077 (.cons p6323 .nil)))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p71327 : Nat.Prime 71327 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1877, 1)]) (.cons p2 (.cons p19 (.cons p1877 .nil))) (by decide +kernel)
private theorem p9694765841 : Nat.Prime 9694765841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (1699, 1), (71327, 1)]) (.cons p2 (.cons p5 (.cons p1699 (.cons p71327 .nil)))) (by decide +kernel)
private theorem row24614 : Covered 24614 24615 :=
  one (certified_pair (j:=24614) (d:=399) p9694765043 p9694765841 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10292519 : Nat.Prime 10292519 :=
  certified_prime (a:=17) (f:=[(2, 1), (1559, 1), (3301, 1)]) (.cons p2 (.cons p1559 (.cons p3301 .nil))) (by decide +kernel)
private theorem p9695552899 : Nat.Prime 9695552899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (157, 1), (10292519, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p10292519 .nil)))) (by decide +kernel)
private theorem p12637 : Nat.Prime 12637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p227467 : Nat.Prime 227467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (12637, 1)]) (.cons p2 (.cons p3 (.cons p12637 .nil))) (by decide +kernel)
private theorem p9695553409 : Nat.Prime 9695553409 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 7), (3, 2), (37, 1), (227467, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p227467 .nil)))) (by decide +kernel)
private theorem row24615 : Covered 24615 24616 :=
  one (certified_pair (j:=24615) (d:=255) p9695552899 p9695553409 (by decide +kernel))
private theorem p8581 : Nat.Prime 8581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p51487 : Nat.Prime 51487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8581, 1)]) (.cons p2 (.cons p3 (.cons p8581 .nil))) (by decide +kernel)
private theorem p9696340763 : Nat.Prime 9696340763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (191, 1), (51487, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p191 (.cons p51487 .nil))))) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p64153 : Nat.Prime 64153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 6), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p9696341033 : Nat.Prime 9696341033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (2699, 1), (64153, 1)]) (.cons p2 (.cons p7 (.cons p2699 (.cons p64153 .nil)))) (by decide +kernel)
private theorem row24616 : Covered 24616 24617 :=
  one (certified_pair (j:=24616) (d:=135) p9696340763 p9696341033 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p936197 : Nat.Prime 936197 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (5443, 1)]) (.cons p2 (.cons p43 (.cons p5443 .nil))) (by decide +kernel)
private theorem p9697128527 : Nat.Prime 9697128527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5179, 1), (936197, 1)]) (.cons p2 (.cons p5179 (.cons p936197 .nil))) (by decide +kernel)
private theorem p8933 : Nat.Prime 8933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p54277 : Nat.Prime 54277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (4523, 1)]) (.cons p2 (.cons p3 (.cons p4523 .nil))) (by decide +kernel)
private theorem p9697128821 : Nat.Prime 9697128821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (8933, 1), (54277, 1)]) (.cons p2 (.cons p5 (.cons p8933 (.cons p54277 .nil)))) (by decide +kernel)
private theorem row24617 : Covered 24617 24618 :=
  one (certified_pair (j:=24617) (d:=147) p9697128527 p9697128821 (by decide +kernel))
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p3346417 : Nat.Prime 3346417 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (17, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1367 .nil)))) (by decide +kernel)
private theorem p9697916467 : Nat.Prime 9697916467 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (3346417, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p3346417 .nil))))) (by decide +kernel)
private theorem p33769 : Nat.Prime 33769 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p9697916497 : Nat.Prime 9697916497 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (31, 1), (193, 1), (33769, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p193 (.cons p33769 .nil))))) (by decide +kernel)
private theorem row24618 : Covered 24618 24619 :=
  one (certified_pair (j:=24618) (d:=15) p9697916467 p9697916497 (by decide +kernel))
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p14143 : Nat.Prime 14143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p2357 .nil))) (by decide +kernel)
private theorem p303084491 : Nat.Prime 303084491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (2143, 1), (14143, 1)]) (.cons p2 (.cons p5 (.cons p2143 (.cons p14143 .nil)))) (by decide +kernel)
private theorem p9698703713 : Nat.Prime 9698703713 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (303084491, 1)]) (.cons p2 (.cons p303084491 .nil)) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p14475679 : Nat.Prime 14475679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (53, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p929 .nil))))) (by decide +kernel)
private theorem p9698704931 : Nat.Prime 9698704931 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (67, 1), (14475679, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p14475679 .nil)))) (by decide +kernel)
private theorem row24619 : Covered 24619 24620 :=
  one (certified_pair (j:=24619) (d:=609) p9698703713 p9698704931 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p1926031 : Nat.Prime 1926031 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (31, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p31 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p4849746059 : Nat.Prime 4849746059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1259, 1), (1926031, 1)]) (.cons p2 (.cons p1259 (.cons p1926031 .nil))) (by decide +kernel)
private theorem p9699492119 : Nat.Prime 9699492119 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (4849746059, 1)]) (.cons p2 (.cons p4849746059 .nil)) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2424873067 : Nat.Prime 2424873067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (53, 1), (167, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p53 (.cons p167 (.cons p593 .nil))))))) (by decide +kernel)
private theorem p9699492269 : Nat.Prime 9699492269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2424873067, 1)]) (.cons p2 (.cons p2424873067 .nil)) (by decide +kernel)
private theorem row24620 : Covered 24620 24621 :=
  one (certified_pair (j:=24620) (d:=75) p9699492119 p9699492269 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1616713303 : Nat.Prime 1616713303 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (31, 1), (89, 1), (127, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p89 (.cons p127 (.cons p769 .nil)))))) (by decide +kernel)
private theorem p9700279819 : Nat.Prime 9700279819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1616713303, 1)]) (.cons p2 (.cons p3 (.cons p1616713303 .nil))) (by decide +kernel)
private theorem p1398541 : Nat.Prime 1398541 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p163 .nil)))))) (by decide +kernel)
private theorem p9700280377 : Nat.Prime 9700280377 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (17, 2), (1398541, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1398541 .nil)))) (by decide +kernel)
private theorem row24621 : Covered 24621 24622 :=
  one (certified_pair (j:=24621) (d:=279) p9700279819 p9700280377 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p303158369 : Nat.Prime 303158369 :=
  certified_prime (a:=3) (f:=[(2, 5), (97, 1), (101, 1), (967, 1)]) (.cons p2 (.cons p97 (.cons p101 (.cons p967 .nil)))) (by decide +kernel)
private theorem p9701067809 : Nat.Prime 9701067809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (303158369, 1)]) (.cons p2 (.cons p303158369 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p15091 : Nat.Prime 15091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p9701068259 : Nat.Prime 9701068259 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (37, 1), (73, 1), (15091, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 (.cons p73 (.cons p15091 .nil)))))) (by decide +kernel)
private theorem row24622 : Covered 24622 24623 :=
  one (certified_pair (j:=24622) (d:=225) p9701067809 p9701068259 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p10433 : Nat.Prime 10433 :=
  certified_prime (a:=3) (f:=[(2, 6), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p4850927681 : Nat.Prime 4850927681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (1453, 1), (10433, 1)]) (.cons p2 (.cons p5 (.cons p1453 (.cons p10433 .nil)))) (by decide +kernel)
private theorem p9701855363 : Nat.Prime 9701855363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4850927681, 1)]) (.cons p2 (.cons p4850927681 .nil)) (by decide +kernel)
private theorem p2165593 : Nat.Prime 2165593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p631 .nil))))) (by decide +kernel)
private theorem p9701856641 : Nat.Prime 9701856641 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 7), (5, 1), (7, 1), (2165593, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2165593 .nil)))) (by decide +kernel)
private theorem row24623 : Covered 24623 24624 :=
  one (certified_pair (j:=24623) (d:=639) p9701855363 p9701856641 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9702643861 : Nat.Prime 9702643861 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 2), (3, 3), (5, 1), (7, 2), (13, 1), (67, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p67 (.cons p421 .nil))))))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p257953 : Nat.Prime 257953 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p2687 .nil))) (by decide +kernel)
private theorem p9702644143 : Nat.Prime 9702644143 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (6269, 1), (257953, 1)]) (.cons p2 (.cons p3 (.cons p6269 (.cons p257953 .nil)))) (by decide +kernel)
private theorem row24624 : Covered 24624 24625 :=
  one (certified_pair (j:=24624) (d:=141) p9702643861 p9702644143 (by decide +kernel))
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p9703431839 : Nat.Prime 9703431839 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (151, 1), (4723, 1), (6803, 1)]) (.cons p2 (.cons p151 (.cons p4723 (.cons p6803 .nil)))) (by decide +kernel)
private theorem p7001 : Nat.Prime 7001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p210031 : Nat.Prime 210031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7001, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7001 .nil)))) (by decide +kernel)
private theorem p346551151 : Nat.Prime 346551151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (210031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p210031 .nil))))) (by decide +kernel)
private theorem p9703432229 : Nat.Prime 9703432229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (346551151, 1)]) (.cons p2 (.cons p7 (.cons p346551151 .nil))) (by decide +kernel)
private theorem row24625 : Covered 24625 24626 :=
  one (certified_pair (j:=24625) (d:=195) p9703431839 p9703432229 (by decide +kernel))
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p73277 : Nat.Prime 73277 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (2617, 1)]) (.cons p2 (.cons p7 (.cons p2617 .nil))) (by decide +kernel)
private theorem p54518089 : Nat.Prime 54518089 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (31, 1), (73277, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p73277 .nil)))) (by decide +kernel)
private theorem p9704219843 : Nat.Prime 9704219843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (89, 1), (54518089, 1)]) (.cons p2 (.cons p89 (.cons p54518089 .nil))) (by decide +kernel)
private theorem p9704220353 : Nat.Prime 9704220353 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (23, 1), (29, 1), (281, 1), (809, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p281 (.cons p809 .nil))))) (by decide +kernel)
private theorem row24626 : Covered 24626 24627 :=
  one (certified_pair (j:=24626) (d:=255) p9704219843 p9704220353 (by decide +kernel))
private theorem p20149 : Nat.Prime 20149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p26759 : Nat.Prime 26759 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (787, 1)]) (.cons p2 (.cons p17 (.cons p787 .nil))) (by decide +kernel)
private theorem p9705007639 : Nat.Prime 9705007639 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (20149, 1), (26759, 1)]) (.cons p2 (.cons p3 (.cons p20149 (.cons p26759 .nil)))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p10237351 : Nat.Prime 10237351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (139, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p491 .nil))))) (by decide +kernel)
private theorem p9705008749 : Nat.Prime 9705008749 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (79, 1), (10237351, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p10237351 .nil)))) (by decide +kernel)
private theorem row24627 : Covered 24627 24628 :=
  one (certified_pair (j:=24627) (d:=555) p9705007639 p9705008749 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p13451 : Nat.Prime 13451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p26903 : Nat.Prime 26903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13451, 1)]) (.cons p2 (.cons p13451 .nil)) (by decide +kernel)
private theorem p9705795311 : Nat.Prime 9705795311 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (43, 1), (839, 1), (26903, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p839 (.cons p26903 .nil))))) (by decide +kernel)
private theorem p230017 : Nat.Prime 230017 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p599 .nil))) (by decide +kernel)
private theorem p9705797333 : Nat.Prime 9705797333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (137, 1), (230017, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p137 (.cons p230017 .nil))))) (by decide +kernel)
private theorem row24628 : Covered 24628 24629 :=
  one (certified_pair (j:=24628) (d:=1011) p9705795311 p9705797333 (by decide +kernel))
private theorem p118372981 : Nat.Prime 118372981 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (43, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p43 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p9706584443 : Nat.Prime 9706584443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (118372981, 1)]) (.cons p2 (.cons p41 (.cons p118372981 .nil))) (by decide +kernel)
private theorem p3568597 : Nat.Prime 3568597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (53, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 (.cons p181 .nil))))) (by decide +kernel)
private theorem p14274389 : Nat.Prime 14274389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3568597, 1)]) (.cons p2 (.cons p3568597 .nil)) (by decide +kernel)
private theorem p9706584521 : Nat.Prime 9706584521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (14274389, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p14274389 .nil)))) (by decide +kernel)
private theorem row24629 : Covered 24629 24630 :=
  one (certified_pair (j:=24629) (d:=39) p9706584443 p9706584521 (by decide +kernel))
private theorem p62467 : Nat.Prime 62467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p359 .nil)))) (by decide +kernel)
private theorem p9707371801 : Nat.Prime 9707371801 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (37, 1), (62467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p62467 .nil)))))) (by decide +kernel)
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p16369 : Nat.Prime 16369 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9707373547 : Nat.Prime 9707373547 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (7603, 1), (16369, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p7603 (.cons p16369 .nil))))) (by decide +kernel)
private theorem row24630 : Covered 24630 24631 :=
  one (certified_pair (j:=24630) (d:=873) p9707371801 p9707373547 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2720897 : Nat.Prime 2720897 :=
  certified_prime (a:=3) (f:=[(2, 7), (29, 1), (733, 1)]) (.cons p2 (.cons p29 (.cons p733 .nil))) (by decide +kernel)
private theorem p4854080249 : Nat.Prime 4854080249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (223, 1), (2720897, 1)]) (.cons p2 (.cons p223 (.cons p2720897 .nil))) (by decide +kernel)
private theorem p9708160499 : Nat.Prime 9708160499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4854080249, 1)]) (.cons p2 (.cons p4854080249 .nil)) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p852191 : Nat.Prime 852191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (2749, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p2749 .nil)))) (by decide +kernel)
private theorem p6817529 : Nat.Prime 6817529 :=
  certified_prime (a:=3) (f:=[(2, 3), (852191, 1)]) (.cons p2 (.cons p852191 .nil)) (by decide +kernel)
private theorem p9708161297 : Nat.Prime 9708161297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (89, 1), (6817529, 1)]) (.cons p2 (.cons p89 (.cons p6817529 .nil))) (by decide +kernel)
private theorem row24631 : Covered 24631 24632 :=
  one (certified_pair (j:=24631) (d:=399) p9708160499 p9708161297 (by decide +kernel))
private theorem p138699271 : Nat.Prime 138699271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (31, 1), (73, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p73 (.cons p227 .nil)))))) (by decide +kernel)
private theorem p9708948971 : Nat.Prime 9708948971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (138699271, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p138699271 .nil)))) (by decide +kernel)
private theorem p52766029 : Nat.Prime 52766029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (17, 1), (109, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p109 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p9708949337 : Nat.Prime 9708949337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (52766029, 1)]) (.cons p2 (.cons p23 (.cons p52766029 .nil))) (by decide +kernel)
private theorem row24632 : Covered 24632 24633 :=
  one (certified_pair (j:=24632) (d:=183) p9708948971 p9708949337 (by decide +kernel))
private theorem p1216759 : Nat.Prime 1216759 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (17, 1), (79, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 (.cons p151 .nil))))) (by decide +kernel)
private theorem p9709736821 : Nat.Prime 9709736821 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (19, 1), (1216759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p1216759 .nil)))))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p5842201 : Nat.Prime 5842201 :=
  certified_prime (a:=41) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p9709738063 : Nat.Prime 9709738063 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (277, 1), (5842201, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p5842201 .nil)))) (by decide +kernel)
private theorem row24633 : Covered 24633 24634 :=
  one (certified_pair (j:=24633) (d:=621) p9709736821 p9709738063 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p414413 : Nat.Prime 414413 :=
  certified_prime (a:=2) (f:=[(2, 2), (313, 1), (331, 1)]) (.cons p2 (.cons p313 (.cons p331 .nil))) (by decide +kernel)
private theorem p9710525417 : Nat.Prime 9710525417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (29, 1), (101, 1), (414413, 1)]) (.cons p2 (.cons p29 (.cons p101 (.cons p414413 .nil)))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p131071 : Nat.Prime 131071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p257 .nil))))) (by decide +kernel)
private theorem p9710526107 : Nat.Prime 9710526107 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (2179, 1), (131071, 1)]) (.cons p2 (.cons p17 (.cons p2179 (.cons p131071 .nil)))) (by decide +kernel)
private theorem row24634 : Covered 24634 24635 :=
  one (certified_pair (j:=24634) (d:=345) p9710525417 p9710526107 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p16889 : Nat.Prime 16889 :=
  certified_prime (a:=3) (f:=[(2, 3), (2111, 1)]) (.cons p2 (.cons p2111 .nil)) (by decide +kernel)
private theorem p5100479 : Nat.Prime 5100479 :=
  certified_prime (a:=13) (f:=[(2, 1), (151, 1), (16889, 1)]) (.cons p2 (.cons p151 (.cons p16889 .nil))) (by decide +kernel)
private theorem p10200959 : Nat.Prime 10200959 :=
  certified_prime (a:=13) (f:=[(2, 1), (5100479, 1)]) (.cons p2 (.cons p5100479 .nil)) (by decide +kernel)
private theorem p142813427 : Nat.Prime 142813427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (10200959, 1)]) (.cons p2 (.cons p7 (.cons p10200959 .nil))) (by decide +kernel)
private theorem p9711313037 : Nat.Prime 9711313037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (142813427, 1)]) (.cons p2 (.cons p17 (.cons p142813427 .nil))) (by decide +kernel)
private theorem p95153 : Nat.Prime 95153 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (313, 1)]) (.cons p2 (.cons p19 (.cons p313 .nil))) (by decide +kernel)
private theorem p971131519 : Nat.Prime 971131519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (7, 1), (95153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p95153 .nil)))) (by decide +kernel)
private theorem p9711315191 : Nat.Prime 9711315191 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (971131519, 1)]) (.cons p2 (.cons p5 (.cons p971131519 .nil))) (by decide +kernel)
private theorem row24635 : Covered 24635 24636 :=
  one (certified_pair (j:=24635) (d:=1077) p9711313037 p9711315191 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p13297 : Nat.Prime 13297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p9712102207 : Nat.Prime 9712102207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1), (149, 1), (13297, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p149 (.cons p13297 .nil)))))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p116687 : Nat.Prime 116687 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (1423, 1)]) (.cons p2 (.cons p41 (.cons p1423 .nil))) (by decide +kernel)
private theorem p933497 : Nat.Prime 933497 :=
  certified_prime (a:=3) (f:=[(2, 3), (116687, 1)]) (.cons p2 (.cons p116687 .nil)) (by decide +kernel)
private theorem p9712102789 : Nat.Prime 9712102789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (17, 2), (933497, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p933497 .nil)))) (by decide +kernel)
private theorem row24636 : Covered 24636 24637 :=
  one (certified_pair (j:=24636) (d:=291) p9712102207 p9712102789 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1443223 : Nat.Prime 1443223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (37, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p197 .nil))))) (by decide +kernel)
private theorem p9712890791 : Nat.Prime 9712890791 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (673, 1), (1443223, 1)]) (.cons p2 (.cons p5 (.cons p673 (.cons p1443223 .nil)))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p15466387 : Nat.Prime 15466387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (83, 1), (2389, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 (.cons p2389 .nil))))) (by decide +kernel)
private theorem p9712891037 : Nat.Prime 9712891037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (157, 1), (15466387, 1)]) (.cons p2 (.cons p157 (.cons p15466387 .nil))) (by decide +kernel)
private theorem row24637 : Covered 24637 24638 :=
  one (certified_pair (j:=24637) (d:=123) p9712890791 p9712891037 (by decide +kernel))
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p2357689 : Nat.Prime 2357689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (193, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p509 .nil)))) (by decide +kernel)
private theorem p2428419671 : Nat.Prime 2428419671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (103, 1), (2357689, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p2357689 .nil)))) (by decide +kernel)
private theorem p4856839343 : Nat.Prime 4856839343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2428419671, 1)]) (.cons p2 (.cons p2428419671 .nil)) (by decide +kernel)
private theorem p9713678687 : Nat.Prime 9713678687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4856839343, 1)]) (.cons p2 (.cons p4856839343 .nil)) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p83738621 : Nat.Prime 83738621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (251, 1), (2383, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p251 (.cons p2383 .nil))))) (by decide +kernel)
private theorem p9713680037 : Nat.Prime 9713680037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (83738621, 1)]) (.cons p2 (.cons p29 (.cons p83738621 .nil))) (by decide +kernel)
private theorem row24638 : Covered 24638 24639 :=
  one (certified_pair (j:=24638) (d:=675) p9713678687 p9713680037 (by decide +kernel))
private theorem p147457 : Nat.Prime 147457 :=
  certified_prime (a:=10) (f:=[(2, 14), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p26542261 : Nat.Prime 26542261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (147457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p147457 .nil)))) (by decide +kernel)
private theorem p9714467527 : Nat.Prime 9714467527 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (61, 1), (26542261, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p26542261 .nil)))) (by decide +kernel)
private theorem p91463 : Nat.Prime 91463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (47, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p139 .nil)))) (by decide +kernel)
private theorem p9714468157 : Nat.Prime 9714468157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (167, 1), (91463, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p167 (.cons p91463 .nil))))) (by decide +kernel)
private theorem row24639 : Covered 24639 24640 :=
  one (certified_pair (j:=24639) (d:=315) p9714467527 p9714468157 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p32789 : Nat.Prime 32789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1171, 1)]) (.cons p2 (.cons p7 (.cons p1171 .nil))) (by decide +kernel)
private theorem p1442717 : Nat.Prime 1442717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (32789, 1)]) (.cons p2 (.cons p11 (.cons p32789 .nil))) (by decide +kernel)
private theorem p9715256279 : Nat.Prime 9715256279 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (37, 1), (1442717, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p1442717 .nil))))) (by decide +kernel)
private theorem p56484049 : Nat.Prime 56484049 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (61, 1), (101, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p101 (.cons p191 .nil))))) (by decide +kernel)
private theorem p9715256429 : Nat.Prime 9715256429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 1), (56484049, 1)]) (.cons p2 (.cons p43 (.cons p56484049 .nil))) (by decide +kernel)
private theorem row24640 : Covered 24640 24641 :=
  one (certified_pair (j:=24640) (d:=75) p9715256279 p9715256429 (by decide +kernel))
private theorem p110409601 : Nat.Prime 110409601 :=
  certified_prime (a:=34) (f:=[(2, 7), (3, 1), (5, 2), (7, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p9716044889 : Nat.Prime 9716044889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (110409601, 1)]) (.cons p2 (.cons p11 (.cons p110409601 .nil))) (by decide +kernel)
private theorem p10321 : Nat.Prime 10321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p9716044907 : Nat.Prime 9716044907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (53, 1), (83, 1), (107, 1), (10321, 1)]) (.cons p2 (.cons p53 (.cons p83 (.cons p107 (.cons p10321 .nil))))) (by decide +kernel)
private theorem row24641 : Covered 24641 24642 :=
  one (certified_pair (j:=24641) (d:=9) p9716044889 p9716044907 (by decide +kernel))
private theorem p22717 : Nat.Prime 22717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (631, 1)]) (.cons p2 (.cons p3 (.cons p631 .nil))) (by decide +kernel)
private theorem p9716833279 : Nat.Prime 9716833279 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (89, 2), (22717, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p22717 .nil)))) (by decide +kernel)
private theorem p10223 : Nat.Prime 10223 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (269, 1)]) (.cons p2 (.cons p19 (.cons p269 .nil))) (by decide +kernel)
private theorem p61339 : Nat.Prime 61339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (10223, 1)]) (.cons p2 (.cons p3 (.cons p10223 .nil))) (by decide +kernel)
private theorem p9716833669 : Nat.Prime 9716833669 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (43, 1), (307, 1), (61339, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p307 (.cons p61339 .nil))))) (by decide +kernel)
private theorem row24642 : Covered 24642 24643 :=
  one (certified_pair (j:=24642) (d:=195) p9716833279 p9716833669 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p9717621593 : Nat.Prime 9717621593 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (19, 1), (61, 1), (73, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p61 (.cons p73 (.cons p293 .nil)))))) (by decide +kernel)
private theorem p51577 : Nat.Prime 51577 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 .nil)))) (by decide +kernel)
private theorem p9717622571 : Nat.Prime 9717622571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (83, 1), (227, 1), (51577, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p227 (.cons p51577 .nil))))) (by decide +kernel)
private theorem row24643 : Covered 24643 24644 :=
  one (certified_pair (j:=24643) (d:=489) p9717621593 p9717622571 (by decide +kernel))
private theorem p22087297 : Nat.Prime 22087297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 3), (7, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p83 .nil))))) (by decide +kernel)
private theorem p4859205341 : Nat.Prime 4859205341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (22087297, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p22087297 .nil)))) (by decide +kernel)
private theorem p9718410683 : Nat.Prime 9718410683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4859205341, 1)]) (.cons p2 (.cons p4859205341 .nil)) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p221477 : Nat.Prime 221477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (3257, 1)]) (.cons p2 (.cons p17 (.cons p3257 .nil))) (by decide +kernel)
private theorem p9718410761 : Nat.Prime 9718410761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (1097, 1), (221477, 1)]) (.cons p2 (.cons p5 (.cons p1097 (.cons p221477 .nil)))) (by decide +kernel)
private theorem row24644 : Covered 24644 24645 :=
  one (certified_pair (j:=24644) (d:=39) p9718410683 p9718410761 (by decide +kernel))
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p9719199247 : Nat.Prime 9719199247 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (509, 1), (1613, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p1613 (.cons p1973 .nil))))) (by decide +kernel)
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p52069 : Nat.Prime 52069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4339, 1)]) (.cons p2 (.cons p3 (.cons p4339 .nil))) (by decide +kernel)
private theorem p9719199541 : Nat.Prime 9719199541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (61, 1), (52069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p61 (.cons p52069 .nil)))))) (by decide +kernel)
private theorem row24645 : Covered 24645 24646 :=
  one (certified_pair (j:=24645) (d:=147) p9719199247 p9719199541 (by decide +kernel))
private theorem p7127 : Nat.Prime 7127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p7 (.cons p509 .nil))) (by decide +kernel)
private theorem p681913 : Nat.Prime 681913 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p9719987903 : Nat.Prime 9719987903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7127, 1), (681913, 1)]) (.cons p2 (.cons p7127 (.cons p681913 .nil))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p49741 : Nat.Prime 49741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p829 .nil)))) (by decide +kernel)
private theorem p9719988293 : Nat.Prime 9719988293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (997, 1), (49741, 1)]) (.cons p2 (.cons p7 (.cons p997 (.cons p49741 .nil)))) (by decide +kernel)
private theorem row24646 : Covered 24646 24647 :=
  one (certified_pair (j:=24646) (d:=195) p9719987903 p9719988293 (by decide +kernel))
private theorem p9720776801 : Nat.Prime 9720776801 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 2), (7, 2), (17, 1), (29, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p29 (.cons p503 .nil)))))) (by decide +kernel)
private theorem p25759 : Nat.Prime 25759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p94343 : Nat.Prime 94343 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (1097, 1)]) (.cons p2 (.cons p43 (.cons p1097 .nil))) (by decide +kernel)
private theorem p188687 : Nat.Prime 188687 :=
  certified_prime (a:=5) (f:=[(2, 1), (94343, 1)]) (.cons p2 (.cons p94343 .nil)) (by decide +kernel)
private theorem p9720776867 : Nat.Prime 9720776867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (25759, 1), (188687, 1)]) (.cons p2 (.cons p25759 (.cons p188687 .nil))) (by decide +kernel)
private theorem row24647 : Covered 24647 24648 :=
  one (certified_pair (j:=24647) (d:=33) p9720776801 p9720776867 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p9721565461 : Nat.Prime 9721565461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (19, 1), (173, 1), (5477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p173 (.cons p5477 .nil)))))) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p231465851 : Nat.Prime 231465851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1), (59, 1), (1019, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p59 (.cons p1019 .nil)))))) (by decide +kernel)
private theorem p9721565743 : Nat.Prime 9721565743 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (231465851, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p231465851 .nil)))) (by decide +kernel)
private theorem row24648 : Covered 24648 24649 :=
  one (certified_pair (j:=24648) (d:=141) p9721565461 p9721565743 (by decide +kernel))
private theorem p21135553 : Nat.Prime 21135553 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (31, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 (.cons p67 .nil))))) (by decide +kernel)
private theorem p9722354381 : Nat.Prime 9722354381 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (5, 1), (23, 1), (21135553, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p21135553 .nil)))) (by decide +kernel)
private theorem p441925201 : Nat.Prime 441925201 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 3), (5, 2), (17, 1), (29, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p9722354423 : Nat.Prime 9722354423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (441925201, 1)]) (.cons p2 (.cons p11 (.cons p441925201 .nil))) (by decide +kernel)
private theorem row24649 : Covered 24649 24650 :=
  one (certified_pair (j:=24649) (d:=21) p9722354381 p9722354423 (by decide +kernel))
private theorem p124121 : Nat.Prime 124121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p107 .nil)))) (by decide +kernel)
private theorem p23831233 : Nat.Prime 23831233 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (124121, 1)]) (.cons p2 (.cons p3 (.cons p124121 .nil))) (by decide +kernel)
private theorem p285974797 : Nat.Prime 285974797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23831233, 1)]) (.cons p2 (.cons p3 (.cons p23831233 .nil))) (by decide +kernel)
private theorem p9723143099 : Nat.Prime 9723143099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (285974797, 1)]) (.cons p2 (.cons p17 (.cons p285974797 .nil))) (by decide +kernel)
private theorem p10357 : Nat.Prime 10357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p62143 : Nat.Prime 62143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10357, 1)]) (.cons p2 (.cons p3 (.cons p10357 .nil))) (by decide +kernel)
private theorem p9570023 : Nat.Prime 9570023 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (62143, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p62143 .nil)))) (by decide +kernel)
private theorem p9723143369 : Nat.Prime 9723143369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (127, 1), (9570023, 1)]) (.cons p2 (.cons p127 (.cons p9570023 .nil))) (by decide +kernel)
private theorem row24650 : Covered 24650 24651 :=
  one (certified_pair (j:=24650) (d:=135) p9723143099 p9723143369 (by decide +kernel))
private theorem p9679 : Nat.Prime 9679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p677531 : Nat.Prime 677531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (9679, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9679 .nil)))) (by decide +kernel)
private theorem p1355063 : Nat.Prime 1355063 :=
  certified_prime (a:=5) (f:=[(2, 1), (677531, 1)]) (.cons p2 (.cons p677531 .nil)) (by decide +kernel)
private theorem p9723932089 : Nat.Prime 9723932089 :=
  certified_prime_with_fuel (fuel:=34) (a:=37) (f:=[(2, 3), (3, 1), (13, 1), (23, 1), (1355063, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p1355063 .nil))))) (by decide +kernel)
private theorem p137239 : Nat.Prime 137239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p257 .nil)))) (by decide +kernel)
private theorem p9723932107 : Nat.Prime 9723932107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (241, 1), (137239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 (.cons p137239 .nil))))) (by decide +kernel)
private theorem row24651 : Covered 24651 24652 :=
  one (certified_pair (j:=24651) (d:=9) p9723932089 p9723932107 (by decide +kernel))
private theorem p707767 : Nat.Prime 707767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (179, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p659 .nil)))) (by decide +kernel)
private theorem p4246603 : Nat.Prime 4246603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (707767, 1)]) (.cons p2 (.cons p3 (.cons p707767 .nil))) (by decide +kernel)
private theorem p9724720871 : Nat.Prime 9724720871 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (229, 1), (4246603, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p4246603 .nil)))) (by decide +kernel)
private theorem p3348733 : Nat.Prime 3348733 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (179, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p20092399 : Nat.Prime 20092399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3348733, 1)]) (.cons p2 (.cons p3 (.cons p3348733 .nil))) (by decide +kernel)
private theorem p9724721117 : Nat.Prime 9724721117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (20092399, 1)]) (.cons p2 (.cons p11 (.cons p20092399 .nil))) (by decide +kernel)
private theorem row24652 : Covered 24652 24653 :=
  one (certified_pair (j:=24652) (d:=123) p9724720871 p9724721117 (by decide +kernel))
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p2431377439 : Nat.Prime 2431377439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (163, 1), (6701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p163 (.cons p6701 .nil)))))) (by decide +kernel)
private theorem p9725509757 : Nat.Prime 9725509757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2431377439, 1)]) (.cons p2 (.cons p2431377439 .nil)) (by decide +kernel)
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p21193 : Nat.Prime 21193 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p9725510087 : Nat.Prime 9725510087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (3889, 1), (21193, 1)]) (.cons p2 (.cons p59 (.cons p3889 (.cons p21193 .nil)))) (by decide +kernel)
private theorem row24653 : Covered 24653 24654 :=
  one (certified_pair (j:=24653) (d:=165) p9725509757 p9725510087 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p58073 : Nat.Prime 58073 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p61 .nil)))) (by decide +kernel)
private theorem p9726298333 : Nat.Prime 9726298333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (821, 1), (58073, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p821 (.cons p58073 .nil))))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p22307 : Nat.Prime 22307 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (587, 1)]) (.cons p2 (.cons p19 (.cons p587 .nil))) (by decide +kernel)
private theorem p7539767 : Nat.Prime 7539767 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (22307, 1)]) (.cons p2 (.cons p13 (.cons p22307 .nil))) (by decide +kernel)
private theorem p9726299431 : Nat.Prime 9726299431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (7539767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p7539767 .nil))))) (by decide +kernel)
private theorem row24654 : Covered 24654 24655 :=
  one (certified_pair (j:=24654) (d:=549) p9726298333 p9726299431 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p9727087679 : Nat.Prime 9727087679 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (167, 1), (613, 1), (617, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p167 (.cons p613 (.cons p617 .nil)))))) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p2431772017 : Nat.Prime 2431772017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1), (439, 1), (3119, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p439 (.cons p3119 .nil))))) (by decide +kernel)
private theorem p9727088069 : Nat.Prime 9727088069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2431772017, 1)]) (.cons p2 (.cons p2431772017 .nil)) (by decide +kernel)
private theorem row24655 : Covered 24655 24656 :=
  one (certified_pair (j:=24655) (d:=195) p9727087679 p9727088069 (by decide +kernel))
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5157941 : Nat.Prime 5157941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (8893, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p8893 .nil)))) (by decide +kernel)
private theorem p9727876727 : Nat.Prime 9727876727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (41, 1), (5157941, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p5157941 .nil)))) (by decide +kernel)
private theorem p117731 : Nat.Prime 117731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p193 .nil)))) (by decide +kernel)
private theorem p9727877069 : Nat.Prime 9727877069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (227, 1), (117731, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p227 (.cons p117731 .nil))))) (by decide +kernel)
private theorem row24656 : Covered 24656 24657 :=
  one (certified_pair (j:=24656) (d:=171) p9727876727 p9727877069 (by decide +kernel))
private theorem p9728665651 : Nat.Prime 9728665651 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (11, 1), (17, 1), (89, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p89 (.cons p433 .nil))))))) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p48733 : Nat.Prime 48733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p131 .nil)))) (by decide +kernel)
private theorem p9728666257 : Nat.Prime 9728666257 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (4159, 1), (48733, 1)]) (.cons p2 (.cons p3 (.cons p4159 (.cons p48733 .nil)))) (by decide +kernel)
private theorem row24657 : Covered 24657 24658 :=
  one (certified_pair (j:=24657) (d:=303) p9728665651 p9728666257 (by decide +kernel))
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p9729455033 : Nat.Prime 9729455033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (1789, 1), (2687, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1789 (.cons p2687 .nil))))) (by decide +kernel)
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11549 : Nat.Prime 11549 :=
  certified_prime (a:=2) (f:=[(2, 2), (2887, 1)]) (.cons p2 (.cons p2887 .nil)) (by decide +kernel)
private theorem p9729455051 : Nat.Prime 9729455051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (29, 1), (83, 1), (11549, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p83 (.cons p11549 .nil)))))) (by decide +kernel)
private theorem row24658 : Covered 24658 24659 :=
  one (certified_pair (j:=24658) (d:=9) p9729455033 p9729455051 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p327133 : Nat.Prime 327133 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 3), (13, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p233 .nil)))) (by decide +kernel)
private theorem p93560039 : Nat.Prime 93560039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (13, 1), (327133, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p327133 .nil)))) (by decide +kernel)
private theorem p9730244057 : Nat.Prime 9730244057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (93560039, 1)]) (.cons p2 (.cons p13 (.cons p93560039 .nil))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p9730244267 : Nat.Prime 9730244267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (503, 1), (1777, 1), (5443, 1)]) (.cons p2 (.cons p503 (.cons p1777 (.cons p5443 .nil)))) (by decide +kernel)
private theorem row24659 : Covered 24659 24660 :=
  one (certified_pair (j:=24659) (d:=105) p9730244057 p9730244267 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p116411 : Nat.Prime 116411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p2095399 : Nat.Prime 2095399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (116411, 1)]) (.cons p2 (.cons p3 (.cons p116411 .nil))) (by decide +kernel)
private theorem p9731032957 : Nat.Prime 9731032957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (43, 1), (2095399, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2095399 .nil)))) (by decide +kernel)
private theorem p44501 : Nat.Prime 44501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p9731033671 : Nat.Prime 9731033671 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (197, 1), (44501, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p197 (.cons p44501 .nil)))))) (by decide +kernel)
private theorem row24660 : Covered 24660 24661 :=
  one (certified_pair (j:=24660) (d:=357) p9731032957 p9731033671 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p26735773 : Nat.Prime 26735773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (41, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p9731821373 : Nat.Prime 9731821373 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (26735773, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p26735773 .nil)))) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p847277 : Nat.Prime 847277 :=
  certified_prime (a:=2) (f:=[(2, 2), (191, 1), (1109, 1)]) (.cons p2 (.cons p191 (.cons p1109 .nil))) (by decide +kernel)
private theorem p9731823623 : Nat.Prime 9731823623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5743, 1), (847277, 1)]) (.cons p2 (.cons p5743 (.cons p847277 .nil))) (by decide +kernel)
private theorem row24661 : Covered 24661 24662 :=
  one (certified_pair (j:=24661) (d:=1125) p9731821373 p9731823623 (by decide +kernel))
private theorem p19489 : Nat.Prime 19489 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p49939 : Nat.Prime 49939 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p9732611711 : Nat.Prime 9732611711 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (19489, 1), (49939, 1)]) (.cons p2 (.cons p5 (.cons p19489 (.cons p49939 .nil)))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p9732611717 : Nat.Prime 9732611717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (107, 2), (461, 2)]) (.cons p2 (.cons p107 (.cons p461 .nil))) (by decide +kernel)
private theorem row24662 : Covered 24662 24663 :=
  one (certified_pair (j:=24662) (d:=3) p9732611711 p9732611717 (by decide +kernel))
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p758053 : Nat.Prime 758053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7019, 1)]) (.cons p2 (.cons p3 (.cons p7019 .nil))) (by decide +kernel)
private theorem p162223343 : Nat.Prime 162223343 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (758053, 1)]) (.cons p2 (.cons p107 (.cons p758053 .nil))) (by decide +kernel)
private theorem p9733400581 : Nat.Prime 9733400581 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (162223343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p162223343 .nil)))) (by decide +kernel)
private theorem p25749739 : Nat.Prime 25749739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 7), (7, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9733401343 : Nat.Prime 9733401343 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 3), (7, 1), (25749739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p25749739 .nil)))) (by decide +kernel)
private theorem row24663 : Covered 24663 24664 :=
  one (certified_pair (j:=24663) (d:=381) p9733400581 p9733401343 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p9734190047 : Nat.Prime 9734190047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (2179, 1), (5231, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p2179 (.cons p5231 .nil))))) (by decide +kernel)
private theorem p56167 : Nat.Prime 56167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p37 .nil))))) (by decide +kernel)
private theorem p9734190437 : Nat.Prime 9734190437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (1171, 1), (56167, 1)]) (.cons p2 (.cons p37 (.cons p1171 (.cons p56167 .nil)))) (by decide +kernel)
private theorem row24664 : Covered 24664 24665 :=
  one (certified_pair (j:=24664) (d:=195) p9734190047 p9734190437 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p9734979299 : Nat.Prime 9734979299 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (11, 1), (191, 1), (1123, 1), (2063, 1)]) (.cons p2 (.cons p11 (.cons p191 (.cons p1123 (.cons p2063 .nil))))) (by decide +kernel)
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p26321 : Nat.Prime 26321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p304218119 : Nat.Prime 304218119 :=
  certified_prime (a:=7) (f:=[(2, 1), (5779, 1), (26321, 1)]) (.cons p2 (.cons p5779 (.cons p26321 .nil))) (by decide +kernel)
private theorem p9734979809 : Nat.Prime 9734979809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (304218119, 1)]) (.cons p2 (.cons p304218119 .nil)) (by decide +kernel)
private theorem row24665 : Covered 24665 24666 :=
  one (certified_pair (j:=24665) (d:=255) p9734979299 p9734979809 (by decide +kernel))
private theorem p2731697 : Nat.Prime 2731697 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (17, 1), (83, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p16390183 : Nat.Prime 16390183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2731697, 1)]) (.cons p2 (.cons p3 (.cons p2731697 .nil))) (by decide +kernel)
private theorem p9735768703 : Nat.Prime 9735768703 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (16390183, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p16390183 .nil)))) (by decide +kernel)
private theorem p12583 : Nat.Prime 12583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p9735769093 : Nat.Prime 9735769093 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (61, 1), (151, 1), (12583, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p151 (.cons p12583 .nil)))))) (by decide +kernel)
private theorem row24666 : Covered 24666 24667 :=
  one (certified_pair (j:=24666) (d:=195) p9735768703 p9735769093 (by decide +kernel))
private theorem p6709 : Nat.Prime 6709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p10989343 : Nat.Prime 10989343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (6709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p6709 .nil))))) (by decide +kernel)
private theorem p9736557899 : Nat.Prime 9736557899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (443, 1), (10989343, 1)]) (.cons p2 (.cons p443 (.cons p10989343 .nil))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p71592343 : Nat.Prime 71592343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (379, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p379 (.cons p1657 .nil))))) (by decide +kernel)
private theorem p9736558649 : Nat.Prime 9736558649 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (71592343, 1)]) (.cons p2 (.cons p17 (.cons p71592343 .nil))) (by decide +kernel)
private theorem row24667 : Covered 24667 24668 :=
  one (certified_pair (j:=24667) (d:=375) p9736557899 p9736558649 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p16453 : Nat.Prime 16453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p32675659 : Nat.Prime 32675659 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (331, 1), (16453, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p16453 .nil)))) (by decide +kernel)
private theorem p9737346383 : Nat.Prime 9737346383 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (149, 1), (32675659, 1)]) (.cons p2 (.cons p149 (.cons p32675659 .nil))) (by decide +kernel)
private theorem p3553777 : Nat.Prime 3553777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (23, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p9737348981 : Nat.Prime 9737348981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (137, 1), (3553777, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p3553777 .nil)))) (by decide +kernel)
private theorem row24668 : Covered 24668 24669 :=
  one (certified_pair (j:=24668) (d:=1299) p9737346383 p9737348981 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p9738137053 : Nat.Prime 9738137053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (113, 1), (281, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p281 (.cons p1217 .nil)))))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p15667 : Nat.Prime 15667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p20719 : Nat.Prime 20719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1151, 1)]) (.cons p2 (.cons p3 (.cons p1151 .nil))) (by decide +kernel)
private theorem p9738137191 : Nat.Prime 9738137191 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (15667, 1), (20719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15667 (.cons p20719 .nil))))) (by decide +kernel)
private theorem row24669 : Covered 24669 24670 :=
  one (certified_pair (j:=24669) (d:=69) p9738137053 p9738137191 (by decide +kernel))
private theorem p32901773 : Nat.Prime 32901773 :=
  certified_prime (a:=2) (f:=[(2, 2), (397, 1), (20719, 1)]) (.cons p2 (.cons p397 (.cons p20719 .nil))) (by decide +kernel)
private theorem p9738924809 : Nat.Prime 9738924809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (37, 1), (32901773, 1)]) (.cons p2 (.cons p37 (.cons p32901773 .nil))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p29741 : Nat.Prime 29741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1487, 1)]) (.cons p2 (.cons p5 (.cons p1487 .nil))) (by decide +kernel)
private theorem p163729 : Nat.Prime 163729 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p9738928379 : Nat.Prime 9738928379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29741, 1), (163729, 1)]) (.cons p2 (.cons p29741 (.cons p163729 .nil))) (by decide +kernel)
private theorem row24670 : Covered 24670 24671 :=
  one (certified_pair (j:=24670) (d:=1785) p9738924809 p9738928379 (by decide +kernel))
private theorem p6271 : Nat.Prime 6271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p128154157 : Nat.Prime 128154157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (131, 1), (6271, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p131 (.cons p6271 .nil))))) (by decide +kernel)
private theorem p9739715933 : Nat.Prime 9739715933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (128154157, 1)]) (.cons p2 (.cons p19 (.cons p128154157 .nil))) (by decide +kernel)
private theorem p2953219 : Nat.Prime 2953219 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (509, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p967 .nil)))) (by decide +kernel)
private theorem p9739716263 : Nat.Prime 9739716263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (97, 1), (2953219, 1)]) (.cons p2 (.cons p17 (.cons p97 (.cons p2953219 .nil)))) (by decide +kernel)
private theorem row24671 : Covered 24671 24672 :=
  one (certified_pair (j:=24671) (d:=165) p9739715933 p9739716263 (by decide +kernel))
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p9740505001 : Nat.Prime 9740505001 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 4), (131, 1), (4957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p4957 .nil))))) (by decide +kernel)
private theorem p17749 : Nat.Prime 17749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p70997 : Nat.Prime 70997 :=
  certified_prime (a:=2) (f:=[(2, 2), (17749, 1)]) (.cons p2 (.cons p17749 .nil)) (by decide +kernel)
private theorem p5253779 : Nat.Prime 5253779 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (70997, 1)]) (.cons p2 (.cons p37 (.cons p70997 .nil))) (by decide +kernel)
private theorem p9740506267 : Nat.Prime 9740506267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (103, 1), (5253779, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p5253779 .nil)))) (by decide +kernel)
private theorem row24672 : Covered 24672 24673 :=
  one (certified_pair (j:=24672) (d:=633) p9740505001 p9740506267 (by decide +kernel))
private theorem p443189 : Nat.Prime 443189 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (1097, 1)]) (.cons p2 (.cons p101 (.cons p1097 .nil))) (by decide +kernel)
private theorem p9741294221 : Nat.Prime 9741294221 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (157, 1), (443189, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p157 (.cons p443189 .nil))))) (by decide +kernel)
private theorem p9683197 : Nat.Prime 9683197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (113, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p113 (.cons p193 .nil))))) (by decide +kernel)
private theorem p9741296183 : Nat.Prime 9741296183 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (503, 1), (9683197, 1)]) (.cons p2 (.cons p503 (.cons p9683197 .nil))) (by decide +kernel)
private theorem row24673 : Covered 24673 24674 :=
  one (certified_pair (j:=24673) (d:=981) p9741294221 p9741296183 (by decide +kernel))
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p9742084721 : Nat.Prime 9742084721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (59, 1), (631, 1), (3271, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p631 (.cons p3271 .nil))))) (by decide +kernel)
private theorem p4871042441 : Nat.Prime 4871042441 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (149, 1), (191, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p149 (.cons p191 (.cons p389 .nil)))))) (by decide +kernel)
private theorem p9742084883 : Nat.Prime 9742084883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4871042441, 1)]) (.cons p2 (.cons p4871042441 .nil)) (by decide +kernel)
private theorem row24674 : Covered 24674 24675 :=
  one (certified_pair (j:=24674) (d:=81) p9742084721 p9742084883 (by decide +kernel))
private theorem p6571 : Nat.Prime 6571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9742874269 : Nat.Prime 9742874269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (157, 1), (787, 1), (6571, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p787 (.cons p6571 .nil))))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p157667 : Nat.Prime 157667 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (2543, 1)]) (.cons p2 (.cons p31 (.cons p2543 .nil))) (by decide +kernel)
private theorem p9742874599 : Nat.Prime 9742874599 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (3433, 1), (157667, 1)]) (.cons p2 (.cons p3 (.cons p3433 (.cons p157667 .nil)))) (by decide +kernel)
private theorem row24675 : Covered 24675 24676 :=
  one (certified_pair (j:=24675) (d:=165) p9742874269 p9742874599 (by decide +kernel))
private theorem p109229 : Nat.Prime 109229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (47, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p83 .nil)))) (by decide +kernel)
private theorem p9743663717 : Nat.Prime 9743663717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (769, 1), (109229, 1)]) (.cons p2 (.cons p29 (.cons p769 (.cons p109229 .nil)))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p13829 : Nat.Prime 13829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3457, 1)]) (.cons p2 (.cons p3457 .nil)) (by decide +kernel)
private theorem p9743664479 : Nat.Prime 9743664479 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (17, 2), (23, 1), (53, 1), (13829, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p53 (.cons p13829 .nil))))) (by decide +kernel)
private theorem row24676 : Covered 24676 24677 :=
  one (certified_pair (j:=24676) (d:=381) p9743663717 p9743664479 (by decide +kernel))
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p83417 : Nat.Prime 83417 :=
  certified_prime (a:=3) (f:=[(2, 3), (10427, 1)]) (.cons p2 (.cons p10427 .nil)) (by decide +kernel)
private theorem p1167839 : Nat.Prime 1167839 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (83417, 1)]) (.cons p2 (.cons p7 (.cons p83417 .nil))) (by decide +kernel)
private theorem p2335679 : Nat.Prime 2335679 :=
  certified_prime (a:=11) (f:=[(2, 1), (1167839, 1)]) (.cons p2 (.cons p1167839 .nil)) (by decide +kernel)
private theorem p9744452789 : Nat.Prime 9744452789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (149, 1), (2335679, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p2335679 .nil)))) (by decide +kernel)
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p1232851 : Nat.Prime 1232851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (8219, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8219 .nil)))) (by decide +kernel)
private theorem p19725617 : Nat.Prime 19725617 :=
  certified_prime (a:=3) (f:=[(2, 4), (1232851, 1)]) (.cons p2 (.cons p1232851 .nil)) (by decide +kernel)
private theorem p9744454799 : Nat.Prime 9744454799 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (13, 1), (19, 1), (19725617, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p19725617 .nil)))) (by decide +kernel)
private theorem row24677 : Covered 24677 24678 :=
  one (certified_pair (j:=24677) (d:=1005) p9744452789 p9744454799 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p9745241761 : Nat.Prime 9745241761 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 5), (3, 3), (5, 1), (823, 1), (2741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p823 (.cons p2741 .nil))))) (by decide +kernel)
private theorem p19373 : Nat.Prime 19373 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (167, 1)]) (.cons p2 (.cons p29 (.cons p167 .nil))) (by decide +kernel)
private theorem p116239 : Nat.Prime 116239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19373, 1)]) (.cons p2 (.cons p3 (.cons p19373 .nil))) (by decide +kernel)
private theorem p9745245283 : Nat.Prime 9745245283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (157, 1), (116239, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p157 (.cons p116239 .nil))))) (by decide +kernel)
private theorem row24678 : Covered 24678 24679 :=
  one (certified_pair (j:=24678) (d:=1761) p9745241761 p9745245283 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p14447 : Nat.Prime 14447 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (233, 1)]) (.cons p2 (.cons p31 (.cons p233 .nil))) (by decide +kernel)
private theorem p9746032883 : Nat.Prime 9746032883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (59, 1), (5717, 1), (14447, 1)]) (.cons p2 (.cons p59 (.cons p5717 (.cons p14447 .nil)))) (by decide +kernel)
private theorem p1715851 : Nat.Prime 1715851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p41 .nil))))) (by decide +kernel)
private theorem p9746033681 : Nat.Prime 9746033681 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (5, 1), (71, 1), (1715851, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p1715851 .nil)))) (by decide +kernel)
private theorem row24679 : Covered 24679 24680 :=
  one (certified_pair (j:=24679) (d:=399) p9746032883 p9746033681 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3965347 : Nat.Prime 3965347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p2861 .nil))))) (by decide +kernel)
private theorem p9746822927 : Nat.Prime 9746822927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1229, 1), (3965347, 1)]) (.cons p2 (.cons p1229 (.cons p3965347 .nil))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p2473813 : Nat.Prime 2473813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (6247, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6247 .nil)))) (by decide +kernel)
private theorem p9746823221 : Nat.Prime 9746823221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (197, 1), (2473813, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p2473813 .nil)))) (by decide +kernel)
private theorem row24680 : Covered 24680 24681 :=
  one (certified_pair (j:=24680) (d:=147) p9746822927 p9746823221 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p136751 : Nat.Prime 136751 :=
  certified_prime (a:=31) (f:=[(2, 1), (5, 3), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p12307591 : Nat.Prime 12307591 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (136751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p136751 .nil)))) (by decide +kernel)
private theorem p9747612073 : Nat.Prime 9747612073 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (12307591, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p12307591 .nil)))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p21098731 : Nat.Prime 21098731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (179, 1), (3929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p3929 .nil))))) (by decide +kernel)
private theorem p9747613723 : Nat.Prime 9747613723 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (21098731, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p21098731 .nil))))) (by decide +kernel)
private theorem row24681 : Covered 24681 24682 :=
  one (certified_pair (j:=24681) (d:=825) p9747612073 p9747613723 (by decide +kernel))
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p609275143 : Nat.Prime 609275143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (457, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p457 (.cons p3527 .nil))))) (by decide +kernel)
private theorem p9748402289 : Nat.Prime 9748402289 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (609275143, 1)]) (.cons p2 (.cons p609275143 .nil)) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p17923 : Nat.Prime 17923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p103 .nil)))) (by decide +kernel)
private theorem p824459 : Nat.Prime 824459 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (17923, 1)]) (.cons p2 (.cons p23 (.cons p17923 .nil))) (by decide +kernel)
private theorem p4874201609 : Nat.Prime 4874201609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (739, 1), (824459, 1)]) (.cons p2 (.cons p739 (.cons p824459 .nil))) (by decide +kernel)
private theorem p9748403219 : Nat.Prime 9748403219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4874201609, 1)]) (.cons p2 (.cons p4874201609 .nil)) (by decide +kernel)
private theorem row24682 : Covered 24682 24683 :=
  one (certified_pair (j:=24682) (d:=465) p9748402289 p9748403219 (by decide +kernel))
private theorem p9283 : Nat.Prime 9283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p52511 : Nat.Prime 52511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (59, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p89 .nil)))) (by decide +kernel)
private theorem p9749192261 : Nat.Prime 9749192261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (9283, 1), (52511, 1)]) (.cons p2 (.cons p5 (.cons p9283 (.cons p52511 .nil)))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p30643 : Nat.Prime 30643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p5107 .nil))) (by decide +kernel)
private theorem p9749193023 : Nat.Prime 9749193023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (271, 1), (587, 1), (30643, 1)]) (.cons p2 (.cons p271 (.cons p587 (.cons p30643 .nil)))) (by decide +kernel)
private theorem row24683 : Covered 24683 24684 :=
  one (certified_pair (j:=24683) (d:=381) p9749192261 p9749193023 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p9749982043 : Nat.Prime 9749982043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (167, 1), (677, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p677 (.cons p1597 .nil))))) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1504627 : Nat.Prime 1504627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (4111, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p4111 .nil)))) (by decide +kernel)
private theorem p81249859 : Nat.Prime 81249859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (1504627, 1)]) (.cons p2 (.cons p3 (.cons p1504627 .nil))) (by decide +kernel)
private theorem p9749983081 : Nat.Prime 9749983081 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (81249859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p81249859 .nil)))) (by decide +kernel)
private theorem row24684 : Covered 24684 24685 :=
  one (certified_pair (j:=24684) (d:=519) p9749982043 p9749983081 (by decide +kernel))
private theorem p203141 : Nat.Prime 203141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1451 .nil)))) (by decide +kernel)
private theorem p2437693 : Nat.Prime 2437693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (203141, 1)]) (.cons p2 (.cons p3 (.cons p203141 .nil))) (by decide +kernel)
private theorem p9750772001 : Nat.Prime 9750772001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 3), (2437693, 1)]) (.cons p2 (.cons p5 (.cons p2437693 .nil))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p11981 : Nat.Prime 11981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p599 .nil))) (by decide +kernel)
private theorem p71887 : Nat.Prime 71887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11981, 1)]) (.cons p2 (.cons p3 (.cons p11981 .nil))) (by decide +kernel)
private theorem p718871 : Nat.Prime 718871 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (71887, 1)]) (.cons p2 (.cons p5 (.cons p71887 .nil))) (by decide +kernel)
private theorem p1437743 : Nat.Prime 1437743 :=
  certified_prime (a:=5) (f:=[(2, 1), (718871, 1)]) (.cons p2 (.cons p718871 .nil)) (by decide +kernel)
private theorem p9750773027 : Nat.Prime 9750773027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3391, 1), (1437743, 1)]) (.cons p2 (.cons p3391 (.cons p1437743 .nil))) (by decide +kernel)
private theorem row24685 : Covered 24685 24686 :=
  one (certified_pair (j:=24685) (d:=513) p9750772001 p9750773027 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p9497 : Nat.Prime 9497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p2336263 : Nat.Prime 2336263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (9497, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p9497 .nil)))) (by decide +kernel)
private theorem p9751561763 : Nat.Prime 9751561763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2087, 1), (2336263, 1)]) (.cons p2 (.cons p2087 (.cons p2336263 .nil))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p1084471 : Nat.Prime 1084471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p977 .nil))))) (by decide +kernel)
private theorem p9751563233 : Nat.Prime 9751563233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (281, 1), (1084471, 1)]) (.cons p2 (.cons p281 (.cons p1084471 .nil))) (by decide +kernel)
private theorem row24686 : Covered 24686 24687 :=
  one (certified_pair (j:=24686) (d:=735) p9751561763 p9751563233 (by decide +kernel))
private theorem p445069 : Nat.Prime 445069 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (13, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p317 .nil)))) (by decide +kernel)
private theorem p9752351929 : Nat.Prime 9752351929 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (83, 1), (445069, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p445069 .nil))))) (by decide +kernel)
private theorem p7283 : Nat.Prime 7283 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (331, 1)]) (.cons p2 (.cons p11 (.cons p331 .nil))) (by decide +kernel)
private theorem p101963 : Nat.Prime 101963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (7283, 1)]) (.cons p2 (.cons p7 (.cons p7283 .nil))) (by decide +kernel)
private theorem p9752353099 : Nat.Prime 9752353099 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (839, 1), (101963, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p839 (.cons p101963 .nil))))) (by decide +kernel)
private theorem row24687 : Covered 24687 24688 :=
  one (certified_pair (j:=24687) (d:=585) p9752351929 p9752353099 (by decide +kernel))
private theorem p16873949 : Nat.Prime 16873949 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (151, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p151 (.cons p307 .nil))))) (by decide +kernel)
private theorem p9753142523 : Nat.Prime 9753142523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 2), (16873949, 1)]) (.cons p2 (.cons p17 (.cons p16873949 .nil))) (by decide +kernel)
private theorem p155801 : Nat.Prime 155801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p9753142601 : Nat.Prime 9753142601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (313, 1), (155801, 1)]) (.cons p2 (.cons p5 (.cons p313 (.cons p155801 .nil)))) (by decide +kernel)
private theorem row24688 : Covered 24688 24689 :=
  one (certified_pair (j:=24688) (d:=39) p9753142523 p9753142601 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p25117 : Nat.Prime 25117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p100469 : Nat.Prime 100469 :=
  certified_prime (a:=2) (f:=[(2, 2), (25117, 1)]) (.cons p2 (.cons p25117 .nil)) (by decide +kernel)
private theorem p375151247 : Nat.Prime 375151247 :=
  certified_prime (a:=5) (f:=[(2, 1), (1867, 1), (100469, 1)]) (.cons p2 (.cons p1867 (.cons p100469 .nil))) (by decide +kernel)
private theorem p9753932423 : Nat.Prime 9753932423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (375151247, 1)]) (.cons p2 (.cons p13 (.cons p375151247 .nil))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p53717 : Nat.Prime 53717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1033, 1)]) (.cons p2 (.cons p13 (.cons p1033 .nil))) (by decide +kernel)
private theorem p9753932861 : Nat.Prime 9753932861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1297, 1), (53717, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1297 (.cons p53717 .nil))))) (by decide +kernel)
private theorem row24689 : Covered 24689 24690 :=
  one (certified_pair (j:=24689) (d:=219) p9753932423 p9753932861 (by decide +kernel))
private theorem p33179329 : Nat.Prime 33179329 :=
  certified_prime (a:=44) (f:=[(2, 6), (3, 3), (7, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p211 .nil))))) (by decide +kernel)
private theorem p9754722727 : Nat.Prime 9754722727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (33179329, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p33179329 .nil)))) (by decide +kernel)
private theorem p14779883 : Nat.Prime 14779883 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (103, 1), (5519, 1)]) (.cons p2 (.cons p13 (.cons p103 (.cons p5519 .nil)))) (by decide +kernel)
private theorem p9754722781 : Nat.Prime 9754722781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (14779883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p14779883 .nil))))) (by decide +kernel)
private theorem row24690 : Covered 24690 24691 :=
  one (certified_pair (j:=24690) (d:=27) p9754722727 p9754722781 (by decide +kernel))
private theorem p936769 : Nat.Prime 936769 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (7, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem p9755512367 : Nat.Prime 9755512367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (127, 1), (936769, 1)]) (.cons p2 (.cons p41 (.cons p127 (.cons p936769 .nil)))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10597 : Nat.Prime 10597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p2438878357 : Nat.Prime 2438878357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (2131, 1), (10597, 1)]) (.cons p2 (.cons p3 (.cons p2131 (.cons p10597 .nil)))) (by decide +kernel)
private theorem p9755513429 : Nat.Prime 9755513429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2438878357, 1)]) (.cons p2 (.cons p2438878357 .nil)) (by decide +kernel)
private theorem row24691 : Covered 24691 24692 :=
  one (certified_pair (j:=24691) (d:=531) p9755512367 p9755513429 (by decide +kernel))
private theorem p12511 : Nat.Prime 12511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 .nil)))) (by decide +kernel)
private theorem p9756302999 : Nat.Prime 9756302999 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (13, 1), (89, 1), (337, 1), (12511, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p337 (.cons p12511 .nil))))) (by decide +kernel)
private theorem p24691 : Nat.Prime 24691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p823 .nil)))) (by decide +kernel)
private theorem p58073233 : Nat.Prime 58073233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (24691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p24691 .nil)))) (by decide +kernel)
private theorem p2439075787 : Nat.Prime 2439075787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (58073233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p58073233 .nil)))) (by decide +kernel)
private theorem p9756303149 : Nat.Prime 9756303149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2439075787, 1)]) (.cons p2 (.cons p2439075787 .nil)) (by decide +kernel)
private theorem row24692 : Covered 24692 24693 :=
  one (certified_pair (j:=24692) (d:=75) p9756302999 p9756303149 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p22783 : Nat.Prime 22783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p3797 .nil))) (by decide +kernel)
private theorem p9757093147 : Nat.Prime 9757093147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (521, 1), (22783, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p521 (.cons p22783 .nil))))) (by decide +kernel)
private theorem p8231 : Nat.Prime 8231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p823 .nil))) (by decide +kernel)
private theorem p58077937 : Nat.Prime 58077937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2), (8231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8231 .nil)))) (by decide +kernel)
private theorem p9757093417 : Nat.Prime 9757093417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (58077937, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p58077937 .nil)))) (by decide +kernel)
private theorem row24693 : Covered 24693 24694 :=
  one (certified_pair (j:=24693) (d:=135) p9757093147 p9757093417 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p391757 : Nat.Prime 391757 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (2647, 1)]) (.cons p2 (.cons p37 (.cons p2647 .nil))) (by decide +kernel)
private theorem p9757883357 : Nat.Prime 9757883357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (479, 1), (391757, 1)]) (.cons p2 (.cons p13 (.cons p479 (.cons p391757 .nil)))) (by decide +kernel)
private theorem p4348433 : Nat.Prime 4348433 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (31, 1), (797, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p797 .nil)))) (by decide +kernel)
private theorem p286996579 : Nat.Prime 286996579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (4348433, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4348433 .nil)))) (by decide +kernel)
private theorem p9757883687 : Nat.Prime 9757883687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (286996579, 1)]) (.cons p2 (.cons p17 (.cons p286996579 .nil))) (by decide +kernel)
private theorem row24694 : Covered 24694 24695 :=
  one (certified_pair (j:=24694) (d:=165) p9757883357 p9757883687 (by decide +kernel))
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p48131 : Nat.Prime 48131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (4813, 1)]) (.cons p2 (.cons p5 (.cons p4813 .nil))) (by decide +kernel)
private theorem p577573 : Nat.Prime 577573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (48131, 1)]) (.cons p2 (.cons p3 (.cons p48131 .nil))) (by decide +kernel)
private theorem p55447009 : Nat.Prime 55447009 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (577573, 1)]) (.cons p2 (.cons p3 (.cons p577573 .nil))) (by decide +kernel)
private theorem p221788037 : Nat.Prime 221788037 :=
  certified_prime (a:=2) (f:=[(2, 2), (55447009, 1)]) (.cons p2 (.cons p55447009 .nil)) (by decide +kernel)
private theorem p9758673629 : Nat.Prime 9758673629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (221788037, 1)]) (.cons p2 (.cons p11 (.cons p221788037 .nil))) (by decide +kernel)
private theorem p9758673959 : Nat.Prime 9758673959 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 2), (41, 1), (43, 1), (89, 1), (257, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p43 (.cons p89 (.cons p257 .nil)))))) (by decide +kernel)
private theorem row24695 : Covered 24695 24696 :=
  one (certified_pair (j:=24695) (d:=165) p9758673629 p9758673959 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p130147 : Nat.Prime 130147 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (109, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p199 .nil)))) (by decide +kernel)
private theorem p9759463237 : Nat.Prime 9759463237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (2083, 1), (130147, 1)]) (.cons p2 (.cons p3 (.cons p2083 (.cons p130147 .nil)))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p7973419 : Nat.Prime 7973419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1), (4273, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p4273 .nil)))) (by decide +kernel)
private theorem p95681029 : Nat.Prime 95681029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7973419, 1)]) (.cons p2 (.cons p3 (.cons p7973419 .nil))) (by decide +kernel)
private theorem p9759464959 : Nat.Prime 9759464959 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (95681029, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p95681029 .nil)))) (by decide +kernel)
private theorem row24696 : Covered 24696 24697 :=
  one (certified_pair (j:=24696) (d:=861) p9759463237 p9759464959 (by decide +kernel))
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p13523 : Nat.Prime 13523 :=
  certified_prime (a:=2) (f:=[(2, 1), (6761, 1)]) (.cons p2 (.cons p6761 .nil)) (by decide +kernel)
private theorem p4949419 : Nat.Prime 4949419 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (61, 1), (13523, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p13523 .nil)))) (by decide +kernel)
private theorem p9760254269 : Nat.Prime 9760254269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (4949419, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p4949419 .nil)))) (by decide +kernel)
private theorem p306329 : Nat.Prime 306329 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (59, 2)]) (.cons p2 (.cons p11 (.cons p59 .nil))) (by decide +kernel)
private theorem p9760254599 : Nat.Prime 9760254599 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (89, 1), (179, 1), (306329, 1)]) (.cons p2 (.cons p89 (.cons p179 (.cons p306329 .nil)))) (by decide +kernel)
private theorem row24697 : Covered 24697 24698 :=
  one (certified_pair (j:=24697) (d:=165) p9760254269 p9760254599 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p9761044061 : Nat.Prime 9761044061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (173, 2), (709, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p173 (.cons p709 .nil))))) (by decide +kernel)
private theorem p43190467 : Nat.Prime 43190467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (41, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p1451 .nil))))) (by decide +kernel)
private theorem p9761045543 : Nat.Prime 9761045543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (113, 1), (43190467, 1)]) (.cons p2 (.cons p113 (.cons p43190467 .nil))) (by decide +kernel)
private theorem row24698 : Covered 24698 24699 :=
  one (certified_pair (j:=24698) (d:=741) p9761044061 p9761045543 (by decide +kernel))
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p16657 : Nat.Prime 16657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p9761834851 : Nat.Prime 9761834851 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (3907, 1), (16657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3907 (.cons p16657 .nil))))) (by decide +kernel)
private theorem p14526541 : Nat.Prime 14526541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (5, 1), (7, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 .nil))))) (by decide +kernel)
private theorem p9761835553 : Nat.Prime 9761835553 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (14526541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p14526541 .nil)))) (by decide +kernel)
private theorem row24699 : Covered 24699 24700 :=
  one (certified_pair (j:=24699) (d:=351) p9761834851 p9761835553 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8956537 : Nat.Prime 8956537 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (157, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p9762625331 : Nat.Prime 9762625331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (109, 1), (8956537, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p8956537 .nil)))) (by decide +kernel)
private theorem p12452329 : Nat.Prime 12452329 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (31, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p797 .nil))))) (by decide +kernel)
private theorem p9762625937 : Nat.Prime 9762625937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (7, 2), (12452329, 1)]) (.cons p2 (.cons p7 (.cons p12452329 .nil))) (by decide +kernel)
private theorem row24700 : Covered 24700 24701 :=
  one (certified_pair (j:=24700) (d:=303) p9762625331 p9762625937 (by decide +kernel))
private theorem p6991 : Nat.Prime 6991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p41947 : Nat.Prime 41947 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (6991, 1)]) (.cons p2 (.cons p3 (.cons p6991 .nil))) (by decide +kernel)
private theorem p58189 : Nat.Prime 58189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p373 .nil)))) (by decide +kernel)
private theorem p9763415933 : Nat.Prime 9763415933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41947, 1), (58189, 1)]) (.cons p2 (.cons p41947 (.cons p58189 .nil))) (by decide +kernel)
private theorem p31033 : Nat.Prime 31033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p78653 : Nat.Prime 78653 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (53, 2)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p157307 : Nat.Prime 157307 :=
  certified_prime (a:=2) (f:=[(2, 1), (78653, 1)]) (.cons p2 (.cons p78653 .nil)) (by decide +kernel)
private theorem p9763416263 : Nat.Prime 9763416263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31033, 1), (157307, 1)]) (.cons p2 (.cons p31033 (.cons p157307 .nil))) (by decide +kernel)
private theorem row24701 : Covered 24701 24702 :=
  one (certified_pair (j:=24701) (d:=165) p9763415933 p9763416263 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p9319 : Nat.Prime 9319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p9764205907 : Nat.Prime 9764205907 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (19, 1), (101, 1), (9319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p101 (.cons p9319 .nil))))))) (by decide +kernel)
private theorem p22123 : Nat.Prime 22123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1229, 1)]) (.cons p2 (.cons p3 (.cons p1229 .nil))) (by decide +kernel)
private theorem p9764207281 : Nat.Prime 9764207281 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (613, 1), (22123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p613 (.cons p22123 .nil))))) (by decide +kernel)
private theorem row24702 : Covered 24702 24703 :=
  one (certified_pair (j:=24702) (d:=687) p9764205907 p9764207281 (by decide +kernel))
private theorem p96097 : Nat.Prime 96097 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p2306329 : Nat.Prime 2306329 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (96097, 1)]) (.cons p2 (.cons p3 (.cons p96097 .nil))) (by decide +kernel)
private theorem p9764996987 : Nat.Prime 9764996987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (73, 1), (2306329, 1)]) (.cons p2 (.cons p29 (.cons p73 (.cons p2306329 .nil)))) (by decide +kernel)
private theorem p30389 : Nat.Prime 30389 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (107, 1)]) (.cons p2 (.cons p71 (.cons p107 .nil))) (by decide +kernel)
private theorem p60779 : Nat.Prime 60779 :=
  certified_prime (a:=2) (f:=[(2, 1), (30389, 1)]) (.cons p2 (.cons p30389 .nil)) (by decide +kernel)
private theorem p9764997257 : Nat.Prime 9764997257 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 1), (19, 1), (151, 1), (60779, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p151 (.cons p60779 .nil))))) (by decide +kernel)
private theorem row24703 : Covered 24703 24704 :=
  one (certified_pair (j:=24703) (d:=135) p9764996987 p9764997257 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p33827 : Nat.Prime 33827 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1301, 1)]) (.cons p2 (.cons p13 (.cons p1301 .nil))) (by decide +kernel)
private theorem p144349 : Nat.Prime 144349 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (23, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p523 .nil)))) (by decide +kernel)
private theorem p9765787247 : Nat.Prime 9765787247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (33827, 1), (144349, 1)]) (.cons p2 (.cons p33827 (.cons p144349 .nil))) (by decide +kernel)
private theorem p17041 : Nat.Prime 17041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p9765788117 : Nat.Prime 9765788117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (97, 1), (211, 1), (17041, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p211 (.cons p17041 .nil))))) (by decide +kernel)
private theorem row24704 : Covered 24704 24705 :=
  one (certified_pair (j:=24704) (d:=435) p9765787247 p9765788117 (by decide +kernel))
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p14249 : Nat.Prime 14249 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (137, 1)]) (.cons p2 (.cons p13 (.cons p137 .nil))) (by decide +kernel)
private theorem p9766578079 : Nat.Prime 9766578079 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (4231, 1), (14249, 1)]) (.cons p2 (.cons p3 (.cons p4231 (.cons p14249 .nil)))) (by decide +kernel)
private theorem p9811 : Nat.Prime 9811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p3649693 : Nat.Prime 3649693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (9811, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p9811 .nil)))) (by decide +kernel)
private theorem p9766578469 : Nat.Prime 9766578469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (223, 1), (3649693, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p3649693 .nil)))) (by decide +kernel)
private theorem row24705 : Covered 24705 24706 :=
  one (certified_pair (j:=24705) (d:=195) p9766578079 p9766578469 (by decide +kernel))
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p9767368733 : Nat.Prime 9767368733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (47, 1), (1987, 1), (2377, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p1987 (.cons p2377 .nil))))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p738721 : Nat.Prime 738721 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9767369063 : Nat.Prime 9767369063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (601, 1), (738721, 1)]) (.cons p2 (.cons p11 (.cons p601 (.cons p738721 .nil)))) (by decide +kernel)
private theorem row24706 : Covered 24706 24707 :=
  one (certified_pair (j:=24706) (d:=165) p9767368733 p9767369063 (by decide +kernel))
private theorem p9886801 : Nat.Prime 9886801 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 2), (7, 1), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p9768159389 : Nat.Prime 9768159389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (9886801, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p9886801 .nil)))) (by decide +kernel)
private theorem p1102999 : Nat.Prime 1102999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (79, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 (.cons p179 .nil))))) (by decide +kernel)
private theorem p19853983 : Nat.Prime 19853983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1102999, 1)]) (.cons p2 (.cons p3 (.cons p1102999 .nil))) (by decide +kernel)
private theorem p119123899 : Nat.Prime 119123899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19853983, 1)]) (.cons p2 (.cons p3 (.cons p19853983 .nil))) (by decide +kernel)
private theorem p9768159719 : Nat.Prime 9768159719 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (41, 1), (119123899, 1)]) (.cons p2 (.cons p41 (.cons p119123899 .nil))) (by decide +kernel)
private theorem row24707 : Covered 24707 24708 :=
  one (certified_pair (j:=24707) (d:=165) p9768159389 p9768159719 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p38371 : Nat.Prime 38371 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1279 .nil)))) (by decide +kernel)
private theorem p67839929 : Nat.Prime 67839929 :=
  certified_prime (a:=6) (f:=[(2, 3), (13, 1), (17, 1), (38371, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p38371 .nil)))) (by decide +kernel)
private theorem p9768949777 : Nat.Prime 9768949777 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 4), (3, 2), (67839929, 1)]) (.cons p2 (.cons p3 (.cons p67839929 .nil))) (by decide +kernel)
private theorem p39857 : Nat.Prime 39857 :=
  certified_prime (a:=3) (f:=[(2, 4), (47, 1), (53, 1)]) (.cons p2 (.cons p47 (.cons p53 .nil))) (by decide +kernel)
private theorem p1628158451 : Nat.Prime 1628158451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (19, 1), (43, 1), (39857, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p39857 .nil))))) (by decide +kernel)
private theorem p9768950707 : Nat.Prime 9768950707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1628158451, 1)]) (.cons p2 (.cons p3 (.cons p1628158451 .nil))) (by decide +kernel)
private theorem row24708 : Covered 24708 24709 :=
  one (certified_pair (j:=24708) (d:=465) p9768949777 p9768950707 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p423299 : Nat.Prime 423299 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (1873, 1)]) (.cons p2 (.cons p113 (.cons p1873 .nil))) (by decide +kernel)
private theorem p488487047 : Nat.Prime 488487047 :=
  certified_prime (a:=5) (f:=[(2, 1), (577, 1), (423299, 1)]) (.cons p2 (.cons p577 (.cons p423299 .nil))) (by decide +kernel)
private theorem p9769740941 : Nat.Prime 9769740941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (488487047, 1)]) (.cons p2 (.cons p5 (.cons p488487047 .nil))) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p287345323 : Nat.Prime 287345323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (19, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p4493 .nil)))))) (by decide +kernel)
private theorem p9769740983 : Nat.Prime 9769740983 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (287345323, 1)]) (.cons p2 (.cons p17 (.cons p287345323 .nil))) (by decide +kernel)
private theorem row24709 : Covered 24709 24710 :=
  one (certified_pair (j:=24709) (d:=21) p9769740941 p9769740983 (by decide +kernel))
private theorem p135461 : Nat.Prime 135461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (521, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p521 .nil)))) (by decide +kernel)
private theorem p49849649 : Nat.Prime 49849649 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (135461, 1)]) (.cons p2 (.cons p23 (.cons p135461 .nil))) (by decide +kernel)
private theorem p697895087 : Nat.Prime 697895087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (49849649, 1)]) (.cons p2 (.cons p7 (.cons p49849649 .nil))) (by decide +kernel)
private theorem p9770531219 : Nat.Prime 9770531219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (697895087, 1)]) (.cons p2 (.cons p7 (.cons p697895087 .nil))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p126143 : Nat.Prime 126143 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (1069, 1)]) (.cons p2 (.cons p59 (.cons p1069 .nil))) (by decide +kernel)
private theorem p9770532209 : Nat.Prime 9770532209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (47, 1), (103, 1), (126143, 1)]) (.cons p2 (.cons p47 (.cons p103 (.cons p126143 .nil)))) (by decide +kernel)
private theorem row24710 : Covered 24710 24711 :=
  one (certified_pair (j:=24710) (d:=495) p9770531219 p9770532209 (by decide +kernel))
private theorem p28771 : Nat.Prime 28771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p137 .nil))))) (by decide +kernel)
private theorem p30727429 : Nat.Prime 30727429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (28771, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p28771 .nil)))) (by decide +kernel)
private theorem p9771322423 : Nat.Prime 9771322423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (53, 1), (30727429, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p30727429 .nil)))) (by decide +kernel)
private theorem p9771322573 : Nat.Prime 9771322573 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 5), (11, 2), (251, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p251 (.cons p331 .nil))))) (by decide +kernel)
private theorem row24711 : Covered 24711 24712 :=
  one (certified_pair (j:=24711) (d:=75) p9771322423 p9771322573 (by decide +kernel))
private theorem p11104673 : Nat.Prime 11104673 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (137, 1), (149, 1)]) (.cons p2 (.cons p17 (.cons p137 (.cons p149 .nil)))) (by decide +kernel)
private theorem p1221514031 : Nat.Prime 1221514031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (11104673, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p11104673 .nil)))) (by decide +kernel)
private theorem p9772112249 : Nat.Prime 9772112249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1221514031, 1)]) (.cons p2 (.cons p1221514031 .nil)) (by decide +kernel)
private theorem p53441 : Nat.Prime 53441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p167 .nil))) (by decide +kernel)
private theorem p9772114379 : Nat.Prime 9772114379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 2), (541, 1), (53441, 1)]) (.cons p2 (.cons p13 (.cons p541 (.cons p53441 .nil)))) (by decide +kernel)
private theorem row24712 : Covered 24712 24713 :=
  one (certified_pair (j:=24712) (d:=1065) p9772112249 p9772114379 (by decide +kernel))
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p9887 : Nat.Prime 9887 :=
  certified_prime (a:=5) (f:=[(2, 1), (4943, 1)]) (.cons p2 (.cons p4943 .nil)) (by decide +kernel)
private theorem p9772904021 : Nat.Prime 9772904021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (4493, 1), (9887, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4493 (.cons p9887 .nil))))) (by decide +kernel)
private theorem p9772904303 : Nat.Prime 9772904303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (211, 1), (229, 1), (14447, 1)]) (.cons p2 (.cons p7 (.cons p211 (.cons p229 (.cons p14447 .nil))))) (by decide +kernel)
private theorem row24713 : Covered 24713 24714 :=
  one (certified_pair (j:=24713) (d:=141) p9772904021 p9772904303 (by decide +kernel))
private theorem p33936439 : Nat.Prime 33936439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (41, 1), (67, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p67 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p9773694433 : Nat.Prime 9773694433 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 2), (33936439, 1)]) (.cons p2 (.cons p3 (.cons p33936439 .nil))) (by decide +kernel)
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p25373 : Nat.Prime 25373 :=
  certified_prime (a:=2) (f:=[(2, 2), (6343, 1)]) (.cons p2 (.cons p6343 .nil)) (by decide +kernel)
private theorem p608953 : Nat.Prime 608953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (25373, 1)]) (.cons p2 (.cons p3 (.cons p25373 .nil))) (by decide +kernel)
private theorem p9773695651 : Nat.Prime 9773695651 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 2), (107, 1), (608953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p608953 .nil))))) (by decide +kernel)
private theorem row24714 : Covered 24714 24715 :=
  one (certified_pair (j:=24714) (d:=609) p9773694433 p9773695651 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p50159 : Nat.Prime 50159 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (809, 1)]) (.cons p2 (.cons p31 (.cons p809 .nil))) (by decide +kernel)
private theorem p9774484331 : Nat.Prime 9774484331 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (1499, 1), (50159, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1499 (.cons p50159 .nil))))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p16187 : Nat.Prime 16187 :=
  certified_prime (a:=2) (f:=[(2, 1), (8093, 1)]) (.cons p2 (.cons p8093 .nil)) (by decide +kernel)
private theorem p9774487577 : Nat.Prime 9774487577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (41, 1), (263, 1), (16187, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p263 (.cons p16187 .nil))))) (by decide +kernel)
private theorem row24715 : Covered 24715 24716 :=
  one (certified_pair (j:=24715) (d:=1623) p9774484331 p9774487577 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p13873 : Nat.Prime 13873 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p9775276499 : Nat.Prime 9775276499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (41, 1), (661, 1), (13873, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p661 (.cons p13873 .nil))))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p6788387 : Nat.Prime 6788387 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (89, 1), (3467, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p3467 .nil)))) (by decide +kernel)
private theorem p610954831 : Nat.Prime 610954831 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (6788387, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6788387 .nil)))) (by decide +kernel)
private theorem p9775277297 : Nat.Prime 9775277297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (610954831, 1)]) (.cons p2 (.cons p610954831 .nil)) (by decide +kernel)
private theorem row24716 : Covered 24716 24717 :=
  one (certified_pair (j:=24716) (d:=399) p9775276499 p9775277297 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p875521 : Nat.Prime 875521 :=
  certified_prime (a:=14) (f:=[(2, 10), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9776067487 : Nat.Prime 9776067487 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1861, 1), (875521, 1)]) (.cons p2 (.cons p3 (.cons p1861 (.cons p875521 .nil)))) (by decide +kernel)
private theorem p102539 : Nat.Prime 102539 :=
  certified_prime (a:=2) (f:=[(2, 1), (167, 1), (307, 1)]) (.cons p2 (.cons p167 (.cons p307 .nil))) (by decide +kernel)
private theorem p9776068261 : Nat.Prime 9776068261 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (227, 1), (102539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p227 (.cons p102539 .nil)))))) (by decide +kernel)
private theorem row24717 : Covered 24717 24718 :=
  one (certified_pair (j:=24717) (d:=387) p9776067487 p9776068261 (by decide +kernel))
private theorem p1112777 : Nat.Prime 1112777 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (31, 1), (641, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p641 .nil)))) (by decide +kernel)
private theorem p9776858723 : Nat.Prime 9776858723 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (191, 1), (1112777, 1)]) (.cons p2 (.cons p23 (.cons p191 (.cons p1112777 .nil)))) (by decide +kernel)
private theorem p9776859041 : Nat.Prime 9776859041 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 5), (5, 1), (13, 1), (71, 1), (239, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 (.cons p239 (.cons p277 .nil)))))) (by decide +kernel)
private theorem row24718 : Covered 24718 24719 :=
  one (certified_pair (j:=24718) (d:=159) p9776858723 p9776859041 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p10631 : Nat.Prime 10631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p1063 .nil))) (by decide +kernel)
private theorem p9777649631 : Nat.Prime 9777649631 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (1877, 1), (10631, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1877 (.cons p10631 .nil))))) (by decide +kernel)
private theorem p953731 : Nat.Prime 953731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (10597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10597 .nil)))) (by decide +kernel)
private theorem p9777650213 : Nat.Prime 9777650213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (233, 1), (953731, 1)]) (.cons p2 (.cons p11 (.cons p233 (.cons p953731 .nil)))) (by decide +kernel)
private theorem row24719 : Covered 24719 24720 :=
  one (certified_pair (j:=24719) (d:=291) p9777649631 p9777650213 (by decide +kernel))
private theorem p112241 : Nat.Prime 112241 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2244821 : Nat.Prime 2244821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (112241, 1)]) (.cons p2 (.cons p5 (.cons p112241 .nil))) (by decide +kernel)
private theorem p9778440277 : Nat.Prime 9778440277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (11, 2), (2244821, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2244821 .nil)))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p142897 : Nat.Prime 142897 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p229 .nil)))) (by decide +kernel)
private theorem p9778441711 : Nat.Prime 9778441711 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (2281, 1), (142897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2281 (.cons p142897 .nil))))) (by decide +kernel)
private theorem row24720 : Covered 24720 24721 :=
  one (certified_pair (j:=24720) (d:=717) p9778440277 p9778441711 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p2974219 : Nat.Prime 2974219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (2243, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p2243 .nil))))) (by decide +kernel)
private theorem p2444808019 : Nat.Prime 2444808019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (2974219, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p2974219 .nil)))) (by decide +kernel)
private theorem p9779232077 : Nat.Prime 9779232077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2444808019, 1)]) (.cons p2 (.cons p2444808019 .nil)) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p143812237 : Nat.Prime 143812237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1291, 1), (9283, 1)]) (.cons p2 (.cons p3 (.cons p1291 (.cons p9283 .nil)))) (by decide +kernel)
private theorem p4889616059 : Nat.Prime 4889616059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (143812237, 1)]) (.cons p2 (.cons p17 (.cons p143812237 .nil))) (by decide +kernel)
private theorem p9779232119 : Nat.Prime 9779232119 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (4889616059, 1)]) (.cons p2 (.cons p4889616059 .nil)) (by decide +kernel)
private theorem row24721 : Covered 24721 24722 :=
  one (certified_pair (j:=24721) (d:=21) p9779232077 p9779232119 (by decide +kernel))
private theorem p10676881 : Nat.Prime 10676881 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (4943, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4943 .nil)))) (by decide +kernel)
private theorem p9780022997 : Nat.Prime 9780022997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (229, 1), (10676881, 1)]) (.cons p2 (.cons p229 (.cons p10676881 .nil))) (by decide +kernel)
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p9743 : Nat.Prime 9743 :=
  certified_prime (a:=5) (f:=[(2, 1), (4871, 1)]) (.cons p2 (.cons p4871 .nil)) (by decide +kernel)
private theorem p139714621 : Nat.Prime 139714621 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (239, 1), (9743, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 (.cons p9743 .nil))))) (by decide +kernel)
private theorem p9780023471 : Nat.Prime 9780023471 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (139714621, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p139714621 .nil)))) (by decide +kernel)
private theorem row24722 : Covered 24722 24723 :=
  one (certified_pair (j:=24722) (d:=237) p9780022997 p9780023471 (by decide +kernel))
private theorem p19181 : Nat.Prime 19181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p9780813883 : Nat.Prime 9780813883 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (19, 1), (71, 1), (19181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p71 (.cons p19181 .nil)))))) (by decide +kernel)
private theorem p10333 : Nat.Prime 10333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1405289 : Nat.Prime 1405289 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (10333, 1)]) (.cons p2 (.cons p17 (.cons p10333 .nil))) (by decide +kernel)
private theorem p2810579 : Nat.Prime 2810579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1405289, 1)]) (.cons p2 (.cons p1405289 .nil)) (by decide +kernel)
private theorem p9780814921 : Nat.Prime 9780814921 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (2810579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2810579 .nil))))) (by decide +kernel)
private theorem row24723 : Covered 24723 24724 :=
  one (certified_pair (j:=24723) (d:=519) p9780813883 p9780814921 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p116731 : Nat.Prime 116731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (1297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1297 .nil)))) (by decide +kernel)
private theorem p700387 : Nat.Prime 700387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (116731, 1)]) (.cons p2 (.cons p3 (.cons p116731 .nil))) (by decide +kernel)
private theorem p9781604843 : Nat.Prime 9781604843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6983, 1), (700387, 1)]) (.cons p2 (.cons p6983 (.cons p700387 .nil))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p16103 : Nat.Prime 16103 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1), (97, 1)]) (.cons p2 (.cons p83 (.cons p97 .nil))) (by decide +kernel)
private theorem p244540159 : Nat.Prime 244540159 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (2531, 1), (16103, 1)]) (.cons p2 (.cons p3 (.cons p2531 (.cons p16103 .nil)))) (by decide +kernel)
private theorem p9781606361 : Nat.Prime 9781606361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (244540159, 1)]) (.cons p2 (.cons p5 (.cons p244540159 .nil))) (by decide +kernel)
private theorem row24724 : Covered 24724 24725 :=
  one (certified_pair (j:=24724) (d:=759) p9781604843 p9781606361 (by decide +kernel))
private theorem p349371307 : Nat.Prime 349371307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (718871, 1)]) (.cons p2 (.cons p3 (.cons p718871 .nil))) (by decide +kernel)
private theorem p9782396597 : Nat.Prime 9782396597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (349371307, 1)]) (.cons p2 (.cons p7 (.cons p349371307 .nil))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p26438911 : Nat.Prime 26438911 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (47, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 (.cons p1103 .nil)))))) (by decide +kernel)
private theorem p9782397071 : Nat.Prime 9782397071 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (26438911, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p26438911 .nil)))) (by decide +kernel)
private theorem row24725 : Covered 24725 24726 :=
  one (certified_pair (j:=24725) (d:=237) p9782396597 p9782397071 (by decide +kernel))
private theorem p101908207 : Nat.Prime 101908207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (41, 1), (67, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p67 (.cons p229 .nil))))) (by decide +kernel)
private theorem p9783187873 : Nat.Prime 9783187873 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (101908207, 1)]) (.cons p2 (.cons p3 (.cons p101908207 .nil))) (by decide +kernel)
private theorem p24971 : Nat.Prime 24971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p9783188323 : Nat.Prime 9783188323 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (167, 1), (24971, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p167 (.cons p24971 .nil)))))) (by decide +kernel)
private theorem row24726 : Covered 24726 24727 :=
  one (certified_pair (j:=24726) (d:=225) p9783187873 p9783188323 (by decide +kernel))
private theorem p154849 : Nat.Prime 154849 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p9783979217 : Nat.Prime 9783979217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 1), (359, 1), (154849, 1)]) (.cons p2 (.cons p11 (.cons p359 (.cons p154849 .nil)))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p21221 : Nat.Prime 21221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1061, 1)]) (.cons p2 (.cons p5 (.cons p1061 .nil))) (by decide +kernel)
private theorem p42443 : Nat.Prime 42443 :=
  certified_prime (a:=2) (f:=[(2, 1), (21221, 1)]) (.cons p2 (.cons p21221 .nil)) (by decide +kernel)
private theorem p509317 : Nat.Prime 509317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (42443, 1)]) (.cons p2 (.cons p3 (.cons p42443 .nil))) (by decide +kernel)
private theorem p9783979571 : Nat.Prime 9783979571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (113, 1), (509317, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p113 (.cons p509317 .nil))))) (by decide +kernel)
private theorem row24727 : Covered 24727 24728 :=
  one (certified_pair (j:=24727) (d:=177) p9783979217 p9783979571 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p8887 : Nat.Prime 8887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p1481 .nil))) (by decide +kernel)
private theorem p53323 : Nat.Prime 53323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8887, 1)]) (.cons p2 (.cons p3 (.cons p8887 .nil))) (by decide +kernel)
private theorem p195695411 : Nat.Prime 195695411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (367, 1), (53323, 1)]) (.cons p2 (.cons p5 (.cons p367 (.cons p53323 .nil)))) (by decide +kernel)
private theorem p9784770551 : Nat.Prime 9784770551 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 2), (195695411, 1)]) (.cons p2 (.cons p5 (.cons p195695411 .nil))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p232307 : Nat.Prime 232307 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (2833, 1)]) (.cons p2 (.cons p41 (.cons p2833 .nil))) (by decide +kernel)
private theorem p188168671 : Nat.Prime 188168671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 1), (232307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p232307 .nil)))) (by decide +kernel)
private theorem p9784770893 : Nat.Prime 9784770893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (188168671, 1)]) (.cons p2 (.cons p13 (.cons p188168671 .nil))) (by decide +kernel)
private theorem row24728 : Covered 24728 24729 :=
  one (certified_pair (j:=24728) (d:=171) p9784770551 p9784770893 (by decide +kernel))
private theorem p20521 : Nat.Prime 20521 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9785561977 : Nat.Prime 9785561977 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (37, 1), (179, 1), (20521, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p179 (.cons p20521 .nil))))) (by decide +kernel)
private theorem p10945819 : Nat.Prime 10945819 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (13, 1), (29, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p9785562187 : Nat.Prime 9785562187 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (149, 1), (10945819, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p10945819 .nil)))) (by decide +kernel)
private theorem row24729 : Covered 24729 24730 :=
  one (certified_pair (j:=24729) (d:=105) p9785561977 p9785562187 (by decide +kernel))
private theorem p28087 : Nat.Prime 28087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p151 .nil)))) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p34843 : Nat.Prime 34843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5807, 1)]) (.cons p2 (.cons p3 (.cons p5807 .nil))) (by decide +kernel)
private theorem p9786353411 : Nat.Prime 9786353411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (28087, 1), (34843, 1)]) (.cons p2 (.cons p5 (.cons p28087 (.cons p34843 .nil)))) (by decide +kernel)
private theorem p9786353537 : Nat.Prime 9786353537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (23, 1), (47, 1), (107, 1), (661, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p107 (.cons p661 .nil))))) (by decide +kernel)
private theorem row24730 : Covered 24730 24731 :=
  one (certified_pair (j:=24730) (d:=63) p9786353411 p9786353537 (by decide +kernel))
private theorem p12611 : Nat.Prime 12611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1223393111 : Nat.Prime 1223393111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (89, 1), (109, 1), (12611, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p109 (.cons p12611 .nil))))) (by decide +kernel)
private theorem p9787144889 : Nat.Prime 9787144889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1223393111, 1)]) (.cons p2 (.cons p1223393111 .nil)) (by decide +kernel)
private theorem p126097 : Nat.Prime 126097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 .nil)))) (by decide +kernel)
private theorem p63552889 : Nat.Prime 63552889 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 2), (7, 1), (126097, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p126097 .nil)))) (by decide +kernel)
private theorem p9787144907 : Nat.Prime 9787144907 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (63552889, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p63552889 .nil)))) (by decide +kernel)
private theorem row24731 : Covered 24731 24732 :=
  one (certified_pair (j:=24731) (d:=9) p9787144889 p9787144907 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p9787935907 : Nat.Prime 9787935907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (3023, 1), (3671, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3023 (.cons p3671 .nil))))) (by decide +kernel)
private theorem p24421 : Nat.Prime 24421 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p9787936801 : Nat.Prime 9787936801 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (167, 1), (24421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p24421 .nil))))) (by decide +kernel)
private theorem row24732 : Covered 24732 24733 :=
  one (certified_pair (j:=24732) (d:=447) p9787935907 p9787936801 (by decide +kernel))
private theorem p26892109 : Nat.Prime 26892109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (499, 2)]) (.cons p2 (.cons p3 (.cons p499 .nil))) (by decide +kernel)
private theorem p9788727677 : Nat.Prime 9788727677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (26892109, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p26892109 .nil)))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p9788728007 : Nat.Prime 9788728007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (67, 1), (83, 1), (547, 1), (1609, 1)]) (.cons p2 (.cons p67 (.cons p83 (.cons p547 (.cons p1609 .nil))))) (by decide +kernel)
private theorem row24733 : Covered 24733 24734 :=
  one (certified_pair (j:=24733) (d:=165) p9788727677 p9788728007 (by decide +kernel))
private theorem p9789519293 : Nat.Prime 9789519293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (17, 1), (73, 1), (167, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p73 (.cons p167 (.cons p241 .nil)))))) (by decide +kernel)
private theorem p1809523 : Nat.Prime 1809523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p19 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p9789519431 : Nat.Prime 9789519431 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (541, 1), (1809523, 1)]) (.cons p2 (.cons p5 (.cons p541 (.cons p1809523 .nil)))) (by decide +kernel)
private theorem row24734 : Covered 24734 24735 :=
  one (certified_pair (j:=24734) (d:=69) p9789519293 p9789519431 (by decide +kernel))
private theorem p161237 : Nat.Prime 161237 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (233, 1)]) (.cons p2 (.cons p173 (.cons p233 .nil))) (by decide +kernel)
private theorem p9790310641 : Nat.Prime 9790310641 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (23, 1), (161237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p161237 .nil)))))) (by decide +kernel)
private theorem p47189 : Nat.Prime 47189 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (251, 1)]) (.cons p2 (.cons p47 (.cons p251 .nil))) (by decide +kernel)
private theorem p94379 : Nat.Prime 94379 :=
  certified_prime (a:=2) (f:=[(2, 1), (47189, 1)]) (.cons p2 (.cons p47189 .nil)) (by decide +kernel)
private theorem p9790311187 : Nat.Prime 9790311187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (17, 1), (113, 1), (94379, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 (.cons p94379 .nil))))) (by decide +kernel)
private theorem row24735 : Covered 24735 24736 :=
  one (certified_pair (j:=24735) (d:=273) p9790310641 p9790311187 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p49481 : Nat.Prime 49481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1237, 1)]) (.cons p2 (.cons p5 (.cons p1237 .nil))) (by decide +kernel)
private theorem p9791102357 : Nat.Prime 9791102357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (191, 1), (49481, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p191 (.cons p49481 .nil))))) (by decide +kernel)
private theorem p9791102639 : Nat.Prime 9791102639 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (17, 1), (113, 1), (863, 1), (2953, 1)]) (.cons p2 (.cons p17 (.cons p113 (.cons p863 (.cons p2953 .nil))))) (by decide +kernel)
private theorem row24736 : Covered 24736 24737 :=
  one (certified_pair (j:=24736) (d:=141) p9791102357 p9791102639 (by decide +kernel))
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p1867969 : Nat.Prime 1867969 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 3), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p9791893499 : Nat.Prime 9791893499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2621, 1), (1867969, 1)]) (.cons p2 (.cons p2621 (.cons p1867969 .nil))) (by decide +kernel)
private theorem p121343 : Nat.Prime 121343 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (359, 1)]) (.cons p2 (.cons p13 (.cons p359 .nil))) (by decide +kernel)
private theorem p9791894729 : Nat.Prime 9791894729 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 1), (11, 1), (131, 1), (121343, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p131 (.cons p121343 .nil))))) (by decide +kernel)
private theorem row24737 : Covered 24737 24738 :=
  one (certified_pair (j:=24737) (d:=615) p9791893499 p9791894729 (by decide +kernel))
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p9792685717 : Nat.Prime 9792685717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1), (181, 1), (6947, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p181 (.cons p6947 .nil)))))) (by decide +kernel)
private theorem p8243 : Nat.Prime 8243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p5440381 : Nat.Prime 5440381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (8243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p8243 .nil))))) (by decide +kernel)
private theorem p1632114301 : Nat.Prime 1632114301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (5440381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5440381 .nil)))) (by decide +kernel)
private theorem p9792685807 : Nat.Prime 9792685807 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1632114301, 1)]) (.cons p2 (.cons p3 (.cons p1632114301 .nil))) (by decide +kernel)
private theorem row24738 : Covered 24738 24739 :=
  one (certified_pair (j:=24738) (d:=45) p9792685717 p9792685807 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p18478259 : Nat.Prime 18478259 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (107, 1), (1093, 1)]) (.cons p2 (.cons p79 (.cons p107 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p9793477271 : Nat.Prime 9793477271 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (18478259, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p18478259 .nil)))) (by decide +kernel)
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p234653 : Nat.Prime 234653 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (5333, 1)]) (.cons p2 (.cons p11 (.cons p5333 .nil))) (by decide +kernel)
private theorem p2448369403 : Nat.Prime 2448369403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (47, 1), (234653, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p47 (.cons p234653 .nil))))) (by decide +kernel)
private theorem p9793477613 : Nat.Prime 9793477613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2448369403, 1)]) (.cons p2 (.cons p2448369403 .nil)) (by decide +kernel)
private theorem row24739 : Covered 24739 24740 :=
  one (certified_pair (j:=24739) (d:=171) p9793477271 p9793477613 (by decide +kernel))
private theorem p349795321 : Nat.Prime 349795321 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (19, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p31 (.cons p101 .nil))))))) (by decide +kernel)
private theorem p9794268989 : Nat.Prime 9794268989 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (349795321, 1)]) (.cons p2 (.cons p7 (.cons p349795321 .nil))) (by decide +kernel)
private theorem p1450573 : Nat.Prime 1450573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (109, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p23209169 : Nat.Prime 23209169 :=
  certified_prime (a:=3) (f:=[(2, 4), (1450573, 1)]) (.cons p2 (.cons p1450573 .nil)) (by decide +kernel)
private theorem p9794269319 : Nat.Prime 9794269319 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (211, 1), (23209169, 1)]) (.cons p2 (.cons p211 (.cons p23209169 .nil))) (by decide +kernel)
private theorem row24740 : Covered 24740 24741 :=
  one (certified_pair (j:=24740) (d:=165) p9794268989 p9794269319 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p816255061 : Nat.Prime 816255061 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (41, 1), (449, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p449 (.cons p739 .nil)))))) (by decide +kernel)
private theorem p9795060733 : Nat.Prime 9795060733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (816255061, 1)]) (.cons p2 (.cons p3 (.cons p816255061 .nil))) (by decide +kernel)
private theorem p68021257 : Nat.Prime 68021257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1031, 1), (2749, 1)]) (.cons p2 (.cons p3 (.cons p1031 (.cons p2749 .nil)))) (by decide +kernel)
private theorem p272085029 : Nat.Prime 272085029 :=
  certified_prime (a:=2) (f:=[(2, 2), (68021257, 1)]) (.cons p2 (.cons p68021257 .nil)) (by decide +kernel)
private theorem p544170059 : Nat.Prime 544170059 :=
  certified_prime (a:=2) (f:=[(2, 1), (272085029, 1)]) (.cons p2 (.cons p272085029 .nil)) (by decide +kernel)
private theorem p9795061063 : Nat.Prime 9795061063 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (544170059, 1)]) (.cons p2 (.cons p3 (.cons p544170059 .nil))) (by decide +kernel)
private theorem row24741 : Covered 24741 24742 :=
  one (certified_pair (j:=24741) (d:=165) p9795060733 p9795061063 (by decide +kernel))
private theorem p96149 : Nat.Prime 96149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 2)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p9795852419 : Nat.Prime 9795852419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 2), (421, 1), (96149, 1)]) (.cons p2 (.cons p11 (.cons p421 (.cons p96149 .nil)))) (by decide +kernel)
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p9795852929 : Nat.Prime 9795852929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (29, 1), (739, 1), (3571, 1)]) (.cons p2 (.cons p29 (.cons p739 (.cons p3571 .nil)))) (by decide +kernel)
private theorem row24742 : Covered 24742 24743 :=
  one (certified_pair (j:=24742) (d:=255) p9795852419 p9795852929 (by decide +kernel))
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p5238847 : Nat.Prime 5238847 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (59, 1), (4933, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p4933 .nil)))) (by decide +kernel)
private theorem p9796643891 : Nat.Prime 9796643891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (5238847, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p5238847 .nil))))) (by decide +kernel)
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p9796645073 : Nat.Prime 9796645073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (307, 1), (373, 1), (5347, 1)]) (.cons p2 (.cons p307 (.cons p373 (.cons p5347 .nil)))) (by decide +kernel)
private theorem row24743 : Covered 24743 24744 :=
  one (certified_pair (j:=24743) (d:=591) p9796643891 p9796645073 (by decide +kernel))
private theorem p3565297 : Nat.Prime 3565297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 5), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p9797436157 : Nat.Prime 9797436157 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (229, 1), (3565297, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p3565297 .nil)))) (by decide +kernel)
private theorem p182713 : Nat.Prime 182713 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (23, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p331 .nil)))) (by decide +kernel)
private theorem p9797436487 : Nat.Prime 9797436487 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (331, 1), (182713, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p182713 .nil)))) (by decide +kernel)
private theorem row24744 : Covered 24744 24745 :=
  one (certified_pair (j:=24744) (d:=165) p9797436157 p9797436487 (by decide +kernel))
private theorem p22937 : Nat.Prime 22937 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (61, 1)]) (.cons p2 (.cons p47 (.cons p61 .nil))) (by decide +kernel)
private theorem p18487223 : Nat.Prime 18487223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (31, 1), (22937, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p22937 .nil)))) (by decide +kernel)
private theorem p9798228191 : Nat.Prime 9798228191 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (53, 1), (18487223, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p18487223 .nil)))) (by decide +kernel)
private theorem p9798228197 : Nat.Prime 9798228197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43, 2), (1151, 2)]) (.cons p2 (.cons p43 (.cons p1151 .nil))) (by decide +kernel)
private theorem row24745 : Covered 24745 24746 :=
  one (certified_pair (j:=24745) (d:=3) p9798228191 p9798228197 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p120319 : Nat.Prime 120319 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1823 .nil)))) (by decide +kernel)
private theorem p9799019999 : Nat.Prime 9799019999 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (43, 1), (947, 1), (120319, 1)]) (.cons p2 (.cons p43 (.cons p947 (.cons p120319 .nil)))) (by decide +kernel)
private theorem p66749 : Nat.Prime 66749 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p9799020197 : Nat.Prime 9799020197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 3), (107, 1), (66749, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p66749 .nil)))) (by decide +kernel)
private theorem row24746 : Covered 24746 24747 :=
  one (certified_pair (j:=24746) (d:=99) p9799019999 p9799020197 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p9799811809 : Nat.Prime 9799811809 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 5), (3, 1), (179, 1), (383, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p383 (.cons p1489 .nil))))) (by decide +kernel)
private theorem p2143441 : Nat.Prime 2143441 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (13, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p229 .nil))))) (by decide +kernel)
private theorem p1633302043 : Nat.Prime 1633302043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (2143441, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p2143441 .nil)))) (by decide +kernel)
private theorem p9799812259 : Nat.Prime 9799812259 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1633302043, 1)]) (.cons p2 (.cons p3 (.cons p1633302043 .nil))) (by decide +kernel)
private theorem row24747 : Covered 24747 24748 :=
  one (certified_pair (j:=24747) (d:=225) p9799811809 p9799812259 (by decide +kernel))
private theorem p1921687 : Nat.Prime 1921687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (71, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p347 .nil))))) (by decide +kernel)
private theorem p980060371 : Nat.Prime 980060371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (1921687, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1921687 .nil))))) (by decide +kernel)
private theorem p9800603711 : Nat.Prime 9800603711 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (980060371, 1)]) (.cons p2 (.cons p5 (.cons p980060371 .nil))) (by decide +kernel)
private theorem p15391 : Nat.Prime 15391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p92347 : Nat.Prime 92347 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (15391, 1)]) (.cons p2 (.cons p3 (.cons p15391 .nil))) (by decide +kernel)
private theorem p6094903 : Nat.Prime 6094903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (92347, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p92347 .nil)))) (by decide +kernel)
private theorem p36569419 : Nat.Prime 36569419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6094903, 1)]) (.cons p2 (.cons p3 (.cons p6094903 .nil))) (by decide +kernel)
private theorem p9800604293 : Nat.Prime 9800604293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 1), (36569419, 1)]) (.cons p2 (.cons p67 (.cons p36569419 .nil))) (by decide +kernel)
private theorem row24748 : Covered 24748 24749 :=
  one (certified_pair (j:=24748) (d:=291) p9800603711 p9800604293 (by decide +kernel))
private theorem p3141473 : Nat.Prime 3141473 :=
  certified_prime (a:=3) (f:=[(2, 5), (127, 1), (773, 1)]) (.cons p2 (.cons p127 (.cons p773 .nil))) (by decide +kernel)
private theorem p980139577 : Nat.Prime 980139577 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (3141473, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3141473 .nil)))) (by decide +kernel)
private theorem p9801395771 : Nat.Prime 9801395771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (980139577, 1)]) (.cons p2 (.cons p5 (.cons p980139577 .nil))) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p21067 : Nat.Prime 21067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p3511 .nil))) (by decide +kernel)
private theorem p589877 : Nat.Prime 589877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (21067, 1)]) (.cons p2 (.cons p7 (.cons p21067 .nil))) (by decide +kernel)
private theorem p9801396233 : Nat.Prime 9801396233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (31, 1), (67, 1), (589877, 1)]) (.cons p2 (.cons p31 (.cons p67 (.cons p589877 .nil)))) (by decide +kernel)
private theorem row24749 : Covered 24749 24750 :=
  one (certified_pair (j:=24749) (d:=231) p9801395771 p9801396233 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9013 : Nat.Prime 9013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p1027483 : Nat.Prime 1027483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (9013, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p9013 .nil)))) (by decide +kernel)
private theorem p1633697971 : Nat.Prime 1633697971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (1027483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p1027483 .nil))))) (by decide +kernel)
private theorem p9802187827 : Nat.Prime 9802187827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1633697971, 1)]) (.cons p2 (.cons p3 (.cons p1633697971 .nil))) (by decide +kernel)
private theorem p20011 : Nat.Prime 20011 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p9802188241 : Nat.Prime 9802188241 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (157, 1), (20011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p157 (.cons p20011 .nil)))))) (by decide +kernel)
private theorem row24750 : Covered 24750 24751 :=
  one (certified_pair (j:=24750) (d:=207) p9802187827 p9802188241 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p11083 : Nat.Prime 11083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p1847 .nil))) (by decide +kernel)
private theorem p63179 : Nat.Prime 63179 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1019, 1)]) (.cons p2 (.cons p31 (.cons p1019 .nil))) (by decide +kernel)
private theorem p9802979999 : Nat.Prime 9802979999 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (7, 1), (11083, 1), (63179, 1)]) (.cons p2 (.cons p7 (.cons p11083 (.cons p63179 .nil)))) (by decide +kernel)
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p32069 : Nat.Prime 32069 :=
  certified_prime (a:=2) (f:=[(2, 2), (8017, 1)]) (.cons p2 (.cons p8017 .nil)) (by decide +kernel)
private theorem p76421 : Nat.Prime 76421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (3821, 1)]) (.cons p2 (.cons p5 (.cons p3821 .nil))) (by decide +kernel)
private theorem p9802980197 : Nat.Prime 9802980197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (32069, 1), (76421, 1)]) (.cons p2 (.cons p32069 (.cons p76421 .nil))) (by decide +kernel)
private theorem row24751 : Covered 24751 24752 :=
  one (certified_pair (j:=24751) (d:=99) p9802979999 p9802980197 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1080901 : Nat.Prime 1080901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (1201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p9803772071 : Nat.Prime 9803772071 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (907, 1), (1080901, 1)]) (.cons p2 (.cons p5 (.cons p907 (.cons p1080901 .nil)))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p104683 : Nat.Prime 104683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p239 .nil)))) (by decide +kernel)
private theorem p9803772317 : Nat.Prime 9803772317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (1801, 1), (104683, 1)]) (.cons p2 (.cons p13 (.cons p1801 (.cons p104683 .nil)))) (by decide +kernel)
private theorem row24752 : Covered 24752 24753 :=
  one (certified_pair (j:=24752) (d:=123) p9803772071 p9803772317 (by decide +kernel))
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p21599 : Nat.Prime 21599 :=
  certified_prime (a:=7) (f:=[(2, 1), (10799, 1)]) (.cons p2 (.cons p10799 .nil)) (by decide +kernel)
private theorem p233441993 : Nat.Prime 233441993 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (193, 1), (21599, 1)]) (.cons p2 (.cons p7 (.cons p193 (.cons p21599 .nil)))) (by decide +kernel)
private theorem p9804563707 : Nat.Prime 9804563707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (233441993, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233441993 .nil)))) (by decide +kernel)
private theorem p55333 : Nat.Prime 55333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (29, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p53 .nil)))) (by decide +kernel)
private theorem p9804564937 : Nat.Prime 9804564937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (23, 1), (107, 1), (55333, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 (.cons p55333 .nil))))) (by decide +kernel)
private theorem row24753 : Covered 24753 24754 :=
  one (certified_pair (j:=24753) (d:=615) p9804563707 p9804564937 (by decide +kernel))
private theorem p405247 : Nat.Prime 405247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (29, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p137 .nil))))) (by decide +kernel)
private theorem p9805356413 : Nat.Prime 9805356413 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (263, 1), (405247, 1)]) (.cons p2 (.cons p23 (.cons p263 (.cons p405247 .nil)))) (by decide +kernel)
private theorem p9805356551 : Nat.Prime 9805356551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (23, 1), (61, 1), (97, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p61 (.cons p97 (.cons p131 .nil))))))) (by decide +kernel)
private theorem row24754 : Covered 24754 24755 :=
  one (certified_pair (j:=24754) (d:=69) p9805356413 p9805356551 (by decide +kernel))
private theorem p15679 : Nat.Prime 15679 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p39089 : Nat.Prime 39089 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p349 .nil))) (by decide +kernel)
private theorem p78179 : Nat.Prime 78179 :=
  certified_prime (a:=2) (f:=[(2, 1), (39089, 1)]) (.cons p2 (.cons p39089 .nil)) (by decide +kernel)
private theorem p9806148329 : Nat.Prime 9806148329 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (15679, 1), (78179, 1)]) (.cons p2 (.cons p15679 (.cons p78179 .nil))) (by decide +kernel)
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p197609 : Nat.Prime 197609 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (1453, 1)]) (.cons p2 (.cons p17 (.cons p1453 .nil))) (by decide +kernel)
private theorem p4903074509 : Nat.Prime 4903074509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (6203, 1), (197609, 1)]) (.cons p2 (.cons p6203 (.cons p197609 .nil))) (by decide +kernel)
private theorem p9806149019 : Nat.Prime 9806149019 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4903074509, 1)]) (.cons p2 (.cons p4903074509 .nil)) (by decide +kernel)
private theorem row24755 : Covered 24755 24756 :=
  one (certified_pair (j:=24755) (d:=345) p9806148329 p9806149019 (by decide +kernel))
private theorem p287813 : Nat.Prime 287813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (541, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p541 .nil)))) (by decide +kernel)
private theorem p9806940163 : Nat.Prime 9806940163 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 3), (631, 1), (287813, 1)]) (.cons p2 (.cons p3 (.cons p631 (.cons p287813 .nil)))) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p9806941633 : Nat.Prime 9806941633 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (101, 1), (283, 1), (1787, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p283 (.cons p1787 .nil))))) (by decide +kernel)
private theorem row24756 : Covered 24756 24757 :=
  one (certified_pair (j:=24756) (d:=735) p9806940163 p9806941633 (by decide +kernel))
private theorem p11173 : Nat.Prime 11173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p134077 : Nat.Prime 134077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11173, 1)]) (.cons p2 (.cons p3 (.cons p11173 .nil))) (by decide +kernel)
private theorem p9807732551 : Nat.Prime 9807732551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (11, 1), (19, 1), (134077, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p134077 .nil)))))) (by decide +kernel)
private theorem p545723 : Nat.Prime 545723 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (97, 2)]) (.cons p2 (.cons p29 (.cons p97 .nil))) (by decide +kernel)
private theorem p9807733757 : Nat.Prime 9807733757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (4493, 1), (545723, 1)]) (.cons p2 (.cons p4493 (.cons p545723 .nil))) (by decide +kernel)
private theorem row24757 : Covered 24757 24758 :=
  one (certified_pair (j:=24757) (d:=603) p9807732551 p9807733757 (by decide +kernel))
private theorem p1598521 : Nat.Prime 1598521 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p9808524857 : Nat.Prime 9808524857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (59, 1), (1598521, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p1598521 .nil)))) (by decide +kernel)
private theorem p67523 : Nat.Prime 67523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (13, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p9808526027 : Nat.Prime 9808526027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (37, 1), (151, 1), (67523, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p151 (.cons p67523 .nil))))) (by decide +kernel)
private theorem row24758 : Covered 24758 24759 :=
  one (certified_pair (j:=24758) (d:=585) p9808524857 p9808526027 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p108992419 : Nat.Prime 108992419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3301, 1), (5503, 1)]) (.cons p2 (.cons p3 (.cons p3301 (.cons p5503 .nil)))) (by decide +kernel)
private theorem p9809317711 : Nat.Prime 9809317711 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (108992419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p108992419 .nil)))) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p116777593 : Nat.Prime 116777593 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (131, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p4127 .nil)))) (by decide +kernel)
private theorem p9809317813 : Nat.Prime 9809317813 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 2), (3, 1), (7, 1), (116777593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p116777593 .nil)))) (by decide +kernel)
private theorem row24759 : Covered 24759 24760 :=
  one (certified_pair (j:=24759) (d:=51) p9809317711 p9809317813 (by decide +kernel))
private theorem p6185441 : Nat.Prime 6185441 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (67, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p577 .nil)))) (by decide +kernel)
private theorem p9810109427 : Nat.Prime 9810109427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (61, 1), (6185441, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p6185441 .nil)))) (by decide +kernel)
private theorem p10039 : Nat.Prime 10039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p9810110801 : Nat.Prime 9810110801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (7, 1), (349, 1), (10039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p349 (.cons p10039 .nil))))) (by decide +kernel)
private theorem row24760 : Covered 24760 24761 :=
  one (certified_pair (j:=24760) (d:=687) p9810109427 p9810110801 (by decide +kernel))
private theorem p87597343 : Nat.Prime 87597343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (29, 1), (61, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p61 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p9810902417 : Nat.Prime 9810902417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (87597343, 1)]) (.cons p2 (.cons p7 (.cons p87597343 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12437 : Nat.Prime 12437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3109, 1)]) (.cons p2 (.cons p3109 .nil)) (by decide +kernel)
private theorem p4905451289 : Nat.Prime 4905451289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (47, 1), (1049, 1), (12437, 1)]) (.cons p2 (.cons p47 (.cons p1049 (.cons p12437 .nil)))) (by decide +kernel)
private theorem p9810902579 : Nat.Prime 9810902579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4905451289, 1)]) (.cons p2 (.cons p4905451289 .nil)) (by decide +kernel)
private theorem row24761 : Covered 24761 24762 :=
  one (certified_pair (j:=24761) (d:=81) p9810902417 p9810902579 (by decide +kernel))
private theorem p545094161 : Nat.Prime 545094161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (127, 1), (4127, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p127 (.cons p4127 .nil))))) (by decide +kernel)
private theorem p9811694899 : Nat.Prime 9811694899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (545094161, 1)]) (.cons p2 (.cons p3 (.cons p545094161 .nil))) (by decide +kernel)
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p9811694929 : Nat.Prime 9811694929 :=
  certified_prime_with_fuel (fuel:=34) (a:=41) (f:=[(2, 4), (3, 1), (7, 2), (31, 1), (37, 1), (3637, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p37 (.cons p3637 .nil)))))) (by decide +kernel)
private theorem row24762 : Covered 24762 24763 :=
  one (certified_pair (j:=24762) (d:=15) p9811694899 p9811694929 (by decide +kernel))
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p11273 : Nat.Prime 11273 :=
  certified_prime (a:=3) (f:=[(2, 3), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p157823 : Nat.Prime 157823 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11273, 1)]) (.cons p2 (.cons p7 (.cons p11273 .nil))) (by decide +kernel)
private theorem p9812487203 : Nat.Prime 9812487203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (4441, 1), (157823, 1)]) (.cons p2 (.cons p7 (.cons p4441 (.cons p157823 .nil)))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p5575277 : Nat.Prime 5575277 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (83, 1), (2399, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p2399 .nil)))) (by decide +kernel)
private theorem p9812487521 : Nat.Prime 9812487521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (5575277, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5575277 .nil)))) (by decide +kernel)
private theorem row24763 : Covered 24763 24764 :=
  one (certified_pair (j:=24763) (d:=159) p9812487203 p9812487521 (by decide +kernel))
private theorem p9813279041 : Nat.Prime 9813279041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (73, 1), (199, 1), (2111, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p199 (.cons p2111 .nil))))) (by decide +kernel)
private theorem p446058211 : Nat.Prime 446058211 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (71, 1), (89, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p71 (.cons p89 (.cons p181 .nil))))))) (by decide +kernel)
private theorem p9813280643 : Nat.Prime 9813280643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (446058211, 1)]) (.cons p2 (.cons p11 (.cons p446058211 .nil))) (by decide +kernel)
private theorem row24764 : Covered 24764 24765 :=
  one (certified_pair (j:=24764) (d:=801) p9813279041 p9813280643 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p1635678523 : Nat.Prime 1635678523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (61, 1), (103, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p103 (.cons p1607 .nil))))) (by decide +kernel)
private theorem p9814071139 : Nat.Prime 9814071139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1635678523, 1)]) (.cons p2 (.cons p3 (.cons p1635678523 .nil))) (by decide +kernel)
private theorem p191801 : Nat.Prime 191801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p9814073569 : Nat.Prime 9814073569 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 5), (3, 1), (13, 1), (41, 1), (191801, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p191801 .nil))))) (by decide +kernel)
private theorem row24765 : Covered 24765 24766 :=
  one (certified_pair (j:=24765) (d:=1215) p9814071139 p9814073569 (by decide +kernel))
private theorem p33889 : Nat.Prime 33889 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p353 .nil))) (by decide +kernel)
private theorem p9814864403 : Nat.Prime 9814864403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (137, 1), (151, 1), (33889, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p151 (.cons p33889 .nil))))) (by decide +kernel)
private theorem p4091 : Nat.Prime 4091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p613429087 : Nat.Prime 613429087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (373, 1), (4091, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p373 (.cons p4091 .nil))))) (by decide +kernel)
private theorem p9814865393 : Nat.Prime 9814865393 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (613429087, 1)]) (.cons p2 (.cons p613429087 .nil)) (by decide +kernel)
private theorem row24766 : Covered 24766 24767 :=
  one (certified_pair (j:=24766) (d:=495) p9814864403 p9814865393 (by decide +kernel))
private theorem p240109 : Nat.Prime 240109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (11, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p107 .nil))))) (by decide +kernel)
private theorem p6723053 : Nat.Prime 6723053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (240109, 1)]) (.cons p2 (.cons p7 (.cons p240109 .nil))) (by decide +kernel)
private theorem p9815657381 : Nat.Prime 9815657381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (6723053, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p6723053 .nil)))) (by decide +kernel)
private theorem p56171 : Nat.Prime 56171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p137 .nil)))) (by decide +kernel)
private theorem p9815657567 : Nat.Prime 9815657567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (13, 2), (47, 1), (56171, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p47 (.cons p56171 .nil))))) (by decide +kernel)
private theorem row24767 : Covered 24767 24768 :=
  one (certified_pair (j:=24767) (d:=93) p9815657381 p9815657567 (by decide +kernel))
private theorem p84299 : Nat.Prime 84299 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (373, 1)]) (.cons p2 (.cons p113 (.cons p373 .nil))) (by decide +kernel)
private theorem p9816449953 : Nat.Prime 9816449953 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (1213, 1), (84299, 1)]) (.cons p2 (.cons p3 (.cons p1213 (.cons p84299 .nil)))) (by decide +kernel)
private theorem p5193889 : Nat.Prime 5193889 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (59, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p131 .nil))))) (by decide +kernel)
private theorem p9816450211 : Nat.Prime 9816450211 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (5193889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5193889 .nil))))) (by decide +kernel)
private theorem row24768 : Covered 24768 24769 :=
  one (certified_pair (j:=24768) (d:=129) p9816449953 p9816450211 (by decide +kernel))
private theorem p685849 : Nat.Prime 685849 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17, 1), (41, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p9817242587 : Nat.Prime 9817242587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (421, 1), (685849, 1)]) (.cons p2 (.cons p17 (.cons p421 (.cons p685849 .nil)))) (by decide +kernel)
private theorem p829159 : Nat.Prime 829159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p739 .nil))))) (by decide +kernel)
private theorem p33166361 : Nat.Prime 33166361 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (829159, 1)]) (.cons p2 (.cons p5 (.cons p829159 .nil))) (by decide +kernel)
private theorem p9817242857 : Nat.Prime 9817242857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (37, 1), (33166361, 1)]) (.cons p2 (.cons p37 (.cons p33166361 .nil))) (by decide +kernel)
private theorem row24769 : Covered 24769 24770 :=
  one (certified_pair (j:=24769) (d:=135) p9817242587 p9817242857 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9818035229 : Nat.Prime 9818035229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (127, 1), (653, 1), (1741, 1)]) (.cons p2 (.cons p17 (.cons p127 (.cons p653 (.cons p1741 .nil))))) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9818035559 : Nat.Prime 9818035559 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (521, 1), (3019, 1), (3121, 1)]) (.cons p2 (.cons p521 (.cons p3019 (.cons p3121 .nil)))) (by decide +kernel)
private theorem row24770 : Covered 24770 24771 :=
  one (certified_pair (j:=24770) (d:=165) p9818035229 p9818035559 (by decide +kernel))
private theorem p1239751 : Nat.Prime 1239751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p148770121 : Nat.Prime 148770121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (1239751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1239751 .nil)))) (by decide +kernel)
private theorem p9818827987 : Nat.Prime 9818827987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (148770121, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p148770121 .nil)))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9818828209 : Nat.Prime 9818828209 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 3), (7, 1), (19, 1), (73, 1), (2341, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p73 (.cons p2341 .nil)))))) (by decide +kernel)
private theorem row24771 : Covered 24771 24772 :=
  one (certified_pair (j:=24771) (d:=111) p9818827987 p9818828209 (by decide +kernel))
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p2011393 : Nat.Prime 2011393 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 4), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p9819620627 : Nat.Prime 9819620627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2441, 1), (2011393, 1)]) (.cons p2 (.cons p2441 (.cons p2011393 .nil))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p6829 : Nat.Prime 6829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p150239 : Nat.Prime 150239 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (6829, 1)]) (.cons p2 (.cons p11 (.cons p6829 .nil))) (by decide +kernel)
private theorem p9819621041 : Nat.Prime 9819621041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (19, 1), (43, 1), (150239, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p150239 .nil))))) (by decide +kernel)
private theorem row24772 : Covered 24772 24773 :=
  one (certified_pair (j:=24772) (d:=207) p9819620627 p9819621041 (by decide +kernel))
private theorem p160627 : Nat.Prime 160627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1409, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p9820413527 : Nat.Prime 9820413527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (397, 1), (160627, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p397 (.cons p160627 .nil))))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8111 : Nat.Prime 8111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p2335969 : Nat.Prime 2335969 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 2), (8111, 1)]) (.cons p2 (.cons p3 (.cons p8111 .nil))) (by decide +kernel)
private theorem p9820413677 : Nat.Prime 9820413677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1051, 1), (2335969, 1)]) (.cons p2 (.cons p1051 (.cons p2335969 .nil))) (by decide +kernel)
private theorem row24773 : Covered 24773 24774 :=
  one (certified_pair (j:=24773) (d:=75) p9820413527 p9820413677 (by decide +kernel))
private theorem p40921693 : Nat.Prime 40921693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (59, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p59 (.cons p359 .nil)))))) (by decide +kernel)
private theorem p1636867721 : Nat.Prime 1636867721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (40921693, 1)]) (.cons p2 (.cons p5 (.cons p40921693 .nil))) (by decide +kernel)
private theorem p9821206327 : Nat.Prime 9821206327 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1636867721, 1)]) (.cons p2 (.cons p3 (.cons p1636867721 .nil))) (by decide +kernel)
private theorem p15641 : Nat.Prime 15641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p281539 : Nat.Prime 281539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (15641, 1)]) (.cons p2 (.cons p3 (.cons p15641 .nil))) (by decide +kernel)
private theorem p9821206477 : Nat.Prime 9821206477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (17, 1), (19, 1), (281539, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p281539 .nil))))) (by decide +kernel)
private theorem row24774 : Covered 24774 24775 :=
  one (certified_pair (j:=24774) (d:=75) p9821206327 p9821206477 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p16529 : Nat.Prime 16529 :=
  certified_prime (a:=3) (f:=[(2, 4), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p2281003 : Nat.Prime 2281003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (16529, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p16529 .nil)))) (by decide +kernel)
private theorem p9821998919 : Nat.Prime 9821998919 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (2153, 1), (2281003, 1)]) (.cons p2 (.cons p2153 (.cons p2281003 .nil))) (by decide +kernel)
private theorem p43051 : Nat.Prime 43051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 .nil))))) (by decide +kernel)
private theorem p57037 : Nat.Prime 57037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p9821999549 : Nat.Prime 9821999549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (43051, 1), (57037, 1)]) (.cons p2 (.cons p43051 (.cons p57037 .nil))) (by decide +kernel)
private theorem row24775 : Covered 24775 24776 :=
  one (certified_pair (j:=24775) (d:=315) p9821998919 p9821999549 (by decide +kernel))
private theorem p21557 : Nat.Prime 21557 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (317, 1)]) (.cons p2 (.cons p17 (.cons p317 .nil))) (by decide +kernel)
private theorem p9822791963 : Nat.Prime 9822791963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 1), (3121, 1), (21557, 1)]) (.cons p2 (.cons p73 (.cons p3121 (.cons p21557 .nil)))) (by decide +kernel)
private theorem p14741 : Nat.Prime 14741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p29483 : Nat.Prime 29483 :=
  certified_prime (a:=2) (f:=[(2, 1), (14741, 1)]) (.cons p2 (.cons p14741 .nil)) (by decide +kernel)
private theorem p111622639 : Nat.Prime 111622639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (631, 1), (29483, 1)]) (.cons p2 (.cons p3 (.cons p631 (.cons p29483 .nil)))) (by decide +kernel)
private theorem p9822792233 : Nat.Prime 9822792233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (111622639, 1)]) (.cons p2 (.cons p11 (.cons p111622639 .nil))) (by decide +kernel)
private theorem row24776 : Covered 24776 24777 :=
  one (certified_pair (j:=24776) (d:=135) p9822791963 p9822792233 (by decide +kernel))
private theorem p1269197 : Nat.Prime 1269197 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (71, 1), (109, 1)]) (.cons p2 (.cons p41 (.cons p71 (.cons p109 .nil)))) (by decide +kernel)
private theorem p9823584781 : Nat.Prime 9823584781 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (43, 1), (1269197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p1269197 .nil))))) (by decide +kernel)
private theorem p1637264201 : Nat.Prime 1637264201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (11, 1), (13, 1), (19, 1), (23, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p19 (.cons p23 (.cons p131 .nil))))))) (by decide +kernel)
private theorem p9823585207 : Nat.Prime 9823585207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1637264201, 1)]) (.cons p2 (.cons p3 (.cons p1637264201 .nil))) (by decide +kernel)
private theorem row24777 : Covered 24777 24778 :=
  one (certified_pair (j:=24777) (d:=213) p9823584781 p9823585207 (by decide +kernel))
private theorem p446562631 : Nat.Prime 446562631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (53, 1), (5507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 (.cons p5507 .nil)))))) (by decide +kernel)
private theorem p9824377883 : Nat.Prime 9824377883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (446562631, 1)]) (.cons p2 (.cons p11 (.cons p446562631 .nil))) (by decide +kernel)
private theorem p3364513 : Nat.Prime 3364513 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (101, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p347 .nil)))) (by decide +kernel)
private theorem p9824377961 : Nat.Prime 9824377961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (73, 1), (3364513, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p3364513 .nil)))) (by decide +kernel)
private theorem row24778 : Covered 24778 24779 :=
  one (certified_pair (j:=24778) (d:=39) p9824377883 p9824377961 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p20743 : Nat.Prime 20743 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3457, 1)]) (.cons p2 (.cons p3 (.cons p3457 .nil))) (by decide +kernel)
private theorem p9825170867 : Nat.Prime 9825170867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (1471, 1), (20743, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1471 (.cons p20743 .nil))))) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p184351 : Nat.Prime 184351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (1229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p9825170897 : Nat.Prime 9825170897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (3331, 1), (184351, 1)]) (.cons p2 (.cons p3331 (.cons p184351 .nil))) (by decide +kernel)
private theorem row24779 : Covered 24779 24780 :=
  one (certified_pair (j:=24779) (d:=15) p9825170867 p9825170897 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p3773411 : Nat.Prime 3773411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (401, 1), (941, 1)]) (.cons p2 (.cons p5 (.cons p401 (.cons p941 .nil)))) (by decide +kernel)
private theorem p7546823 : Nat.Prime 7546823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3773411, 1)]) (.cons p2 (.cons p3773411 .nil)) (by decide +kernel)
private theorem p9825963547 : Nat.Prime 9825963547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (7546823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p7546823 .nil))))) (by decide +kernel)
private theorem p9825964201 : Nat.Prime 9825964201 :=
  certified_prime_with_fuel (fuel:=34) (a:=47) (f:=[(2, 3), (3, 4), (5, 2), (13, 2), (37, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p97 .nil)))))) (by decide +kernel)
private theorem row24780 : Covered 24780 24781 :=
  one (certified_pair (j:=24780) (d:=327) p9825963547 p9825964201 (by decide +kernel))
private theorem p42337 : Nat.Prime 42337 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p58027 : Nat.Prime 58027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p509 .nil)))) (by decide +kernel)
private theorem p9826756397 : Nat.Prime 9826756397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (42337, 1), (58027, 1)]) (.cons p2 (.cons p42337 (.cons p58027 .nil))) (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p12269 : Nat.Prime 12269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3067, 1)]) (.cons p2 (.cons p3067 .nil)) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p400471 : Nat.Prime 400471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1907 .nil))))) (by decide +kernel)
private theorem p9826757399 : Nat.Prime 9826757399 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (12269, 1), (400471, 1)]) (.cons p2 (.cons p12269 (.cons p400471 .nil))) (by decide +kernel)
private theorem row24781 : Covered 24781 24782 :=
  one (certified_pair (j:=24781) (d:=501) p9826756397 p9826757399 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p49253 : Nat.Prime 49253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1759, 1)]) (.cons p2 (.cons p7 (.cons p1759 .nil))) (by decide +kernel)
private theorem p9827549597 : Nat.Prime 9827549597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (83, 1), (601, 1), (49253, 1)]) (.cons p2 (.cons p83 (.cons p601 (.cons p49253 .nil)))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p51723949 : Nat.Prime 51723949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2017, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p2017 (.cons p2137 .nil)))) (by decide +kernel)
private theorem p9827550311 : Nat.Prime 9827550311 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (51723949, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p51723949 .nil)))) (by decide +kernel)
private theorem row24782 : Covered 24782 24783 :=
  one (certified_pair (j:=24782) (d:=357) p9827549597 p9827550311 (by decide +kernel))
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p20443 : Nat.Prime 20443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p3407 .nil))) (by decide +kernel)
private theorem p5233409 : Nat.Prime 5233409 :=
  certified_prime (a:=3) (f:=[(2, 8), (20443, 1)]) (.cons p2 (.cons p20443 .nil)) (by decide +kernel)
private theorem p9828342103 : Nat.Prime 9828342103 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (313, 1), (5233409, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p5233409 .nil)))) (by decide +kernel)
private theorem p9828343981 : Nat.Prime 9828343981 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 2), (3, 5), (5, 1), (7, 1), (13, 1), (71, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p71 (.cons p313 .nil))))))) (by decide +kernel)
private theorem row24783 : Covered 24783 24784 :=
  one (certified_pair (j:=24783) (d:=939) p9828342103 p9828343981 (by decide +kernel))
private theorem p2640821 : Nat.Prime 2640821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p1451 .nil))))) (by decide +kernel)
private theorem p9829135763 : Nat.Prime 9829135763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1861, 1), (2640821, 1)]) (.cons p2 (.cons p1861 (.cons p2640821 .nil))) (by decide +kernel)
private theorem p122864207 : Nat.Prime 122864207 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (523, 1), (5107, 1)]) (.cons p2 (.cons p23 (.cons p523 (.cons p5107 .nil)))) (by decide +kernel)
private theorem p9829136561 : Nat.Prime 9829136561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (122864207, 1)]) (.cons p2 (.cons p5 (.cons p122864207 .nil))) (by decide +kernel)
private theorem row24784 : Covered 24784 24785 :=
  one (certified_pair (j:=24784) (d:=399) p9829135763 p9829136561 (by decide +kernel))
private theorem p31709449 : Nat.Prime 31709449 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (73, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p2011 .nil)))) (by decide +kernel)
private theorem p9829929191 : Nat.Prime 9829929191 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (31709449, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p31709449 .nil)))) (by decide +kernel)
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p56873 : Nat.Prime 56873 :=
  certified_prime (a:=3) (f:=[(2, 3), (7109, 1)]) (.cons p2 (.cons p7109 .nil)) (by decide +kernel)
private theorem p84740771 : Nat.Prime 84740771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (149, 1), (56873, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p56873 .nil)))) (by decide +kernel)
private theorem p9829929437 : Nat.Prime 9829929437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (84740771, 1)]) (.cons p2 (.cons p29 (.cons p84740771 .nil))) (by decide +kernel)
private theorem row24785 : Covered 24785 24786 :=
  one (certified_pair (j:=24785) (d:=123) p9829929191 p9829929437 (by decide +kernel))
private theorem p527173 : Nat.Prime 527173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (197, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p223 .nil)))) (by decide +kernel)
private theorem p819226843 : Nat.Prime 819226843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (527173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p527173 .nil))))) (by decide +kernel)
private theorem p9830722117 : Nat.Prime 9830722117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (819226843, 1)]) (.cons p2 (.cons p3 (.cons p819226843 .nil))) (by decide +kernel)
private theorem p7802161 : Nat.Prime 7802161 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (19, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p546151271 : Nat.Prime 546151271 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (7802161, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7802161 .nil)))) (by decide +kernel)
private theorem p9830722879 : Nat.Prime 9830722879 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 2), (546151271, 1)]) (.cons p2 (.cons p3 (.cons p546151271 .nil))) (by decide +kernel)
private theorem row24786 : Covered 24786 24787 :=
  one (certified_pair (j:=24786) (d:=381) p9830722117 p9830722879 (by decide +kernel))
private theorem p1051499 : Nat.Prime 1051499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p59 (.cons p67 .nil))))) (by decide +kernel)
private theorem p9831515651 : Nat.Prime 9831515651 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (17, 1), (1051499, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p1051499 .nil))))) (by decide +kernel)
private theorem p9831515777 : Nat.Prime 9831515777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (151, 1), (271, 1), (1877, 1)]) (.cons p2 (.cons p151 (.cons p271 (.cons p1877 .nil)))) (by decide +kernel)
private theorem row24787 : Covered 24787 24788 :=
  one (certified_pair (j:=24787) (d:=63) p9831515651 p9831515777 (by decide +kernel))
private theorem p983230891 : Nat.Prime 983230891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (179, 1), (277, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p277 (.cons p661 .nil)))))) (by decide +kernel)
private theorem p9832308911 : Nat.Prime 9832308911 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (983230891, 1)]) (.cons p2 (.cons p5 (.cons p983230891 .nil))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p9832309013 : Nat.Prime 9832309013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (127, 1), (199, 1), (5119, 1)]) (.cons p2 (.cons p19 (.cons p127 (.cons p199 (.cons p5119 .nil))))) (by decide +kernel)
private theorem row24788 : Covered 24788 24789 :=
  one (certified_pair (j:=24788) (d:=51) p9832308911 p9832309013 (by decide +kernel))
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p9833101843 : Nat.Prime 9833101843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (1741, 1), (6871, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p1741 (.cons p6871 .nil))))) (by decide +kernel)
private theorem p13657087 : Nat.Prime 13657087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (17, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p9833102641 : Nat.Prime 9833102641 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (13657087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13657087 .nil)))) (by decide +kernel)
private theorem row24789 : Covered 24789 24790 :=
  one (certified_pair (j:=24789) (d:=399) p9833101843 p9833102641 (by decide +kernel))
private theorem p11987 : Nat.Prime 11987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p13 (.cons p461 .nil))) (by decide +kernel)
private theorem p43512811 : Nat.Prime 43512811 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (11987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p11987 .nil))))) (by decide +kernel)
private theorem p9833895287 : Nat.Prime 9833895287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (113, 1), (43512811, 1)]) (.cons p2 (.cons p113 (.cons p43512811 .nil))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4131889 : Nat.Prime 4131889 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (59, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1459 .nil)))) (by decide +kernel)
private theorem p9833895821 : Nat.Prime 9833895821 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (17, 1), (4131889, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p4131889 .nil))))) (by decide +kernel)
private theorem row24790 : Covered 24790 24791 :=
  one (certified_pair (j:=24790) (d:=267) p9833895287 p9833895821 (by decide +kernel))
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p245941 : Nat.Prime 245941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (4099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4099 .nil)))) (by decide +kernel)
private theorem p9834688709 : Nat.Prime 9834688709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (769, 1), (245941, 1)]) (.cons p2 (.cons p13 (.cons p769 (.cons p245941 .nil)))) (by decide +kernel)
private theorem p94151 : Nat.Prime 94151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p188303 : Nat.Prime 188303 :=
  certified_prime (a:=5) (f:=[(2, 1), (94151, 1)]) (.cons p2 (.cons p94151 .nil)) (by decide +kernel)
private theorem p4917344543 : Nat.Prime 4917344543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (1187, 1), (188303, 1)]) (.cons p2 (.cons p11 (.cons p1187 (.cons p188303 .nil)))) (by decide +kernel)
private theorem p9834689087 : Nat.Prime 9834689087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4917344543, 1)]) (.cons p2 (.cons p4917344543 .nil)) (by decide +kernel)
private theorem row24791 : Covered 24791 24792 :=
  one (certified_pair (j:=24791) (d:=189) p9834688709 p9834689087 (by decide +kernel))
private theorem p81962351 : Nat.Prime 81962351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (1187, 1), (1381, 1)]) (.cons p2 (.cons p5 (.cons p1187 (.cons p1381 .nil)))) (by decide +kernel)
private theorem p9835482121 : Nat.Prime 9835482121 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (81962351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p81962351 .nil)))) (by decide +kernel)
private theorem p21288923 : Nat.Prime 21288923 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (259621, 1)]) (.cons p2 (.cons p41 (.cons p259621 .nil))) (by decide +kernel)
private theorem p9835482427 : Nat.Prime 9835482427 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (21288923, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p21288923 .nil))))) (by decide +kernel)
private theorem row24792 : Covered 24792 24793 :=
  one (certified_pair (j:=24792) (d:=153) p9835482121 p9835482427 (by decide +kernel))
private theorem p159571 : Nat.Prime 159571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p9836275583 : Nat.Prime 9836275583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (17, 1), (37, 1), (159571, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 (.cons p159571 .nil))))) (by decide +kernel)
private theorem p27917 : Nat.Prime 27917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (997, 1)]) (.cons p2 (.cons p7 (.cons p997 .nil))) (by decide +kernel)
private theorem p9836275781 : Nat.Prime 9836275781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (223, 1), (27917, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p223 (.cons p27917 .nil))))) (by decide +kernel)
private theorem row24793 : Covered 24793 24794 :=
  one (certified_pair (j:=24793) (d:=99) p9836275583 p9836275781 (by decide +kernel))
private theorem p76003 : Nat.Prime 76003 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (53, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p239 .nil)))) (by decide +kernel)
private theorem p9837068291 : Nat.Prime 9837068291 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (43, 2), (76003, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p76003 .nil))))) (by decide +kernel)
private theorem p70313 : Nat.Prime 70313 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p9837069953 : Nat.Prime 9837069953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (1093, 1), (70313, 1)]) (.cons p2 (.cons p1093 (.cons p70313 .nil))) (by decide +kernel)
private theorem row24794 : Covered 24794 24795 :=
  one (certified_pair (j:=24794) (d:=831) p9837068291 p9837069953 (by decide +kernel))
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p9837862561 : Nat.Prime 9837862561 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (3, 3), (5, 1), (19, 1), (29, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p4133 .nil)))))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p3556711 : Nat.Prime 3556711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (4391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4391 .nil)))) (by decide +kernel)
private theorem p9837862627 : Nat.Prime 9837862627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (461, 1), (3556711, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p3556711 .nil)))) (by decide +kernel)
private theorem row24795 : Covered 24795 24796 :=
  one (certified_pair (j:=24795) (d:=33) p9837862561 p9837862627 (by decide +kernel))
private theorem p28001 : Nat.Prime 28001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p9838655369 : Nat.Prime 9838655369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (167, 1), (263, 1), (28001, 1)]) (.cons p2 (.cons p167 (.cons p263 (.cons p28001 .nil)))) (by decide +kernel)
private theorem p48989 : Nat.Prime 48989 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (331, 1)]) (.cons p2 (.cons p37 (.cons p331 .nil))) (by decide +kernel)
private theorem p100417 : Nat.Prime 100417 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p9838656827 : Nat.Prime 9838656827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (48989, 1), (100417, 1)]) (.cons p2 (.cons p48989 (.cons p100417 .nil))) (by decide +kernel)
private theorem row24796 : Covered 24796 24797 :=
  one (certified_pair (j:=24796) (d:=729) p9838655369 p9838656827 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p289395559 : Nat.Prime 289395559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (1993, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p1993 (.cons p2689 .nil)))) (by decide +kernel)
private theorem p9839449007 : Nat.Prime 9839449007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (289395559, 1)]) (.cons p2 (.cons p17 (.cons p289395559 .nil))) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p491972513 : Nat.Prime 491972513 :=
  certified_prime (a:=3) (f:=[(2, 5), (3911, 1), (3931, 1)]) (.cons p2 (.cons p3911 (.cons p3931 .nil))) (by decide +kernel)
private theorem p9839450261 : Nat.Prime 9839450261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (491972513, 1)]) (.cons p2 (.cons p5 (.cons p491972513 .nil))) (by decide +kernel)
private theorem row24797 : Covered 24797 24798 :=
  one (certified_pair (j:=24797) (d:=627) p9839449007 p9839450261 (by decide +kernel))
private theorem p53117 : Nat.Prime 53117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p9840242953 : Nat.Prime 9840242953 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (31, 1), (83, 1), (53117, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 (.cons p53117 .nil))))) (by decide +kernel)
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p9840243451 : Nat.Prime 9840243451 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (19, 1), (83, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p83 (.cons p2447 .nil))))))) (by decide +kernel)
private theorem row24798 : Covered 24798 24799 :=
  one (certified_pair (j:=24798) (d:=249) p9840242953 p9840243451 (by decide +kernel))
private theorem p9241 : Nat.Prime 9241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p24203 : Nat.Prime 24203 :=
  certified_prime (a:=2) (f:=[(2, 1), (12101, 1)]) (.cons p2 (.cons p12101 .nil)) (by decide +kernel)
private theorem p9841036613 : Nat.Prime 9841036613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (9241, 1), (24203, 1)]) (.cons p2 (.cons p11 (.cons p9241 (.cons p24203 .nil)))) (by decide +kernel)
private theorem p1006241 : Nat.Prime 1006241 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (19, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p331 .nil)))) (by decide +kernel)
private theorem p984103699 : Nat.Prime 984103699 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (163, 1), (1006241, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1006241 .nil)))) (by decide +kernel)
private theorem p9841036991 : Nat.Prime 9841036991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (984103699, 1)]) (.cons p2 (.cons p5 (.cons p984103699 .nil))) (by decide +kernel)
private theorem row24799 : Covered 24799 24800 :=
  one (certified_pair (j:=24799) (d:=189) p9841036613 p9841036991 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p9841830407 : Nat.Prime 9841830407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (211, 1), (853, 1), (1439, 1)]) (.cons p2 (.cons p19 (.cons p211 (.cons p853 (.cons p1439 .nil))))) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p29587 : Nat.Prime 29587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4931, 1)]) (.cons p2 (.cons p3 (.cons p4931 .nil))) (by decide +kernel)
private theorem p1065133 : Nat.Prime 1065133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29587, 1)]) (.cons p2 (.cons p3 (.cons p29587 .nil))) (by decide +kernel)
private theorem p6390799 : Nat.Prime 6390799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1065133, 1)]) (.cons p2 (.cons p3 (.cons p1065133 .nil))) (by decide +kernel)
private theorem p9841830461 : Nat.Prime 9841830461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (6390799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p6390799 .nil))))) (by decide +kernel)
private theorem row24800 : Covered 24800 24801 :=
  one (certified_pair (j:=24800) (d:=27) p9841830407 p9841830461 (by decide +kernel))
private theorem p78157 : Nat.Prime 78157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p9842623639 : Nat.Prime 9842623639 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (139, 1), (151, 1), (78157, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p151 (.cons p78157 .nil))))) (by decide +kernel)
private theorem p678989 : Nat.Prime 678989 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1), (853, 1)]) (.cons p2 (.cons p199 (.cons p853 .nil))) (by decide +kernel)
private theorem p820218713 : Nat.Prime 820218713 :=
  certified_prime (a:=3) (f:=[(2, 3), (151, 1), (678989, 1)]) (.cons p2 (.cons p151 (.cons p678989 .nil))) (by decide +kernel)
private theorem p9842624557 : Nat.Prime 9842624557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (820218713, 1)]) (.cons p2 (.cons p3 (.cons p820218713 .nil))) (by decide +kernel)
private theorem row24801 : Covered 24801 24802 :=
  one (certified_pair (j:=24801) (d:=459) p9842623639 p9842624557 (by decide +kernel))
private theorem p332009 : Nat.Prime 332009 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (883, 1)]) (.cons p2 (.cons p47 (.cons p883 .nil))) (by decide +kernel)
private theorem p664019 : Nat.Prime 664019 :=
  certified_prime (a:=2) (f:=[(2, 1), (332009, 1)]) (.cons p2 (.cons p332009 .nil)) (by decide +kernel)
private theorem p4921708829 : Nat.Prime 4921708829 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (17, 1), (109, 1), (664019, 1)]) (.cons p2 (.cons p17 (.cons p109 (.cons p664019 .nil)))) (by decide +kernel)
private theorem p9843417659 : Nat.Prime 9843417659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4921708829, 1)]) (.cons p2 (.cons p4921708829 .nil)) (by decide +kernel)
private theorem p9843417929 : Nat.Prime 9843417929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (43, 1), (47, 1), (59, 1), (607, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p47 (.cons p59 (.cons p607 .nil)))))) (by decide +kernel)
private theorem row24802 : Covered 24802 24803 :=
  one (certified_pair (j:=24802) (d:=135) p9843417659 p9843417929 (by decide +kernel))
private theorem p2417537 : Nat.Prime 2417537 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p4922105333 : Nat.Prime 4922105333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (509, 1), (2417537, 1)]) (.cons p2 (.cons p509 (.cons p2417537 .nil))) (by decide +kernel)
private theorem p9844210667 : Nat.Prime 9844210667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4922105333, 1)]) (.cons p2 (.cons p4922105333 .nil)) (by decide +kernel)
private theorem p329723 : Nat.Prime 329723 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (4021, 1)]) (.cons p2 (.cons p41 (.cons p4021 .nil))) (by decide +kernel)
private theorem p3956677 : Nat.Prime 3956677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (329723, 1)]) (.cons p2 (.cons p3 (.cons p329723 .nil))) (by decide +kernel)
private theorem p9844212377 : Nat.Prime 9844212377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (311, 1), (3956677, 1)]) (.cons p2 (.cons p311 (.cons p3956677 .nil))) (by decide +kernel)
private theorem row24803 : Covered 24803 24804 :=
  one (certified_pair (j:=24803) (d:=855) p9844210667 p9844212377 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p1827209 : Nat.Prime 1827209 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (6173, 1)]) (.cons p2 (.cons p37 (.cons p6173 .nil))) (by decide +kernel)
private theorem p3654419 : Nat.Prime 3654419 :=
  certified_prime (a:=2) (f:=[(2, 1), (1827209, 1)]) (.cons p2 (.cons p1827209 .nil)) (by decide +kernel)
private theorem p9845004787 : Nat.Prime 9845004787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (449, 1), (3654419, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p3654419 .nil)))) (by decide +kernel)
private theorem p9845005777 : Nat.Prime 9845005777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (47, 1), (2089, 2)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2089 .nil)))) (by decide +kernel)
private theorem row24804 : Covered 24804 24805 :=
  one (certified_pair (j:=24804) (d:=495) p9845004787 p9845005777 (by decide +kernel))
private theorem p132169 : Nat.Prime 132169 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 1), (5507, 1)]) (.cons p2 (.cons p3 (.cons p5507 .nil))) (by decide +kernel)
private theorem p9845797487 : Nat.Prime 9845797487 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (313, 1), (132169, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p313 (.cons p132169 .nil))))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p492290033 : Nat.Prime 492290033 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (37, 1), (47, 1), (1361, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p47 (.cons p1361 .nil))))) (by decide +kernel)
private theorem p9845800661 : Nat.Prime 9845800661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (492290033, 1)]) (.cons p2 (.cons p5 (.cons p492290033 .nil))) (by decide +kernel)
private theorem row24805 : Covered 24805 24806 :=
  one (certified_pair (j:=24805) (d:=1587) p9845797487 p9845800661 (by decide +kernel))
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p405343 : Nat.Prime 405343 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (7, 1), (3217, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3217 .nil)))) (by decide +kernel)
private theorem p9846592157 : Nat.Prime 9846592157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (6073, 1), (405343, 1)]) (.cons p2 (.cons p6073 (.cons p405343 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p261169 : Nat.Prime 261169 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5441, 1)]) (.cons p2 (.cons p3 (.cons p5441 .nil))) (by decide +kernel)
private theorem p9846593639 : Nat.Prime 9846593639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (2693, 1), (261169, 1)]) (.cons p2 (.cons p7 (.cons p2693 (.cons p261169 .nil)))) (by decide +kernel)
private theorem row24806 : Covered 24806 24807 :=
  one (certified_pair (j:=24806) (d:=741) p9846592157 p9846593639 (by decide +kernel))
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9847386151 : Nat.Prime 9847386151 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (41, 1), (59, 1), (3877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p59 (.cons p3877 .nil))))))) (by decide +kernel)
private theorem p4771021 : Nat.Prime 4771021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (131, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p607 .nil))))) (by decide +kernel)
private theorem p820615613 : Nat.Prime 820615613 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (4771021, 1)]) (.cons p2 (.cons p43 (.cons p4771021 .nil))) (by decide +kernel)
private theorem p9847387357 : Nat.Prime 9847387357 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (820615613, 1)]) (.cons p2 (.cons p3 (.cons p820615613 .nil))) (by decide +kernel)
private theorem row24807 : Covered 24807 24808 :=
  one (certified_pair (j:=24807) (d:=603) p9847386151 p9847387357 (by decide +kernel))
private theorem p24473 : Nat.Prime 24473 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p40241 : Nat.Prime 40241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p9848179931 : Nat.Prime 9848179931 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (24473, 1), (40241, 1)]) (.cons p2 (.cons p5 (.cons p24473 (.cons p40241 .nil)))) (by decide +kernel)
private theorem p20864791 : Nat.Prime 20864791 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 4), (5, 1), (25759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p25759 .nil)))) (by decide +kernel)
private theorem p9848181353 : Nat.Prime 9848181353 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (59, 1), (20864791, 1)]) (.cons p2 (.cons p59 (.cons p20864791 .nil))) (by decide +kernel)
private theorem row24808 : Covered 24808 24809 :=
  one (certified_pair (j:=24808) (d:=711) p9848179931 p9848181353 (by decide +kernel))
private theorem p9643 : Nat.Prime 9643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p9848974481 : Nat.Prime 9848974481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (751, 1), (9643, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p751 (.cons p9643 .nil))))) (by decide +kernel)
private theorem p14683 : Nat.Prime 14683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p2447 .nil))) (by decide +kernel)
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p12899 : Nat.Prime 12899 :=
  certified_prime (a:=2) (f:=[(2, 1), (6449, 1)]) (.cons p2 (.cons p6449 .nil)) (by decide +kernel)
private theorem p25799 : Nat.Prime 25799 :=
  certified_prime (a:=7) (f:=[(2, 1), (12899, 1)]) (.cons p2 (.cons p12899 .nil)) (by decide +kernel)
private theorem p9848974643 : Nat.Prime 9848974643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (14683, 1), (25799, 1)]) (.cons p2 (.cons p13 (.cons p14683 (.cons p25799 .nil)))) (by decide +kernel)
private theorem row24809 : Covered 24809 24810 :=
  one (certified_pair (j:=24809) (d:=81) p9848974481 p9848974643 (by decide +kernel))
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p78307 : Nat.Prime 78307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p421 .nil)))) (by decide +kernel)
private theorem p9849767689 : Nat.Prime 9849767689 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (1747, 1), (78307, 1)]) (.cons p2 (.cons p3 (.cons p1747 (.cons p78307 .nil)))) (by decide +kernel)
private theorem p123803 : Nat.Prime 123803 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p239 .nil)))) (by decide +kernel)
private theorem p3714091 : Nat.Prime 3714091 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (123803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p123803 .nil)))) (by decide +kernel)
private theorem p1641628223 : Nat.Prime 1641628223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (3714091, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p3714091 .nil)))) (by decide +kernel)
private theorem p9849769339 : Nat.Prime 9849769339 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (1641628223, 1)]) (.cons p2 (.cons p3 (.cons p1641628223 .nil))) (by decide +kernel)
private theorem row24810 : Covered 24810 24811 :=
  one (certified_pair (j:=24810) (d:=825) p9849767689 p9849769339 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p11423 : Nat.Prime 11423 :=
  certified_prime (a:=5) (f:=[(2, 1), (5711, 1)]) (.cons p2 (.cons p5711 .nil)) (by decide +kernel)
private theorem p68539 : Nat.Prime 68539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11423, 1)]) (.cons p2 (.cons p3 (.cons p11423 .nil))) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p71861 : Nat.Prime 71861 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (3593, 1)]) (.cons p2 (.cons p5 (.cons p3593 .nil))) (by decide +kernel)
private theorem p9850562159 : Nat.Prime 9850562159 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (68539, 1), (71861, 1)]) (.cons p2 (.cons p68539 (.cons p71861 .nil))) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p1798861 : Nat.Prime 1798861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (4283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p4283 .nil))))) (by decide +kernel)
private theorem p9850562837 : Nat.Prime 9850562837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 2), (1798861, 1)]) (.cons p2 (.cons p37 (.cons p1798861 .nil))) (by decide +kernel)
private theorem row24811 : Covered 24811 24812 :=
  one (certified_pair (j:=24811) (d:=339) p9850562159 p9850562837 (by decide +kernel))
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p9851355989 : Nat.Prime 9851355989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 1), (83, 1), (227, 1), (1951, 1)]) (.cons p2 (.cons p67 (.cons p83 (.cons p227 (.cons p1951 .nil))))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p1558759 : Nat.Prime 1558759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (239, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p62350361 : Nat.Prime 62350361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1558759, 1)]) (.cons p2 (.cons p5 (.cons p1558759 .nil))) (by decide +kernel)
private theorem p9851357039 : Nat.Prime 9851357039 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (79, 1), (62350361, 1)]) (.cons p2 (.cons p79 (.cons p62350361 .nil))) (by decide +kernel)
private theorem row24812 : Covered 24812 24813 :=
  one (certified_pair (j:=24812) (d:=525) p9851355989 p9851357039 (by decide +kernel))
private theorem p428951 : Nat.Prime 428951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p373 .nil)))) (by decide +kernel)
private theorem p2573707 : Nat.Prime 2573707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (428951, 1)]) (.cons p2 (.cons p3 (.cons p428951 .nil))) (by decide +kernel)
private theorem p9852150397 : Nat.Prime 9852150397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (2573707, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p2573707 .nil))))) (by decide +kernel)
private theorem p36587 : Nat.Prime 36587 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1663, 1)]) (.cons p2 (.cons p11 (.cons p1663 .nil))) (by decide +kernel)
private theorem p2926961 : Nat.Prime 2926961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (36587, 1)]) (.cons p2 (.cons p5 (.cons p36587 .nil))) (by decide +kernel)
private theorem p9852150727 : Nat.Prime 9852150727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (2926961, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p2926961 .nil))))) (by decide +kernel)
private theorem row24813 : Covered 24813 24814 :=
  one (certified_pair (j:=24813) (d:=165) p9852150397 p9852150727 (by decide +kernel))
private theorem p9852944111 : Nat.Prime 9852944111 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (41, 1), (83, 1), (139, 1), (2083, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p83 (.cons p139 (.cons p2083 .nil)))))) (by decide +kernel)
private theorem p49409 : Nat.Prime 49409 :=
  certified_prime (a:=3) (f:=[(2, 8), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p351890899 : Nat.Prime 351890899 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (1187, 1), (49409, 1)]) (.cons p2 (.cons p3 (.cons p1187 (.cons p49409 .nil)))) (by decide +kernel)
private theorem p9852945173 : Nat.Prime 9852945173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (351890899, 1)]) (.cons p2 (.cons p7 (.cons p351890899 .nil))) (by decide +kernel)
private theorem row24814 : Covered 24814 24815 :=
  one (certified_pair (j:=24814) (d:=531) p9852944111 p9852945173 (by decide +kernel))
private theorem p7959401 : Nat.Prime 7959401 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 2), (17, 1), (2341, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2341 .nil)))) (by decide +kernel)
private theorem p9853738439 : Nat.Prime 9853738439 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (619, 1), (7959401, 1)]) (.cons p2 (.cons p619 (.cons p7959401 .nil))) (by decide +kernel)
private theorem p284527 : Nat.Prime 284527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p479 .nil)))) (by decide +kernel)
private theorem p2463434767 : Nat.Prime 2463434767 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 2), (13, 1), (37, 1), (284527, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p284527 .nil))))) (by decide +kernel)
private theorem p9853739069 : Nat.Prime 9853739069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2463434767, 1)]) (.cons p2 (.cons p2463434767 .nil)) (by decide +kernel)
private theorem row24815 : Covered 24815 24816 :=
  one (certified_pair (j:=24815) (d:=315) p9853738439 p9853739069 (by decide +kernel))
private theorem p11731 : Nat.Prime 11731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p9854532703 : Nat.Prime 9854532703 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 2), (7, 1), (59, 1), (113, 1), (11731, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p113 (.cons p11731 .nil)))))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p9854533093 : Nat.Prime 9854533093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (1723, 1), (6529, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1723 (.cons p6529 .nil))))) (by decide +kernel)
private theorem row24816 : Covered 24816 24817 :=
  one (certified_pair (j:=24816) (d:=195) p9854532703 p9854533093 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p20129 : Nat.Prime 20129 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p1972643 : Nat.Prime 1972643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (20129, 1)]) (.cons p2 (.cons p7 (.cons p20129 .nil))) (by decide +kernel)
private theorem p3945287 : Nat.Prime 3945287 :=
  certified_prime (a:=5) (f:=[(2, 1), (1972643, 1)]) (.cons p2 (.cons p1972643 .nil)) (by decide +kernel)
private theorem p9855326927 : Nat.Prime 9855326927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1249, 1), (3945287, 1)]) (.cons p2 (.cons p1249 (.cons p3945287 .nil))) (by decide +kernel)
private theorem p492766361 : Nat.Prime 492766361 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (2237, 1), (5507, 1)]) (.cons p2 (.cons p5 (.cons p2237 (.cons p5507 .nil)))) (by decide +kernel)
private theorem p9855327221 : Nat.Prime 9855327221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (492766361, 1)]) (.cons p2 (.cons p5 (.cons p492766361 .nil))) (by decide +kernel)
private theorem row24817 : Covered 24817 24818 :=
  one (certified_pair (j:=24817) (d:=147) p9855326927 p9855327221 (by decide +kernel))
private theorem p43207 : Nat.Prime 43207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p379 .nil)))) (by decide +kernel)
private theorem p172829 : Nat.Prime 172829 :=
  certified_prime (a:=2) (f:=[(2, 2), (43207, 1)]) (.cons p2 (.cons p43207 .nil)) (by decide +kernel)
private theorem p345659 : Nat.Prime 345659 :=
  certified_prime (a:=2) (f:=[(2, 1), (172829, 1)]) (.cons p2 (.cons p172829 .nil)) (by decide +kernel)
private theorem p9856120727 : Nat.Prime 9856120727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (53, 1), (269, 1), (345659, 1)]) (.cons p2 (.cons p53 (.cons p269 (.cons p345659 .nil)))) (by decide +kernel)
private theorem p6661 : Nat.Prime 6661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p33629 : Nat.Prime 33629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1201, 1)]) (.cons p2 (.cons p7 (.cons p1201 .nil))) (by decide +kernel)
private theorem p9856121837 : Nat.Prime 9856121837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (6661, 1), (33629, 1)]) (.cons p2 (.cons p11 (.cons p6661 (.cons p33629 .nil)))) (by decide +kernel)
private theorem row24818 : Covered 24818 24819 :=
  one (certified_pair (j:=24818) (d:=555) p9856120727 p9856121837 (by decide +kernel))
private theorem p2353609 : Nat.Prime 2353609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (97, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p337 .nil)))) (by decide +kernel)
private theorem p9856914493 : Nat.Prime 9856914493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (349, 1), (2353609, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p2353609 .nil)))) (by decide +kernel)
private theorem p9856916551 : Nat.Prime 9856916551 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (13, 2), (31, 1), (37, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p31 (.cons p37 (.cons p113 .nil))))))) (by decide +kernel)
private theorem row24819 : Covered 24819 24820 :=
  one (certified_pair (j:=24819) (d:=1029) p9856914493 p9856916551 (by decide +kernel))
private theorem p30133 : Nat.Prime 30133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 5), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p89615543 : Nat.Prime 89615543 :=
  certified_prime (a:=5) (f:=[(2, 1), (1487, 1), (30133, 1)]) (.cons p2 (.cons p1487 (.cons p30133 .nil))) (by decide +kernel)
private theorem p9857709731 : Nat.Prime 9857709731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (89615543, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89615543 .nil)))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p30013 : Nat.Prime 30013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p61 .nil)))) (by decide +kernel)
private theorem p308053433 : Nat.Prime 308053433 :=
  certified_prime (a:=3) (f:=[(2, 3), (1283, 1), (30013, 1)]) (.cons p2 (.cons p1283 (.cons p30013 .nil))) (by decide +kernel)
private theorem p9857709857 : Nat.Prime 9857709857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (308053433, 1)]) (.cons p2 (.cons p308053433 .nil)) (by decide +kernel)
private theorem row24820 : Covered 24820 24821 :=
  one (certified_pair (j:=24820) (d:=63) p9857709731 p9857709857 (by decide +kernel))
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p264601 : Nat.Prime 264601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9858504059 : Nat.Prime 9858504059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (1433, 1), (264601, 1)]) (.cons p2 (.cons p13 (.cons p1433 (.cons p264601 .nil)))) (by decide +kernel)
private theorem p9858504137 : Nat.Prime 9858504137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 2), (17, 1), (53, 1), (8093, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p53 (.cons p8093 .nil))))) (by decide +kernel)
private theorem row24821 : Covered 24821 24822 :=
  one (certified_pair (j:=24821) (d:=39) p9858504059 p9858504137 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p9629 : Nat.Prime 9629 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (83, 1)]) (.cons p2 (.cons p29 (.cons p83 .nil))) (by decide +kernel)
private theorem p19259 : Nat.Prime 19259 :=
  certified_prime (a:=2) (f:=[(2, 1), (9629, 1)]) (.cons p2 (.cons p9629 .nil)) (by decide +kernel)
private theorem p9859298389 : Nat.Prime 9859298389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (1153, 1), (19259, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1153 (.cons p19259 .nil))))) (by decide +kernel)
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p12757 : Nat.Prime 12757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p9859298479 : Nat.Prime 9859298479 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (17, 1), (7577, 1), (12757, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7577 (.cons p12757 .nil))))) (by decide +kernel)
private theorem row24822 : Covered 24822 24823 :=
  one (certified_pair (j:=24822) (d:=45) p9859298389 p9859298479 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p704292293 : Nat.Prime 704292293 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (397, 1), (1753, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p397 (.cons p1753 .nil))))) (by decide +kernel)
private theorem p9860092103 : Nat.Prime 9860092103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (704292293, 1)]) (.cons p2 (.cons p7 (.cons p704292293 .nil))) (by decide +kernel)
private theorem p9860093501 : Nat.Prime 9860093501 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (5, 3), (17, 1), (43, 1), (53, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p53 (.cons p509 .nil)))))) (by decide +kernel)
private theorem row24823 : Covered 24823 24824 :=
  one (certified_pair (j:=24823) (d:=699) p9860092103 p9860093501 (by decide +kernel))
private theorem p65183 : Nat.Prime 65183 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4041347 : Nat.Prime 4041347 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (65183, 1)]) (.cons p2 (.cons p31 (.cons p65183 .nil))) (by decide +kernel)
private theorem p4930443341 : Nat.Prime 4930443341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (4041347, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p4041347 .nil)))) (by decide +kernel)
private theorem p9860886683 : Nat.Prime 9860886683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4930443341, 1)]) (.cons p2 (.cons p4930443341 .nil)) (by decide +kernel)
private theorem p733697 : Nat.Prime 733697 :=
  certified_prime (a:=3) (f:=[(2, 9), (1433, 1)]) (.cons p2 (.cons p1433 .nil)) (by decide +kernel)
private theorem p246522193 : Nat.Prime 246522193 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (733697, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p733697 .nil)))) (by decide +kernel)
private theorem p9860887721 : Nat.Prime 9860887721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (246522193, 1)]) (.cons p2 (.cons p5 (.cons p246522193 .nil))) (by decide +kernel)
private theorem row24824 : Covered 24824 24825 :=
  one (certified_pair (j:=24824) (d:=519) p9860886683 p9860887721 (by decide +kernel))
private theorem p9861680791 : Nat.Prime 9861680791 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (17, 1), (23, 1), (21557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p23 (.cons p21557 .nil))))))) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p17827 : Nat.Prime 17827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p46099 : Nat.Prime 46099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p197 .nil)))) (by decide +kernel)
private theorem p9861682477 : Nat.Prime 9861682477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17827, 1), (46099, 1)]) (.cons p2 (.cons p3 (.cons p17827 (.cons p46099 .nil)))) (by decide +kernel)
private theorem row24825 : Covered 24825 24826 :=
  one (certified_pair (j:=24825) (d:=843) p9861680791 p9861682477 (by decide +kernel))
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p293177 : Nat.Prime 293177 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (2819, 1)]) (.cons p2 (.cons p13 (.cons p2819 .nil))) (by decide +kernel)
private theorem p5863541 : Nat.Prime 5863541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (293177, 1)]) (.cons p2 (.cons p5 (.cons p293177 .nil))) (by decide +kernel)
private theorem p9862475963 : Nat.Prime 9862475963 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 2), (5863541, 1)]) (.cons p2 (.cons p29 (.cons p5863541 .nil))) (by decide +kernel)
private theorem p223781 : Nat.Prime 223781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p167 .nil)))) (by decide +kernel)
private theorem p9862476233 : Nat.Prime 9862476233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (787, 1), (223781, 1)]) (.cons p2 (.cons p7 (.cons p787 (.cons p223781 .nil)))) (by decide +kernel)
private theorem row24826 : Covered 24826 24827 :=
  one (certified_pair (j:=24826) (d:=135) p9862475963 p9862476233 (by decide +kernel))
private theorem p15139 : Nat.Prime 15139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p9863270447 : Nat.Prime 9863270447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (47, 1), (239, 1), (15139, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p239 (.cons p15139 .nil))))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p559777 : Nat.Prime 559777 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9863270741 : Nat.Prime 9863270741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (881, 1), (559777, 1)]) (.cons p2 (.cons p5 (.cons p881 (.cons p559777 .nil)))) (by decide +kernel)
private theorem row24827 : Covered 24827 24828 :=
  one (certified_pair (j:=24827) (d:=147) p9863270447 p9863270741 (by decide +kernel))
private theorem p70619 : Nat.Prime 70619 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (31, 1), (67, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3389713 : Nat.Prime 3389713 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (70619, 1)]) (.cons p2 (.cons p3 (.cons p70619 .nil))) (by decide +kernel)
private theorem p9864064831 : Nat.Prime 9864064831 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (97, 1), (3389713, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p3389713 .nil))))) (by decide +kernel)
private theorem p9864065413 : Nat.Prime 9864065413 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 3), (97, 1), (241, 1), (3907, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p241 (.cons p3907 .nil))))) (by decide +kernel)
private theorem row24828 : Covered 24828 24829 :=
  one (certified_pair (j:=24828) (d:=291) p9864064831 p9864065413 (by decide +kernel))
private theorem p16493 : Nat.Prime 16493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p149531 : Nat.Prime 149531 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p787 .nil)))) (by decide +kernel)
private theorem p9864859133 : Nat.Prime 9864859133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (16493, 1), (149531, 1)]) (.cons p2 (.cons p16493 (.cons p149531 .nil))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9864860231 : Nat.Prime 9864860231 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (97, 1), (241, 1), (2221, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p97 (.cons p241 (.cons p2221 .nil)))))) (by decide +kernel)
private theorem row24829 : Covered 24829 24830 :=
  one (certified_pair (j:=24829) (d:=549) p9864859133 p9864860231 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p284149 : Nat.Prime 284149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (877, 1)]) (.cons p2 (.cons p3 (.cons p877 .nil))) (by decide +kernel)
private theorem p246641333 : Nat.Prime 246641333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (284149, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p284149 .nil)))) (by decide +kernel)
private theorem p493282667 : Nat.Prime 493282667 :=
  certified_prime (a:=2) (f:=[(2, 1), (246641333, 1)]) (.cons p2 (.cons p246641333 .nil)) (by decide +kernel)
private theorem p9865653341 : Nat.Prime 9865653341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (493282667, 1)]) (.cons p2 (.cons p5 (.cons p493282667 .nil))) (by decide +kernel)
private theorem p9865655207 : Nat.Prime 9865655207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (43, 1), (2141, 1), (4871, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p2141 (.cons p4871 .nil))))) (by decide +kernel)
private theorem row24830 : Covered 24830 24831 :=
  one (certified_pair (j:=24830) (d:=933) p9865653341 p9865655207 (by decide +kernel))
private theorem p2335807 : Nat.Prime 2335807 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (47, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p251 .nil))))) (by decide +kernel)
private theorem p9866448769 : Nat.Prime 9866448769 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 7), (3, 1), (11, 1), (2335807, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2335807 .nil)))) (by decide +kernel)
private theorem p9866449027 : Nat.Prime 9866449027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (61, 1), (449, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p449 (.cons p953 .nil)))))) (by decide +kernel)
private theorem row24831 : Covered 24831 24832 :=
  one (certified_pair (j:=24831) (d:=129) p9866448769 p9866449027 (by decide +kernel))
private theorem p21019 : Nat.Prime 21019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p113 .nil)))) (by decide +kernel)
private theorem p117361 : Nat.Prime 117361 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p9867243437 : Nat.Prime 9867243437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (21019, 1), (117361, 1)]) (.cons p2 (.cons p21019 (.cons p117361 .nil))) (by decide +kernel)
private theorem p16363 : Nat.Prime 16363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p359987 : Nat.Prime 359987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (16363, 1)]) (.cons p2 (.cons p11 (.cons p16363 .nil))) (by decide +kernel)
private theorem p9867243671 : Nat.Prime 9867243671 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (2741, 1), (359987, 1)]) (.cons p2 (.cons p5 (.cons p2741 (.cons p359987 .nil)))) (by decide +kernel)
private theorem row24832 : Covered 24832 24833 :=
  one (certified_pair (j:=24832) (d:=117) p9867243437 p9867243671 (by decide +kernel))
private theorem p2651273 : Nat.Prime 2651273 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (37, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p53 .nil)))) (by decide +kernel)
private theorem p9868038107 : Nat.Prime 9868038107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1861, 1), (2651273, 1)]) (.cons p2 (.cons p1861 (.cons p2651273 .nil))) (by decide +kernel)
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p2481901 : Nat.Prime 2481901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (8273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8273 .nil)))) (by decide +kernel)
private theorem p9868038377 : Nat.Prime 9868038377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (71, 1), (2481901, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p2481901 .nil)))) (by decide +kernel)
private theorem row24833 : Covered 24833 24834 :=
  one (certified_pair (j:=24833) (d:=135) p9868038107 p9868038377 (by decide +kernel))
private theorem p25841 : Nat.Prime 25841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9868832947 : Nat.Prime 9868832947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (433, 1), (25841, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p433 (.cons p25841 .nil))))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p205600687 : Nat.Prime 205600687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (487, 1), (4139, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p487 (.cons p4139 .nil))))) (by decide +kernel)
private theorem p9868832977 : Nat.Prime 9868832977 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (205600687, 1)]) (.cons p2 (.cons p3 (.cons p205600687 .nil))) (by decide +kernel)
private theorem row24834 : Covered 24834 24835 :=
  one (certified_pair (j:=24834) (d:=15) p9868832947 p9868832977 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p90127 : Nat.Prime 90127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1669, 1)]) (.cons p2 (.cons p3 (.cons p1669 .nil))) (by decide +kernel)
private theorem p4934813759 : Nat.Prime 4934813759 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (3911, 1), (90127, 1)]) (.cons p2 (.cons p7 (.cons p3911 (.cons p90127 .nil)))) (by decide +kernel)
private theorem p9869627519 : Nat.Prime 9869627519 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (4934813759, 1)]) (.cons p2 (.cons p4934813759 .nil)) (by decide +kernel)
private theorem p150571 : Nat.Prime 150571 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p239 .nil))))) (by decide +kernel)
private theorem p9869627909 : Nat.Prime 9869627909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (2341, 1), (150571, 1)]) (.cons p2 (.cons p7 (.cons p2341 (.cons p150571 .nil)))) (by decide +kernel)
private theorem row24835 : Covered 24835 24836 :=
  one (certified_pair (j:=24835) (d:=195) p9869627519 p9869627909 (by decide +kernel))
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p551543 : Nat.Prime 551543 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (2843, 1)]) (.cons p2 (.cons p97 (.cons p2843 .nil))) (by decide +kernel)
private theorem p1103087 : Nat.Prime 1103087 :=
  certified_prime (a:=5) (f:=[(2, 1), (551543, 1)]) (.cons p2 (.cons p551543 .nil)) (by decide +kernel)
private theorem p9870422477 : Nat.Prime 9870422477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2237, 1), (1103087, 1)]) (.cons p2 (.cons p2237 (.cons p1103087 .nil))) (by decide +kernel)
private theorem p19403 : Nat.Prime 19403 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (109, 1)]) (.cons p2 (.cons p89 (.cons p109 .nil))) (by decide +kernel)
private theorem p9870422519 : Nat.Prime 9870422519 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (19, 1), (1217, 1), (19403, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1217 (.cons p19403 .nil))))) (by decide +kernel)
private theorem row24836 : Covered 24836 24837 :=
  one (certified_pair (j:=24836) (d:=21) p9870422477 p9870422519 (by decide +kernel))
private theorem p9001 : Nat.Prime 9001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p63277031 : Nat.Prime 63277031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (37, 1), (9001, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p37 (.cons p9001 .nil))))) (by decide +kernel)
private theorem p9871216837 : Nat.Prime 9871216837 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (63277031, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p63277031 .nil)))) (by decide +kernel)
private theorem p74731 : Nat.Prime 74731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p53 .nil))))) (by decide +kernel)
private theorem p9871217791 : Nat.Prime 9871217791 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (37, 1), (74731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p37 (.cons p74731 .nil))))))) (by decide +kernel)
private theorem row24837 : Covered 24837 24838 :=
  one (certified_pair (j:=24837) (d:=477) p9871216837 p9871217791 (by decide +kernel))
private theorem p9872012063 : Nat.Prime 9872012063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (41, 2), (79, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p41 (.cons p79 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p353329 : Nat.Prime 353329 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 1), (17, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p433 .nil)))) (by decide +kernel)
private theorem p9872012261 : Nat.Prime 9872012261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (127, 1), (353329, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p127 (.cons p353329 .nil))))) (by decide +kernel)
private theorem row24838 : Covered 24838 24839 :=
  one (certified_pair (j:=24838) (d:=99) p9872012063 p9872012261 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p197456117 : Nat.Prime 197456117 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (109, 1), (3167, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p109 (.cons p3167 .nil))))) (by decide +kernel)
private theorem p9872805851 : Nat.Prime 9872805851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (197456117, 1)]) (.cons p2 (.cons p5 (.cons p197456117 .nil))) (by decide +kernel)
private theorem p7213 : Nat.Prime 7213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p176300147 : Nat.Prime 176300147 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (101, 1), (7213, 1)]) (.cons p2 (.cons p11 (.cons p101 (.cons p7213 .nil)))) (by decide +kernel)
private theorem p9872808233 : Nat.Prime 9872808233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (176300147, 1)]) (.cons p2 (.cons p7 (.cons p176300147 .nil))) (by decide +kernel)
private theorem row24839 : Covered 24839 24840 :=
  one (certified_pair (j:=24839) (d:=1191) p9872805851 p9872808233 (by decide +kernel))
private theorem p563561 : Nat.Prime 563561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (73, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p193 .nil)))) (by decide +kernel)
private theorem p1127123 : Nat.Prime 1127123 :=
  certified_prime (a:=2) (f:=[(2, 1), (563561, 1)]) (.cons p2 (.cons p563561 .nil)) (by decide +kernel)
private theorem p2254247 : Nat.Prime 2254247 :=
  certified_prime (a:=5) (f:=[(2, 1), (1127123, 1)]) (.cons p2 (.cons p1127123 .nil)) (by decide +kernel)
private theorem p9873601861 : Nat.Prime 9873601861 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (73, 1), (2254247, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p2254247 .nil))))) (by decide +kernel)
private theorem p56093 : Nat.Prime 56093 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (379, 1)]) (.cons p2 (.cons p37 (.cons p379 .nil))) (by decide +kernel)
private theorem p9873602047 : Nat.Prime 9873602047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (127, 1), (56093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p127 (.cons p56093 .nil)))))) (by decide +kernel)
private theorem row24840 : Covered 24840 24841 :=
  one (certified_pair (j:=24840) (d:=93) p9873601861 p9873602047 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p11428699 : Nat.Prime 11428699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (761, 1), (2503, 1)]) (.cons p2 (.cons p3 (.cons p761 (.cons p2503 .nil)))) (by decide +kernel)
private theorem p617149747 : Nat.Prime 617149747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11428699, 1)]) (.cons p2 (.cons p3 (.cons p11428699 .nil))) (by decide +kernel)
private theorem p9874395953 : Nat.Prime 9874395953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (617149747, 1)]) (.cons p2 (.cons p617149747 .nil)) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1950691 : Nat.Prime 1950691 :=
  certified_prime (a:=28) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (1327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1327 .nil))))) (by decide +kernel)
private theorem p9874397843 : Nat.Prime 9874397843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2531, 1), (1950691, 1)]) (.cons p2 (.cons p2531 (.cons p1950691 .nil))) (by decide +kernel)
private theorem row24841 : Covered 24841 24842 :=
  one (certified_pair (j:=24841) (d:=945) p9874395953 p9874397843 (by decide +kernel))
private theorem p53951 : Nat.Prime 53951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (13, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p23738441 : Nat.Prime 23738441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (53951, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53951 .nil)))) (by decide +kernel)
private theorem p9875191457 : Nat.Prime 9875191457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (13, 1), (23738441, 1)]) (.cons p2 (.cons p13 (.cons p23738441 .nil))) (by decide +kernel)
private theorem p2654621 : Nat.Prime 2654621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (331, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p331 (.cons p401 .nil)))) (by decide +kernel)
private theorem p5309243 : Nat.Prime 5309243 :=
  certified_prime (a:=2) (f:=[(2, 1), (2654621, 1)]) (.cons p2 (.cons p2654621 .nil)) (by decide +kernel)
private theorem p31855459 : Nat.Prime 31855459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5309243, 1)]) (.cons p2 (.cons p3 (.cons p5309243 .nil))) (by decide +kernel)
private theorem p9875192291 : Nat.Prime 9875192291 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (31855459, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p31855459 .nil)))) (by decide +kernel)
private theorem row24842 : Covered 24842 24843 :=
  one (certified_pair (j:=24842) (d:=417) p9875191457 p9875192291 (by decide +kernel))
private theorem p7121 : Nat.Prime 7121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p9875986723 : Nat.Prime 9875986723 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 4), (7, 1), (1223, 1), (7121, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1223 (.cons p7121 .nil))))) (by decide +kernel)
private theorem p20574973 : Nat.Prime 20574973 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 4), (11, 1), (23, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p251 .nil))))) (by decide +kernel)
private theorem p9875987041 : Nat.Prime 9875987041 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (20574973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20574973 .nil)))) (by decide +kernel)
private theorem row24843 : Covered 24843 24844 :=
  one (certified_pair (j:=24843) (d:=159) p9875986723 p9875987041 (by decide +kernel))
private theorem p20173 : Nat.Prime 20173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 2)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p122401 : Nat.Prime 122401 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9876781493 : Nat.Prime 9876781493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (20173, 1), (122401, 1)]) (.cons p2 (.cons p20173 (.cons p122401 .nil))) (by decide +kernel)
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p9876782351 : Nat.Prime 9876782351 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (19, 1), (2741, 1), (3793, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2741 (.cons p3793 .nil))))) (by decide +kernel)
private theorem row24844 : Covered 24844 24845 :=
  one (certified_pair (j:=24844) (d:=429) p9876781493 p9876782351 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p32411 : Nat.Prime 32411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p9877576361 : Nat.Prime 9877576361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (401, 1), (32411, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p401 (.cons p32411 .nil))))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p45557 : Nat.Prime 45557 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (1627, 1)]) (.cons p2 (.cons p7 (.cons p1627 .nil))) (by decide +kernel)
private theorem p9877577627 : Nat.Prime 9877577627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (911, 1), (45557, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p911 (.cons p45557 .nil))))) (by decide +kernel)
private theorem row24845 : Covered 24845 24846 :=
  one (certified_pair (j:=24845) (d:=633) p9877576361 p9877577627 (by decide +kernel))
private theorem p385663 : Nat.Prime 385663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p199 .nil))))) (by decide +kernel)
private theorem p9878372083 : Nat.Prime 9878372083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (1423, 1), (385663, 1)]) (.cons p2 (.cons p3 (.cons p1423 (.cons p385663 .nil)))) (by decide +kernel)
private theorem p683719 : Nat.Prime 683719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (73, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p223 .nil))))) (by decide +kernel)
private theorem p9878372113 : Nat.Prime 9878372113 :=
  certified_prime_with_fuel (fuel:=34) (a:=35) (f:=[(2, 4), (3, 1), (7, 1), (43, 1), (683719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p683719 .nil))))) (by decide +kernel)
private theorem row24846 : Covered 24846 24847 :=
  one (certified_pair (j:=24846) (d:=15) p9878372083 p9878372113 (by decide +kernel))
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p38321 : Nat.Prime 38321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (479, 1)]) (.cons p2 (.cons p5 (.cons p479 .nil))) (by decide +kernel)
private theorem p766421 : Nat.Prime 766421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (38321, 1)]) (.cons p2 (.cons p5 (.cons p38321 .nil))) (by decide +kernel)
private theorem p9879166691 : Nat.Prime 9879166691 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (1289, 1), (766421, 1)]) (.cons p2 (.cons p5 (.cons p1289 (.cons p766421 .nil)))) (by decide +kernel)
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p9879167777 : Nat.Prime 9879167777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (53, 1), (1069, 1), (5449, 1)]) (.cons p2 (.cons p53 (.cons p1069 (.cons p5449 .nil)))) (by decide +kernel)
private theorem row24847 : Covered 24847 24848 :=
  one (certified_pair (j:=24847) (d:=543) p9879166691 p9879167777 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p18379 : Nat.Prime 18379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p9879962273 : Nat.Prime 9879962273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (107, 1), (157, 1), (18379, 1)]) (.cons p2 (.cons p107 (.cons p157 (.cons p18379 .nil)))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p71387 : Nat.Prime 71387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (5099, 1)]) (.cons p2 (.cons p7 (.cons p5099 .nil))) (by decide +kernel)
private theorem p5710961 : Nat.Prime 5710961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (71387, 1)]) (.cons p2 (.cons p5 (.cons p71387 .nil))) (by decide +kernel)
private theorem p9879962531 : Nat.Prime 9879962531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (173, 1), (5710961, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p5710961 .nil)))) (by decide +kernel)
private theorem row24848 : Covered 24848 24849 :=
  one (certified_pair (j:=24848) (d:=129) p9879962273 p9879962531 (by decide +kernel))
private theorem p5399321 : Nat.Prime 5399321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (347, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p389 .nil)))) (by decide +kernel)
private theorem p9880757431 : Nat.Prime 9880757431 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (5399321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p5399321 .nil))))) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9880757773 : Nat.Prime 9880757773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (41, 1), (337, 1), (2591, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p337 (.cons p2591 .nil)))))) (by decide +kernel)
private theorem row24849 : Covered 24849 24850 :=
  one (certified_pair (j:=24849) (d:=171) p9880757431 p9880757773 (by decide +kernel))
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p9881551619 : Nat.Prime 9881551619 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (43, 1), (137, 1), (347, 1), (2417, 1)]) (.cons p2 (.cons p43 (.cons p137 (.cons p347 (.cons p2417 .nil))))) (by decide +kernel)
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p9881554049 : Nat.Prime 9881554049 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (19, 1), (31, 1), (53, 1), (2473, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p53 (.cons p2473 .nil))))) (by decide +kernel)
private theorem row24850 : Covered 24850 24851 :=
  one (certified_pair (j:=24850) (d:=1215) p9881551619 p9881554049 (by decide +kernel))
private theorem p30859 : Nat.Prime 30859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p139 .nil)))) (by decide +kernel)
private theorem p9882347879 : Nat.Prime 9882347879 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (13, 1), (109, 1), (113, 1), (30859, 1)]) (.cons p2 (.cons p13 (.cons p109 (.cons p113 (.cons p30859 .nil))))) (by decide +kernel)
private theorem p5627761 : Nat.Prime 5627761 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (131, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p179 .nil))))) (by decide +kernel)
private theorem p9882348317 : Nat.Prime 9882348317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (439, 1), (5627761, 1)]) (.cons p2 (.cons p439 (.cons p5627761 .nil))) (by decide +kernel)
private theorem row24851 : Covered 24851 24852 :=
  one (certified_pair (j:=24851) (d:=219) p9882347879 p9882348317 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p9883142791 : Nat.Prime 9883142791 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (43, 1), (97, 1), (4157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p43 (.cons p97 (.cons p4157 .nil))))))) (by decide +kernel)
private theorem p70901 : Nat.Prime 70901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (709, 1)]) (.cons p2 (.cons p5 (.cons p709 .nil))) (by decide +kernel)
private theorem p141803 : Nat.Prime 141803 :=
  certified_prime (a:=2) (f:=[(2, 1), (70901, 1)]) (.cons p2 (.cons p70901 .nil)) (by decide +kernel)
private theorem p283607 : Nat.Prime 283607 :=
  certified_prime (a:=5) (f:=[(2, 1), (141803, 1)]) (.cons p2 (.cons p141803 .nil)) (by decide +kernel)
private theorem p1701643 : Nat.Prime 1701643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (283607, 1)]) (.cons p2 (.cons p3 (.cons p283607 .nil))) (by decide +kernel)
private theorem p6806573 : Nat.Prime 6806573 :=
  certified_prime (a:=2) (f:=[(2, 2), (1701643, 1)]) (.cons p2 (.cons p1701643 .nil)) (by decide +kernel)
private theorem p9883143997 : Nat.Prime 9883143997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (6806573, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6806573 .nil)))) (by decide +kernel)
private theorem row24852 : Covered 24852 24853 :=
  one (certified_pair (j:=24852) (d:=603) p9883142791 p9883143997 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11257 : Nat.Prime 11257 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p9883938683 : Nat.Prime 9883938683 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (443, 1), (991, 1), (11257, 1)]) (.cons p2 (.cons p443 (.cons p991 (.cons p11257 .nil)))) (by decide +kernel)
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p9883938761 : Nat.Prime 9883938761 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (1789, 1), (3733, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1789 (.cons p3733 .nil))))) (by decide +kernel)
private theorem row24853 : Covered 24853 24854 :=
  one (certified_pair (j:=24853) (d:=39) p9883938683 p9883938761 (by decide +kernel))
private theorem p524389 : Nat.Prime 524389 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (89, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p491 .nil)))) (by decide +kernel)
private theorem p9884732651 : Nat.Prime 9884732651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (29, 1), (524389, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p524389 .nil))))) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p6469 : Nat.Prime 6469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1235591939 : Nat.Prime 1235591939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (1949, 1), (6469, 1)]) (.cons p2 (.cons p7 (.cons p1949 (.cons p6469 .nil)))) (by decide +kernel)
private theorem p9884735513 : Nat.Prime 9884735513 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1235591939, 1)]) (.cons p2 (.cons p1235591939 .nil)) (by decide +kernel)
private theorem row24854 : Covered 24854 24855 :=
  one (certified_pair (j:=24854) (d:=1431) p9884732651 p9884735513 (by decide +kernel))
private theorem p28901 : Nat.Prime 28901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 2)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p58842437 : Nat.Prime 58842437 :=
  certified_prime (a:=2) (f:=[(2, 2), (509, 1), (28901, 1)]) (.cons p2 (.cons p509 (.cons p28901 .nil))) (by decide +kernel)
private theorem p9885529417 : Nat.Prime 9885529417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (58842437, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p58842437 .nil)))) (by decide +kernel)
private theorem p271879 : Nat.Prime 271879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (113, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p401 .nil)))) (by decide +kernel)
private theorem p1087517 : Nat.Prime 1087517 :=
  certified_prime (a:=2) (f:=[(2, 2), (271879, 1)]) (.cons p2 (.cons p271879 .nil)) (by decide +kernel)
private theorem p9885529531 : Nat.Prime 9885529531 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (101, 1), (1087517, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p1087517 .nil))))) (by decide +kernel)
private theorem row24855 : Covered 24855 24856 :=
  one (certified_pair (j:=24855) (d:=57) p9885529417 p9885529531 (by decide +kernel))
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p777349 : Nat.Prime 777349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (13, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p151 .nil))))) (by decide +kernel)
private theorem p9886324583 : Nat.Prime 9886324583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6359, 1), (777349, 1)]) (.cons p2 (.cons p6359 (.cons p777349 .nil))) (by decide +kernel)
private theorem p26573 : Nat.Prime 26573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9886325213 : Nat.Prime 9886325213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (281, 1), (331, 1), (26573, 1)]) (.cons p2 (.cons p281 (.cons p331 (.cons p26573 .nil)))) (by decide +kernel)
private theorem row24856 : Covered 24856 24857 :=
  one (certified_pair (j:=24856) (d:=315) p9886324583 p9886325213 (by decide +kernel))
private theorem p8612473 : Nat.Prime 8612473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (17, 1), (19, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p19 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p706222787 : Nat.Prime 706222787 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (8612473, 1)]) (.cons p2 (.cons p41 (.cons p8612473 .nil))) (by decide +kernel)
private theorem p9887119019 : Nat.Prime 9887119019 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (706222787, 1)]) (.cons p2 (.cons p7 (.cons p706222787 .nil))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p29347 : Nat.Prime 29347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9887121689 : Nat.Prime 9887121689 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (1831, 1), (29347, 1)]) (.cons p2 (.cons p23 (.cons p1831 (.cons p29347 .nil)))) (by decide +kernel)
private theorem row24857 : Covered 24857 24858 :=
  one (certified_pair (j:=24857) (d:=1335) p9887119019 p9887121689 (by decide +kernel))
private theorem p144307 : Nat.Prime 144307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (8017, 1)]) (.cons p2 (.cons p3 (.cons p8017 .nil))) (by decide +kernel)
private theorem p9887915641 : Nat.Prime 9887915641 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (571, 1), (144307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p571 (.cons p144307 .nil))))) (by decide +kernel)
private theorem p11827 : Nat.Prime 11827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p46447 : Nat.Prime 46447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7741, 1)]) (.cons p2 (.cons p3 (.cons p7741 .nil))) (by decide +kernel)
private theorem p9887916043 : Nat.Prime 9887916043 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11827, 1), (46447, 1)]) (.cons p2 (.cons p3 (.cons p11827 (.cons p46447 .nil)))) (by decide +kernel)
private theorem row24858 : Covered 24858 24859 :=
  one (certified_pair (j:=24858) (d:=201) p9887915641 p9887916043 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p2472177709 : Nat.Prime 2472177709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (13, 1), (31, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p31 (.cons p2213 .nil))))))) (by decide +kernel)
private theorem p9888710837 : Nat.Prime 9888710837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2472177709, 1)]) (.cons p2 (.cons p2472177709 .nil)) (by decide +kernel)
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p20477 : Nat.Prime 20477 :=
  certified_prime (a:=2) (f:=[(2, 2), (5119, 1)]) (.cons p2 (.cons p5119 .nil)) (by decide +kernel)
private theorem p9888711887 : Nat.Prime 9888711887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31, 1), (7789, 1), (20477, 1)]) (.cons p2 (.cons p31 (.cons p7789 (.cons p20477 .nil)))) (by decide +kernel)
private theorem row24859 : Covered 24859 24860 :=
  one (certified_pair (j:=24859) (d:=525) p9888710837 p9888711887 (by decide +kernel))
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p638857 : Nat.Prime 638857 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (19, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p467 .nil)))) (by decide +kernel)
private theorem p22998853 : Nat.Prime 22998853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (638857, 1)]) (.cons p2 (.cons p3 (.cons p638857 .nil))) (by decide +kernel)
private theorem p9889506791 : Nat.Prime 9889506791 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (43, 1), (22998853, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p22998853 .nil)))) (by decide +kernel)
private theorem p161773 : Nat.Prime 161773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p61 .nil))))) (by decide +kernel)
private theorem p9889507037 : Nat.Prime 9889507037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (31, 1), (161773, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p31 (.cons p161773 .nil))))) (by decide +kernel)
private theorem row24860 : Covered 24860 24861 :=
  one (certified_pair (j:=24860) (d:=123) p9889506791 p9889507037 (by decide +kernel))
private theorem p11497 : Nat.Prime 11497 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p45989 : Nat.Prime 45989 :=
  certified_prime (a:=2) (f:=[(2, 2), (11497, 1)]) (.cons p2 (.cons p11497 .nil)) (by decide +kernel)
private theorem p9890302363 : Nat.Prime 9890302363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (491, 1), (45989, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p491 (.cons p45989 .nil))))) (by decide +kernel)
private theorem p997811 : Nat.Prime 997811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (47, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 (.cons p193 .nil))))) (by decide +kernel)
private theorem p9890302633 : Nat.Prime 9890302633 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (59, 1), (997811, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p997811 .nil))))) (by decide +kernel)
private theorem row24861 : Covered 24861 24862 :=
  one (certified_pair (j:=24861) (d:=135) p9890302363 p9890302633 (by decide +kernel))
private theorem p272933 : Nat.Prime 272933 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (6203, 1)]) (.cons p2 (.cons p11 (.cons p6203 .nil))) (by decide +kernel)
private theorem p1637599 : Nat.Prime 1637599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (272933, 1)]) (.cons p2 (.cons p3 (.cons p272933 .nil))) (by decide +kernel)
private theorem p9891097961 : Nat.Prime 9891097961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (151, 1), (1637599, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p1637599 .nil)))) (by decide +kernel)
private theorem p9891098267 : Nat.Prime 9891098267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (31, 2), (101, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p31 (.cons p101 (.cons p251 .nil)))))) (by decide +kernel)
private theorem row24862 : Covered 24862 24863 :=
  one (certified_pair (j:=24862) (d:=153) p9891097961 p9891098267 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p42703 : Nat.Prime 42703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p647 .nil)))) (by decide +kernel)
private theorem p706563839 : Nat.Prime 706563839 :=
  certified_prime (a:=7) (f:=[(2, 1), (8273, 1), (42703, 1)]) (.cons p2 (.cons p8273 (.cons p42703 .nil))) (by decide +kernel)
private theorem p9891893747 : Nat.Prime 9891893747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (706563839, 1)]) (.cons p2 (.cons p7 (.cons p706563839 .nil))) (by decide +kernel)
private theorem p125201 : Nat.Prime 125201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (313, 1)]) (.cons p2 (.cons p5 (.cons p313 .nil))) (by decide +kernel)
private theorem p751207 : Nat.Prime 751207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (125201, 1)]) (.cons p2 (.cons p3 (.cons p125201 .nil))) (by decide +kernel)
private theorem p9891893777 : Nat.Prime 9891893777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (823, 1), (751207, 1)]) (.cons p2 (.cons p823 (.cons p751207 .nil))) (by decide +kernel)
private theorem row24863 : Covered 24863 24864 :=
  one (certified_pair (j:=24863) (d:=15) p9891893747 p9891893777 (by decide +kernel))
private theorem p56081 : Nat.Prime 56081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p701 .nil))) (by decide +kernel)
private theorem p23554021 : Nat.Prime 23554021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (56081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p56081 .nil))))) (by decide +kernel)
private theorem p235540211 : Nat.Prime 235540211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (23554021, 1)]) (.cons p2 (.cons p5 (.cons p23554021 .nil))) (by decide +kernel)
private theorem p9892688863 : Nat.Prime 9892688863 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (235540211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p235540211 .nil)))) (by decide +kernel)
private theorem p23131 : Nat.Prime 23131 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 .nil)))) (by decide +kernel)
private theorem p416359 : Nat.Prime 416359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23131, 1)]) (.cons p2 (.cons p3 (.cons p23131 .nil))) (by decide +kernel)
private theorem p54959389 : Nat.Prime 54959389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (416359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p416359 .nil)))) (by decide +kernel)
private theorem p9892690021 : Nat.Prime 9892690021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (54959389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p54959389 .nil)))) (by decide +kernel)
private theorem row24864 : Covered 24864 24865 :=
  one (certified_pair (j:=24864) (d:=579) p9892688863 p9892690021 (by decide +kernel))
private theorem p989348497 : Nat.Prime 989348497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (23, 2), (47, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 (.cons p829 .nil))))) (by decide +kernel)
private theorem p9893484971 : Nat.Prime 9893484971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (989348497, 1)]) (.cons p2 (.cons p5 (.cons p989348497 .nil))) (by decide +kernel)
private theorem p536989 : Nat.Prime 536989 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (73, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p613 .nil)))) (by decide +kernel)
private theorem p9893485337 : Nat.Prime 9893485337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (47, 1), (536989, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p536989 .nil)))) (by decide +kernel)
private theorem row24865 : Covered 24865 24866 :=
  one (certified_pair (j:=24865) (d:=183) p9893484971 p9893485337 (by decide +kernel))
private theorem p1366991 : Nat.Prime 1366991 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (223, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p223 (.cons p613 .nil)))) (by decide +kernel)
private theorem p9894280859 : Nat.Prime 9894280859 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (47, 1), (1366991, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p47 (.cons p1366991 .nil))))) (by decide +kernel)
private theorem p33721 : Nat.Prime 33721 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p36677 : Nat.Prime 36677 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (173, 1)]) (.cons p2 (.cons p53 (.cons p173 .nil))) (by decide +kernel)
private theorem p9894280937 : Nat.Prime 9894280937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (33721, 1), (36677, 1)]) (.cons p2 (.cons p33721 (.cons p36677 .nil))) (by decide +kernel)
private theorem row24866 : Covered 24866 24867 :=
  one (certified_pair (j:=24866) (d:=39) p9894280859 p9894280937 (by decide +kernel))
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9895076371 : Nat.Prime 9895076371 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (29, 1), (163, 1), (7753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p163 (.cons p7753 .nil)))))) (by decide +kernel)
private theorem p5471 : Nat.Prime 5471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p1313041 : Nat.Prime 1313041 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (5471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5471 .nil)))) (by decide +kernel)
private theorem p9895076977 : Nat.Prime 9895076977 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (157, 1), (1313041, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p1313041 .nil)))) (by decide +kernel)
private theorem row24867 : Covered 24867 24868 :=
  one (certified_pair (j:=24867) (d:=303) p9895076371 p9895076977 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p12379 : Nat.Prime 12379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p2063 .nil))) (by decide +kernel)
private theorem p9895871633 : Nat.Prime 9895871633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (17, 1), (2939, 1), (12379, 1)]) (.cons p2 (.cons p17 (.cons p2939 (.cons p12379 .nil)))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p38447 : Nat.Prime 38447 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (409, 1)]) (.cons p2 (.cons p47 (.cons p409 .nil))) (by decide +kernel)
private theorem p9895873331 : Nat.Prime 9895873331 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (3677, 1), (38447, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3677 (.cons p38447 .nil))))) (by decide +kernel)
private theorem row24868 : Covered 24868 24869 :=
  one (certified_pair (j:=24868) (d:=849) p9895871633 p9895873331 (by decide +kernel))
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p95131 : Nat.Prime 95131 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p151 .nil))))) (by decide +kernel)
private theorem p9896668193 : Nat.Prime 9896668193 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (3251, 1), (95131, 1)]) (.cons p2 (.cons p3251 (.cons p95131 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p338927 : Nat.Prime 338927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (43, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p563 .nil)))) (by decide +kernel)
private theorem p197933369 : Nat.Prime 197933369 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (338927, 1)]) (.cons p2 (.cons p73 (.cons p338927 .nil))) (by decide +kernel)
private theorem p9896668451 : Nat.Prime 9896668451 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (197933369, 1)]) (.cons p2 (.cons p5 (.cons p197933369 .nil))) (by decide +kernel)
private theorem row24869 : Covered 24869 24870 :=
  one (certified_pair (j:=24869) (d:=129) p9896668193 p9896668451 (by decide +kernel))
private theorem p397297 : Nat.Prime 397297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (31, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p89 .nil)))) (by decide +kernel)
private theorem p137464763 : Nat.Prime 137464763 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (397297, 1)]) (.cons p2 (.cons p173 (.cons p397297 .nil))) (by decide +kernel)
private theorem p9897462937 : Nat.Prime 9897462937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (137464763, 1)]) (.cons p2 (.cons p3 (.cons p137464763 .nil))) (by decide +kernel)
private theorem p3881359 : Nat.Prime 3881359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (13, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p97 .nil))))) (by decide +kernel)
private theorem p9897465451 : Nat.Prime 9897465451 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (3881359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p3881359 .nil))))) (by decide +kernel)
private theorem row24870 : Covered 24870 24871 :=
  one (certified_pair (j:=24870) (d:=1257) p9897462937 p9897465451 (by decide +kernel))
private theorem p9898259339 : Nat.Prime 9898259339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (67, 1), (79, 1), (167, 1), (509, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p79 (.cons p167 (.cons p509 .nil)))))) (by decide +kernel)
private theorem p284041 : Nat.Prime 284041 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 3), (5, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 .nil)))) (by decide +kernel)
private theorem p112480237 : Nat.Prime 112480237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (284041, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p284041 .nil)))) (by decide +kernel)
private theorem p9898260857 : Nat.Prime 9898260857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (112480237, 1)]) (.cons p2 (.cons p11 (.cons p112480237 .nil))) (by decide +kernel)
private theorem row24871 : Covered 24871 24872 :=
  one (certified_pair (j:=24871) (d:=759) p9898259339 p9898260857 (by decide +kernel))
private theorem p32321 : Nat.Prime 32321 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p258569 : Nat.Prime 258569 :=
  certified_prime (a:=3) (f:=[(2, 3), (32321, 1)]) (.cons p2 (.cons p32321 .nil)) (by decide +kernel)
private theorem p4949527799 : Nat.Prime 4949527799 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (17, 1), (563, 1), (258569, 1)]) (.cons p2 (.cons p17 (.cons p563 (.cons p258569 .nil)))) (by decide +kernel)
private theorem p9899055599 : Nat.Prime 9899055599 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (4949527799, 1)]) (.cons p2 (.cons p4949527799 .nil)) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p18607249 : Nat.Prime 18607249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (11, 1), (17, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p691 .nil))))) (by decide +kernel)
private theorem p9899056469 : Nat.Prime 9899056469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (18607249, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p18607249 .nil)))) (by decide +kernel)
private theorem row24872 : Covered 24872 24873 :=
  one (certified_pair (j:=24872) (d:=435) p9899055599 p9899056469 (by decide +kernel))
private theorem p201413 : Nat.Prime 201413 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (1171, 1)]) (.cons p2 (.cons p43 (.cons p1171 .nil))) (by decide +kernel)
private theorem p9899851777 : Nat.Prime 9899851777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 14), (3, 1), (201413, 1)]) (.cons p2 (.cons p3 (.cons p201413 .nil))) (by decide +kernel)
private theorem p3947309 : Nat.Prime 3947309 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (149, 1), (179, 1)]) (.cons p2 (.cons p37 (.cons p149 (.cons p179 .nil)))) (by decide +kernel)
private theorem p7894619 : Nat.Prime 7894619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3947309, 1)]) (.cons p2 (.cons p3947309 .nil)) (by decide +kernel)
private theorem p9899852227 : Nat.Prime 9899852227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (7894619, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p7894619 .nil))))) (by decide +kernel)
private theorem row24873 : Covered 24873 24874 :=
  one (certified_pair (j:=24873) (d:=225) p9899851777 p9899852227 (by decide +kernel))
private theorem p504929 : Nat.Prime 504929 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (509, 1)]) (.cons p2 (.cons p31 (.cons p509 .nil))) (by decide +kernel)
private theorem p2475161959 : Nat.Prime 2475161959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (43, 1), (504929, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p504929 .nil))))) (by decide +kernel)
private theorem p9900647837 : Nat.Prime 9900647837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2475161959, 1)]) (.cons p2 (.cons p2475161959 .nil)) (by decide +kernel)
private theorem p235483 : Nat.Prime 235483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3019 .nil)))) (by decide +kernel)
private theorem p10832219 : Nat.Prime 10832219 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (235483, 1)]) (.cons p2 (.cons p23 (.cons p235483 .nil))) (by decide +kernel)
private theorem p9900648167 : Nat.Prime 9900648167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (457, 1), (10832219, 1)]) (.cons p2 (.cons p457 (.cons p10832219 .nil))) (by decide +kernel)
private theorem row24874 : Covered 24874 24875 :=
  one (certified_pair (j:=24874) (d:=165) p9900647837 p9900648167 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p1045559 : Nat.Prime 1045559 :=
  certified_prime (a:=7) (f:=[(2, 1), (139, 1), (3761, 1)]) (.cons p2 (.cons p139 (.cons p3761 .nil))) (by decide +kernel)
private theorem p9901443731 : Nat.Prime 9901443731 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (947, 1), (1045559, 1)]) (.cons p2 (.cons p5 (.cons p947 (.cons p1045559 .nil)))) (by decide +kernel)
private theorem p5641 : Nat.Prime 5641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p88405753 : Nat.Prime 88405753 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (653, 1), (5641, 1)]) (.cons p2 (.cons p3 (.cons p653 (.cons p5641 .nil)))) (by decide +kernel)
private theorem p9901444337 : Nat.Prime 9901444337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (88405753, 1)]) (.cons p2 (.cons p7 (.cons p88405753 .nil))) (by decide +kernel)
private theorem row24875 : Covered 24875 24876 :=
  one (certified_pair (j:=24875) (d:=303) p9901443731 p9901444337 (by decide +kernel))
private theorem p9902239957 : Nat.Prime 9902239957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 4), (7, 1), (19, 1), (23, 1), (97, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 (.cons p97 (.cons p103 .nil))))))) (by decide +kernel)
private theorem p19919 : Nat.Prime 19919 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (433, 1)]) (.cons p2 (.cons p23 (.cons p433 .nil))) (by decide +kernel)
private theorem p39839 : Nat.Prime 39839 :=
  certified_prime (a:=7) (f:=[(2, 1), (19919, 1)]) (.cons p2 (.cons p19919 .nil)) (by decide +kernel)
private theorem p557747 : Nat.Prime 557747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (39839, 1)]) (.cons p2 (.cons p7 (.cons p39839 .nil))) (by decide +kernel)
private theorem p9902240239 : Nat.Prime 9902240239 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (269, 1), (557747, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p269 (.cons p557747 .nil))))) (by decide +kernel)
private theorem row24876 : Covered 24876 24877 :=
  one (certified_pair (j:=24876) (d:=141) p9902239957 p9902240239 (by decide +kernel))
private theorem p6299 : Nat.Prime 6299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p123787949 : Nat.Prime 123787949 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 3), (6299, 1)]) (.cons p2 (.cons p17 (.cons p6299 .nil))) (by decide +kernel)
private theorem p9903035921 : Nat.Prime 9903035921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (123787949, 1)]) (.cons p2 (.cons p5 (.cons p123787949 .nil))) (by decide +kernel)
private theorem p49024933 : Nat.Prime 49024933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (71, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 (.cons p5231 .nil))))) (by decide +kernel)
private theorem p9903036467 : Nat.Prime 9903036467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (101, 1), (49024933, 1)]) (.cons p2 (.cons p101 (.cons p49024933 .nil))) (by decide +kernel)
private theorem row24877 : Covered 24877 24878 :=
  one (certified_pair (j:=24877) (d:=273) p9903035921 p9903036467 (by decide +kernel))
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p204557 : Nat.Prime 204557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (4649, 1)]) (.cons p2 (.cons p11 (.cons p4649 .nil))) (by decide +kernel)
private theorem p9903831713 : Nat.Prime 9903831713 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (17, 1), (89, 1), (204557, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p204557 .nil)))) (by decide +kernel)
private theorem p25639 : Nat.Prime 25639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4273, 1)]) (.cons p2 (.cons p3 (.cons p4273 .nil))) (by decide +kernel)
private theorem p990383293 : Nat.Prime 990383293 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (29, 1), (37, 1), (25639, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p25639 .nil))))) (by decide +kernel)
private theorem p9903832931 : Nat.Prime 9903832931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (990383293, 1)]) (.cons p2 (.cons p5 (.cons p990383293 .nil))) (by decide +kernel)
private theorem row24878 : Covered 24878 24879 :=
  one (certified_pair (j:=24878) (d:=609) p9903831713 p9903832931 (by decide +kernel))
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p49919 : Nat.Prime 49919 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (2269, 1)]) (.cons p2 (.cons p11 (.cons p2269 .nil))) (by decide +kernel)
private theorem p9904628467 : Nat.Prime 9904628467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (73, 1), (151, 1), (49919, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p151 (.cons p49919 .nil))))) (by decide +kernel)
private theorem p180847 : Nat.Prime 180847 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (17, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p197 .nil)))) (by decide +kernel)
private theorem p9904628497 : Nat.Prime 9904628497 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (163, 1), (180847, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 (.cons p180847 .nil))))) (by decide +kernel)
private theorem row24879 : Covered 24879 24880 :=
  one (certified_pair (j:=24879) (d:=15) p9904628467 p9904628497 (by decide +kernel))
private theorem p12323 : Nat.Prime 12323 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (101, 1)]) (.cons p2 (.cons p61 (.cons p101 .nil))) (by decide +kernel)
private theorem p9905424569 : Nat.Prime 9905424569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (59, 1), (131, 1), (12323, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p131 (.cons p12323 .nil))))) (by decide +kernel)
private theorem p18539 : Nat.Prime 18539 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p9905424779 : Nat.Prime 9905424779 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (463, 1), (577, 1), (18539, 1)]) (.cons p2 (.cons p463 (.cons p577 (.cons p18539 .nil)))) (by decide +kernel)
private theorem row24880 : Covered 24880 24881 :=
  one (certified_pair (j:=24880) (d:=105) p9905424569 p9905424779 (by decide +kernel))
private theorem p555967 : Nat.Prime 555967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (67, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p461 .nil)))) (by decide +kernel)
private theorem p9906220007 : Nat.Prime 9906220007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (151, 1), (555967, 1)]) (.cons p2 (.cons p59 (.cons p151 (.cons p555967 .nil)))) (by decide +kernel)
private theorem p18749 : Nat.Prime 18749 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (109, 1)]) (.cons p2 (.cons p43 (.cons p109 .nil))) (by decide +kernel)
private theorem p66933931 : Nat.Prime 66933931 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (18749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p18749 .nil)))))) (by decide +kernel)
private theorem p9906221789 : Nat.Prime 9906221789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (66933931, 1)]) (.cons p2 (.cons p37 (.cons p66933931 .nil))) (by decide +kernel)
private theorem row24881 : Covered 24881 24882 :=
  one (certified_pair (j:=24881) (d:=891) p9906220007 p9906221789 (by decide +kernel))
private theorem p9907016809 : Nat.Prime 9907016809 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (71, 2), (6299, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p6299 .nil))))) (by decide +kernel)
private theorem p18869 : Nat.Prime 18869 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (89, 1)]) (.cons p2 (.cons p53 (.cons p89 .nil))) (by decide +kernel)
private theorem p9907017499 : Nat.Prime 9907017499 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (463, 1), (18869, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p463 (.cons p18869 .nil))))) (by decide +kernel)
private theorem row24882 : Covered 24882 24883 :=
  one (certified_pair (j:=24882) (d:=345) p9907016809 p9907017499 (by decide +kernel))
private theorem p12239 : Nat.Prime 12239 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (211, 1)]) (.cons p2 (.cons p29 (.cons p211 .nil))) (by decide +kernel)
private theorem p9907813193 : Nat.Prime 9907813193 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (47, 1), (2153, 1), (12239, 1)]) (.cons p2 (.cons p47 (.cons p2153 (.cons p12239 .nil)))) (by decide +kernel)
private theorem p6689 : Nat.Prime 6689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p8713 : Nat.Prime 8713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p9907813691 : Nat.Prime 9907813691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (6689, 1), (8713, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p6689 (.cons p8713 .nil))))) (by decide +kernel)
private theorem row24883 : Covered 24883 24884 :=
  one (certified_pair (j:=24883) (d:=249) p9907813193 p9907813691 (by decide +kernel))
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p214993 : Nat.Prime 214993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (1493, 1)]) (.cons p2 (.cons p3 (.cons p1493 .nil))) (by decide +kernel)
private theorem p859973 : Nat.Prime 859973 :=
  certified_prime (a:=2) (f:=[(2, 2), (214993, 1)]) (.cons p2 (.cons p214993 .nil)) (by decide +kernel)
private theorem p9908608907 : Nat.Prime 9908608907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (823, 1), (859973, 1)]) (.cons p2 (.cons p7 (.cons p823 (.cons p859973 .nil)))) (by decide +kernel)
private theorem p14057 : Nat.Prime 14057 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p251 .nil))) (by decide +kernel)
private theorem p9908610617 : Nat.Prime 9908610617 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (17, 1), (71, 1), (73, 1), (14057, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p73 (.cons p14057 .nil))))) (by decide +kernel)
private theorem row24884 : Covered 24884 24885 :=
  one (certified_pair (j:=24884) (d:=855) p9908608907 p9908610617 (by decide +kernel))
private theorem p13249 : Nat.Prime 13249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p9830759 : Nat.Prime 9830759 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (53, 1), (13249, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p13249 .nil)))) (by decide +kernel)
private theorem p19661519 : Nat.Prime 19661519 :=
  certified_prime (a:=11) (f:=[(2, 1), (9830759, 1)]) (.cons p2 (.cons p9830759 .nil)) (by decide +kernel)
private theorem p9909405577 : Nat.Prime 9909405577 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (19661519, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19661519 .nil)))) (by decide +kernel)
private theorem p19249 : Nat.Prime 19249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p461977 : Nat.Prime 461977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19249, 1)]) (.cons p2 (.cons p3 (.cons p19249 .nil))) (by decide +kernel)
private theorem p9909406651 : Nat.Prime 9909406651 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (13, 1), (461977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p461977 .nil)))))) (by decide +kernel)
private theorem row24885 : Covered 24885 24886 :=
  one (certified_pair (j:=24885) (d:=537) p9909405577 p9909406651 (by decide +kernel))
private theorem p8587697 : Nat.Prime 8587697 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (19, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p41 (.cons p53 .nil))))) (by decide +kernel)
private theorem p9910202339 : Nat.Prime 9910202339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (577, 1), (8587697, 1)]) (.cons p2 (.cons p577 (.cons p8587697 .nil))) (by decide +kernel)
private theorem p3731251 : Nat.Prime 3731251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 5), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p9910202657 : Nat.Prime 9910202657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (83, 1), (3731251, 1)]) (.cons p2 (.cons p83 (.cons p3731251 .nil))) (by decide +kernel)
private theorem row24886 : Covered 24886 24887 :=
  one (certified_pair (j:=24886) (d:=159) p9910202339 p9910202657 (by decide +kernel))
private theorem p38287 : Nat.Prime 38287 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p382871 : Nat.Prime 382871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (38287, 1)]) (.cons p2 (.cons p5 (.cons p38287 .nil))) (by decide +kernel)
private theorem p9910998707 : Nat.Prime 9910998707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (43, 2), (382871, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p382871 .nil)))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p9910999121 : Nat.Prime 9910999121 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 4), (5, 1), (11, 1), (67, 1), (107, 1), (1571, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 (.cons p107 (.cons p1571 .nil)))))) (by decide +kernel)
private theorem row24887 : Covered 24887 24888 :=
  one (certified_pair (j:=24887) (d:=207) p9910998707 p9910999121 (by decide +kernel))
private theorem p123493 : Nat.Prime 123493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p251 .nil)))) (by decide +kernel)
private theorem p9911795167 : Nat.Prime 9911795167 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 3), (13, 1), (123493, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p123493 .nil))))) (by decide +kernel)
private theorem p10589 : Nat.Prime 10589 :=
  certified_prime (a:=2) (f:=[(2, 2), (2647, 1)]) (.cons p2 (.cons p2647 .nil)) (by decide +kernel)
private theorem p21179 : Nat.Prime 21179 :=
  certified_prime (a:=2) (f:=[(2, 1), (10589, 1)]) (.cons p2 (.cons p10589 .nil)) (by decide +kernel)
private theorem p423581 : Nat.Prime 423581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (21179, 1)]) (.cons p2 (.cons p5 (.cons p21179 .nil))) (by decide +kernel)
private theorem p63537151 : Nat.Prime 63537151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (423581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p423581 .nil)))) (by decide +kernel)
private theorem p9911795557 : Nat.Prime 9911795557 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (63537151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p63537151 .nil)))) (by decide +kernel)
private theorem row24888 : Covered 24888 24889 :=
  one (certified_pair (j:=24888) (d:=195) p9911795167 p9911795557 (by decide +kernel))
private theorem p141941 : Nat.Prime 141941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p151 .nil)))) (by decide +kernel)
private theorem p9912591677 : Nat.Prime 9912591677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (79, 1), (141941, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p79 (.cons p141941 .nil))))) (by decide +kernel)
private theorem p76091 : Nat.Prime 76091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1087, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p152183 : Nat.Prime 152183 :=
  certified_prime (a:=5) (f:=[(2, 1), (76091, 1)]) (.cons p2 (.cons p76091 .nil)) (by decide +kernel)
private theorem p84005017 : Nat.Prime 84005017 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (23, 1), (152183, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p152183 .nil)))) (by decide +kernel)
private theorem p9912592007 : Nat.Prime 9912592007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (84005017, 1)]) (.cons p2 (.cons p59 (.cons p84005017 .nil))) (by decide +kernel)
private theorem row24889 : Covered 24889 24890 :=
  one (certified_pair (j:=24889) (d:=165) p9912591677 p9912592007 (by decide +kernel))
private theorem p52859 : Nat.Prime 52859 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (19, 1), (107, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p107 .nil)))) (by decide +kernel)
private theorem p9913388297 : Nat.Prime 9913388297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (197, 1), (52859, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p197 (.cons p52859 .nil))))) (by decide +kernel)
private theorem p2753719 : Nat.Prime 2753719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (3793, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3793 .nil)))) (by decide +kernel)
private theorem p991338841 : Nat.Prime 991338841 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (2753719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2753719 .nil)))) (by decide +kernel)
private theorem p9913388411 : Nat.Prime 9913388411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (991338841, 1)]) (.cons p2 (.cons p5 (.cons p991338841 .nil))) (by decide +kernel)
private theorem row24890 : Covered 24890 24891 :=
  one (certified_pair (j:=24890) (d:=57) p9913388297 p9913388411 (by decide +kernel))
private theorem p14923 : Nat.Prime 14923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p9914184589 : Nat.Prime 9914184589 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (719, 1), (14923, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p719 (.cons p14923 .nil)))))) (by decide +kernel)
private theorem p17767357 : Nat.Prime 17767357 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (149, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p149 (.cons p523 .nil))))) (by decide +kernel)
private theorem p9914185207 : Nat.Prime 9914185207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (17767357, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p17767357 .nil)))) (by decide +kernel)
private theorem row24891 : Covered 24891 24892 :=
  one (certified_pair (j:=24891) (d:=309) p9914184589 p9914185207 (by decide +kernel))
private theorem p50177 : Nat.Prime 50177 :=
  certified_prime (a:=3) (f:=[(2, 10), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1906727 : Nat.Prime 1906727 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (50177, 1)]) (.cons p2 (.cons p19 (.cons p50177 .nil))) (by decide +kernel)
private theorem p15253817 : Nat.Prime 15253817 :=
  certified_prime (a:=3) (f:=[(2, 3), (1906727, 1)]) (.cons p2 (.cons p1906727 .nil)) (by decide +kernel)
private theorem p9914981051 : Nat.Prime 9914981051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (15253817, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p15253817 .nil)))) (by decide +kernel)
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p145603 : Nat.Prime 145603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (8089, 1)]) (.cons p2 (.cons p3 (.cons p8089 .nil))) (by decide +kernel)
private theorem p1239372737 : Nat.Prime 1239372737 :=
  certified_prime (a:=6) (f:=[(2, 6), (7, 1), (19, 1), (145603, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p145603 .nil)))) (by decide +kernel)
private theorem p9914981897 : Nat.Prime 9914981897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1239372737, 1)]) (.cons p2 (.cons p1239372737 .nil)) (by decide +kernel)
private theorem row24892 : Covered 24892 24893 :=
  one (certified_pair (j:=24892) (d:=423) p9914981051 p9914981897 (by decide +kernel))
private theorem p40751 : Nat.Prime 40751 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 3), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p9915777827 : Nat.Prime 9915777827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (89, 1), (1367, 1), (40751, 1)]) (.cons p2 (.cons p89 (.cons p1367 (.cons p40751 .nil)))) (by decide +kernel)
private theorem p38733509 : Nat.Prime 38733509 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (73, 1), (389, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p73 (.cons p389 .nil))))) (by decide +kernel)
private theorem p309868073 : Nat.Prime 309868073 :=
  certified_prime (a:=3) (f:=[(2, 3), (38733509, 1)]) (.cons p2 (.cons p38733509 .nil)) (by decide +kernel)
private theorem p9915778337 : Nat.Prime 9915778337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (309868073, 1)]) (.cons p2 (.cons p309868073 .nil)) (by decide +kernel)
private theorem row24893 : Covered 24893 24894 :=
  one (certified_pair (j:=24893) (d:=255) p9915777827 p9915778337 (by decide +kernel))
private theorem p9916573417 : Nat.Prime 9916573417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (149, 1), (157, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 (.cons p157 (.cons p1039 .nil)))))) (by decide +kernel)
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p9916576027 : Nat.Prime 9916576027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (1217, 1), (10211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1217 (.cons p10211 .nil)))))) (by decide +kernel)
private theorem row24894 : Covered 24894 24895 :=
  one (certified_pair (j:=24894) (d:=1305) p9916573417 p9916576027 (by decide +kernel))
private theorem p31723 : Nat.Prime 31723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p311 .nil)))) (by decide +kernel)
private theorem p137741267 : Nat.Prime 137741267 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (167, 1), (31723, 1)]) (.cons p2 (.cons p13 (.cons p167 (.cons p31723 .nil)))) (by decide +kernel)
private theorem p2479342807 : Nat.Prime 2479342807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (137741267, 1)]) (.cons p2 (.cons p3 (.cons p137741267 .nil))) (by decide +kernel)
private theorem p9917371229 : Nat.Prime 9917371229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2479342807, 1)]) (.cons p2 (.cons p2479342807 .nil)) (by decide +kernel)
private theorem p2051587 : Nat.Prime 2051587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (293, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p389 .nil)))) (by decide +kernel)
private theorem p9917371559 : Nat.Prime 9917371559 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (2417, 1), (2051587, 1)]) (.cons p2 (.cons p2417 (.cons p2051587 .nil))) (by decide +kernel)
private theorem row24895 : Covered 24895 24896 :=
  one (certified_pair (j:=24895) (d:=165) p9917371229 p9917371559 (by decide +kernel))
private theorem p13475771 : Nat.Prime 13475771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 2), (37, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p37 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p107806169 : Nat.Prime 107806169 :=
  certified_prime (a:=3) (f:=[(2, 3), (13475771, 1)]) (.cons p2 (.cons p13475771 .nil)) (by decide +kernel)
private theorem p9918167549 : Nat.Prime 9918167549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (107806169, 1)]) (.cons p2 (.cons p23 (.cons p107806169 .nil))) (by decide +kernel)
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1175417 : Nat.Prime 1175417 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (19, 2), (37, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9918168647 : Nat.Prime 9918168647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4219, 1), (1175417, 1)]) (.cons p2 (.cons p4219 (.cons p1175417 .nil))) (by decide +kernel)
private theorem row24896 : Covered 24896 24897 :=
  one (certified_pair (j:=24896) (d:=549) p9918167549 p9918168647 (by decide +kernel))
private theorem p46307 : Nat.Prime 46307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (137, 1)]) (.cons p2 (.cons p13 (.cons p137 .nil))) (by decide +kernel)
private theorem p7872191 : Nat.Prime 7872191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (46307, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p46307 .nil)))) (by decide +kernel)
private theorem p9918960661 : Nat.Prime 9918960661 :=
  certified_prime_with_fuel (fuel:=34) (a:=18) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (7872191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p7872191 .nil))))) (by decide +kernel)
private theorem p107761 : Nat.Prime 107761 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p449 .nil)))) (by decide +kernel)
private theorem p9918969007 : Nat.Prime 9918969007 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 2), (29, 1), (107761, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p107761 .nil))))) (by decide +kernel)
private theorem row24897 : Covered 24897 24898 :=
  one (certified_pair (j:=24897) (d:=4173) p9918960661 p9918969007 (by decide +kernel))
private theorem p6367 : Nat.Prime 6367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p12186439 : Nat.Prime 12186439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (6367, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p6367 .nil))))) (by decide +kernel)
private theorem p9919761347 : Nat.Prime 9919761347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (12186439, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p12186439 .nil)))) (by decide +kernel)
private theorem p9919761857 : Nat.Prime 9919761857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (179, 1), (547, 1), (1583, 1)]) (.cons p2 (.cons p179 (.cons p547 (.cons p1583 .nil)))) (by decide +kernel)
private theorem row24898 : Covered 24898 24899 :=
  one (certified_pair (j:=24898) (d:=255) p9919761347 p9919761857 (by decide +kernel))
private theorem p7817 : Nat.Prime 7817 :=
  certified_prime (a:=3) (f:=[(2, 3), (977, 1)]) (.cons p2 (.cons p977 .nil)) (by decide +kernel)
private theorem p2735951 : Nat.Prime 2735951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 1), (7817, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7817 .nil)))) (by decide +kernel)
private theorem p9920558327 : Nat.Prime 9920558327 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (37, 1), (2735951, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p2735951 .nil)))) (by decide +kernel)
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p331171 : Nat.Prime 331171 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p9920558477 : Nat.Prime 9920558477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7489, 1), (331171, 1)]) (.cons p2 (.cons p7489 (.cons p331171 .nil))) (by decide +kernel)
private theorem row24899 : Covered 24899 24900 :=
  one (certified_pair (j:=24899) (d:=75) p9920558327 p9920558477 (by decide +kernel))
private theorem p10247 : Nat.Prime 10247 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (109, 1)]) (.cons p2 (.cons p47 (.cons p109 .nil))) (by decide +kernel)
private theorem p2028907 : Nat.Prime 2028907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (10247, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10247 .nil)))) (by decide +kernel)
private theorem p9921355231 : Nat.Prime 9921355231 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (163, 1), (2028907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 (.cons p2028907 .nil))))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p9921355237 : Nat.Prime 9921355237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (1277, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1277 .nil)))) (by decide +kernel)
private theorem row24900 : Covered 24900 24901 :=
  one (certified_pair (j:=24900) (d:=3) p9921355231 p9921355237 (by decide +kernel))
private theorem p422363 : Nat.Prime 422363 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (947, 1)]) (.cons p2 (.cons p223 (.cons p947 .nil))) (by decide +kernel)
private theorem p9922151597 : Nat.Prime 9922151597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (839, 1), (422363, 1)]) (.cons p2 (.cons p7 (.cons p839 (.cons p422363 .nil)))) (by decide +kernel)
private theorem p8707 : Nat.Prime 8707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p2699171 : Nat.Prime 2699171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (8707, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p8707 .nil)))) (by decide +kernel)
private theorem p4961076299 : Nat.Prime 4961076299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (919, 1), (2699171, 1)]) (.cons p2 (.cons p919 (.cons p2699171 .nil))) (by decide +kernel)
private theorem p9922152599 : Nat.Prime 9922152599 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (4961076299, 1)]) (.cons p2 (.cons p4961076299 .nil)) (by decide +kernel)
private theorem row24901 : Covered 24901 24902 :=
  one (certified_pair (j:=24901) (d:=501) p9922151597 p9922152599 (by decide +kernel))
private theorem p9922948829 : Nat.Prime 9922948829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (149, 1), (619, 1), (2069, 1)]) (.cons p2 (.cons p13 (.cons p149 (.cons p619 (.cons p2069 .nil))))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p261130241 : Nat.Prime 261130241 :=
  certified_prime (a:=3) (f:=[(2, 11), (5, 1), (7, 1), (3643, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3643 .nil)))) (by decide +kernel)
private theorem p9922949159 : Nat.Prime 9922949159 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (19, 1), (261130241, 1)]) (.cons p2 (.cons p19 (.cons p261130241 .nil))) (by decide +kernel)
private theorem row24902 : Covered 24902 24903 :=
  one (certified_pair (j:=24902) (d:=165) p9922948829 p9922949159 (by decide +kernel))
private theorem p21683 : Nat.Prime 21683 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (293, 1)]) (.cons p2 (.cons p37 (.cons p293 .nil))) (by decide +kernel)
private theorem p9923745343 : Nat.Prime 9923745343 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (641, 1), (21683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p641 (.cons p21683 .nil)))))) (by decide +kernel)
private theorem p41609 : Nat.Prime 41609 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (743, 1)]) (.cons p2 (.cons p7 (.cons p743 .nil))) (by decide +kernel)
private theorem p9923746501 : Nat.Prime 9923746501 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (5, 3), (53, 1), (41609, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p41609 .nil))))) (by decide +kernel)
private theorem row24903 : Covered 24903 24904 :=
  one (certified_pair (j:=24903) (d:=579) p9923745343 p9923746501 (by decide +kernel))
private theorem p105580243 : Nat.Prime 105580243 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (29, 1), (223, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p223 (.cons p907 .nil))))) (by decide +kernel)
private theorem p9924542843 : Nat.Prime 9924542843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (105580243, 1)]) (.cons p2 (.cons p47 (.cons p105580243 .nil))) (by decide +kernel)
private theorem p248113573 : Nat.Prime 248113573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (293, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p293 (.cons p593 .nil)))))) (by decide +kernel)
private theorem p9924542921 : Nat.Prime 9924542921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (248113573, 1)]) (.cons p2 (.cons p5 (.cons p248113573 .nil))) (by decide +kernel)
private theorem row24904 : Covered 24904 24905 :=
  one (certified_pair (j:=24904) (d:=39) p9924542843 p9924542921 (by decide +kernel))
private theorem p47809 : Nat.Prime 47809 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p9925339637 : Nat.Prime 9925339637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (43, 1), (71, 1), (47809, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p71 (.cons p47809 .nil))))) (by decide +kernel)
private theorem p51151 : Nat.Prime 51151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p141790573 : Nat.Prime 141790573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (51151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p51151 .nil))))) (by decide +kernel)
private theorem p9925340111 : Nat.Prime 9925340111 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (141790573, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p141790573 .nil)))) (by decide +kernel)
private theorem row24905 : Covered 24905 24906 :=
  one (certified_pair (j:=24905) (d:=237) p9925339637 p9925340111 (by decide +kernel))
private theorem p1654356107 : Nat.Prime 1654356107 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (31, 1), (59, 1), (1831, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p31 (.cons p59 (.cons p1831 .nil)))))) (by decide +kernel)
private theorem p9926136643 : Nat.Prime 9926136643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1654356107, 1)]) (.cons p2 (.cons p3 (.cons p1654356107 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p17232877 : Nat.Prime 17232877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p2767 .nil)))) (by decide +kernel)
private theorem p9926137153 : Nat.Prime 9926137153 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 2), (17232877, 1)]) (.cons p2 (.cons p3 (.cons p17232877 .nil))) (by decide +kernel)
private theorem row24906 : Covered 24906 24907 :=
  one (certified_pair (j:=24906) (d:=255) p9926136643 p9926137153 (by decide +kernel))
private theorem p44711 : Nat.Prime 44711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p263 .nil)))) (by decide +kernel)
private theorem p536533 : Nat.Prime 536533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (44711, 1)]) (.cons p2 (.cons p3 (.cons p44711 .nil))) (by decide +kernel)
private theorem p9926933567 : Nat.Prime 9926933567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (29, 2), (536533, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p536533 .nil)))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p41017 : Nat.Prime 41017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p1709 .nil))) (by decide +kernel)
private theorem p9926934341 : Nat.Prime 9926934341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (12101, 1), (41017, 1)]) (.cons p2 (.cons p5 (.cons p12101 (.cons p41017 .nil)))) (by decide +kernel)
private theorem row24907 : Covered 24907 24908 :=
  one (certified_pair (j:=24907) (d:=387) p9926933567 p9926934341 (by decide +kernel))
private theorem p28203781 : Nat.Prime 28203781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (151, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p151 (.cons p283 .nil)))))) (by decide +kernel)
private theorem p9927730913 : Nat.Prime 9927730913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (28203781, 1)]) (.cons p2 (.cons p11 (.cons p28203781 .nil))) (by decide +kernel)
private theorem p2403809 : Nat.Prime 2403809 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (6829, 1)]) (.cons p2 (.cons p11 (.cons p6829 .nil))) (by decide +kernel)
private theorem p9927731171 : Nat.Prime 9927731171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (59, 1), (2403809, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p2403809 .nil))))) (by decide +kernel)
private theorem row24908 : Covered 24908 24909 :=
  one (certified_pair (j:=24908) (d:=129) p9927730913 p9927731171 (by decide +kernel))
private theorem p24113 : Nat.Prime 24113 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p9928527751 : Nat.Prime 9928527751 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 3), (61, 1), (24113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p24113 .nil))))) (by decide +kernel)
private theorem p206483 : Nat.Prime 206483 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (6073, 1)]) (.cons p2 (.cons p17 (.cons p6073 .nil))) (by decide +kernel)
private theorem p9928528573 : Nat.Prime 9928528573 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (4007, 1), (206483, 1)]) (.cons p2 (.cons p3 (.cons p4007 (.cons p206483 .nil)))) (by decide +kernel)
private theorem row24909 : Covered 24909 24910 :=
  one (certified_pair (j:=24909) (d:=411) p9928527751 p9928528573 (by decide +kernel))
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p4964662463 : Nat.Prime 4964662463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 2), (769, 1), (3359, 1)]) (.cons p2 (.cons p31 (.cons p769 (.cons p3359 .nil)))) (by decide +kernel)
private theorem p9929324927 : Nat.Prime 9929324927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4964662463, 1)]) (.cons p2 (.cons p4964662463 .nil)) (by decide +kernel)
private theorem p2026393 : Nat.Prime 2026393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (3671, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3671 .nil)))) (by decide +kernel)
private theorem p9929325701 : Nat.Prime 9929325701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 2), (2026393, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2026393 .nil)))) (by decide +kernel)
private theorem row24910 : Covered 24910 24911 :=
  one (certified_pair (j:=24910) (d:=387) p9929324927 p9929325701 (by decide +kernel))
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p887569 : Nat.Prime 887569 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (11, 1), (41, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p9930121973 : Nat.Prime 9930121973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2797, 1), (887569, 1)]) (.cons p2 (.cons p2797 (.cons p887569 .nil))) (by decide +kernel)
private theorem p4789 : Nat.Prime 4789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p134093 : Nat.Prime 134093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4789, 1)]) (.cons p2 (.cons p7 (.cons p4789 .nil))) (by decide +kernel)
private theorem p9930123023 : Nat.Prime 9930123023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (61, 1), (607, 1), (134093, 1)]) (.cons p2 (.cons p61 (.cons p607 (.cons p134093 .nil)))) (by decide +kernel)
private theorem row24911 : Covered 24911 24912 :=
  one (certified_pair (j:=24911) (d:=525) p9930121973 p9930123023 (by decide +kernel))
private theorem p76099 : Nat.Prime 76099 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p66206131 : Nat.Prime 66206131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (76099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p76099 .nil))))) (by decide +kernel)
private theorem p9930919651 : Nat.Prime 9930919651 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (66206131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p66206131 .nil)))) (by decide +kernel)
private theorem p429241 : Nat.Prime 429241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 .nil))))) (by decide +kernel)
private theorem p9930919777 : Nat.Prime 9930919777 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (241, 1), (429241, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p429241 .nil)))) (by decide +kernel)
private theorem row24912 : Covered 24912 24913 :=
  one (certified_pair (j:=24912) (d:=63) p9930919651 p9930919777 (by decide +kernel))
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p44657 : Nat.Prime 44657 :=
  certified_prime (a:=3) (f:=[(2, 4), (2791, 1)]) (.cons p2 (.cons p2791 .nil)) (by decide +kernel)
private theorem p310366151 : Nat.Prime 310366151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (139, 1), (44657, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p44657 .nil)))) (by decide +kernel)
private theorem p9931716833 : Nat.Prime 9931716833 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (310366151, 1)]) (.cons p2 (.cons p310366151 .nil)) (by decide +kernel)
private theorem p3235087 : Nat.Prime 3235087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (139, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p431 .nil)))) (by decide +kernel)
private theorem p9931717091 : Nat.Prime 9931717091 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (307, 1), (3235087, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p3235087 .nil)))) (by decide +kernel)
private theorem row24913 : Covered 24913 24914 :=
  one (certified_pair (j:=24913) (d:=129) p9931716833 p9931717091 (by decide +kernel))
private theorem p479461 : Nat.Prime 479461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (61, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p131 .nil))))) (by decide +kernel)
private theorem p9932514077 : Nat.Prime 9932514077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5179, 1), (479461, 1)]) (.cons p2 (.cons p5179 (.cons p479461 .nil))) (by decide +kernel)
private theorem p130690979 : Nat.Prime 130690979 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (71, 1), (2699, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p71 (.cons p2699 .nil))))) (by decide +kernel)
private theorem p4966257203 : Nat.Prime 4966257203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (130690979, 1)]) (.cons p2 (.cons p19 (.cons p130690979 .nil))) (by decide +kernel)
private theorem p9932514407 : Nat.Prime 9932514407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4966257203, 1)]) (.cons p2 (.cons p4966257203 .nil)) (by decide +kernel)
private theorem row24914 : Covered 24914 24915 :=
  one (certified_pair (j:=24914) (d:=165) p9932514077 p9932514407 (by decide +kernel))
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p25367 : Nat.Prime 25367 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1153, 1)]) (.cons p2 (.cons p11 (.cons p1153 .nil))) (by decide +kernel)
private theorem p9933311329 : Nat.Prime 9933311329 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 5), (3, 1), (4079, 1), (25367, 1)]) (.cons p2 (.cons p3 (.cons p4079 (.cons p25367 .nil)))) (by decide +kernel)
private theorem p9933311779 : Nat.Prime 9933311779 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (149, 1), (829, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p149 (.cons p829 (.cons p1031 .nil)))))) (by decide +kernel)
private theorem row24915 : Covered 24915 24916 :=
  one (certified_pair (j:=24915) (d:=225) p9933311329 p9933311779 (by decide +kernel))
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p50929 : Nat.Prime 50929 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p1061 .nil))) (by decide +kernel)
private theorem p9934108883 : Nat.Prime 9934108883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (5737, 1), (50929, 1)]) (.cons p2 (.cons p17 (.cons p5737 (.cons p50929 .nil)))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p9934108913 : Nat.Prime 9934108913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (2113, 1), (3229, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2113 (.cons p3229 .nil))))) (by decide +kernel)
private theorem row24916 : Covered 24916 24917 :=
  one (certified_pair (j:=24916) (d:=15) p9934108883 p9934108913 (by decide +kernel))
private theorem p438047 : Nat.Prime 438047 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (67, 1), (467, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p467 .nil)))) (by decide +kernel)
private theorem p141927229 : Nat.Prime 141927229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (438047, 1)]) (.cons p2 (.cons p3 (.cons p438047 .nil))) (by decide +kernel)
private theorem p9934906031 : Nat.Prime 9934906031 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (141927229, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p141927229 .nil)))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p10941527 : Nat.Prime 10941527 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (71, 1), (2657, 1)]) (.cons p2 (.cons p29 (.cons p71 (.cons p2657 .nil)))) (by decide +kernel)
private theorem p9934906517 : Nat.Prime 9934906517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (227, 1), (10941527, 1)]) (.cons p2 (.cons p227 (.cons p10941527 .nil))) (by decide +kernel)
private theorem row24917 : Covered 24917 24918 :=
  one (certified_pair (j:=24917) (d:=243) p9934906031 p9934906517 (by decide +kernel))
private theorem p197419 : Nat.Prime 197419 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (13, 1), (2531, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2531 .nil)))) (by decide +kernel)
private theorem p9935703433 : Nat.Prime 9935703433 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 3), (233, 1), (197419, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p197419 .nil)))) (by decide +kernel)
private theorem p10687 : Nat.Prime 10687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p331190131 : Nat.Prime 331190131 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1033, 1), (10687, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1033 (.cons p10687 .nil))))) (by decide +kernel)
private theorem p9935703931 : Nat.Prime 9935703931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (331190131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331190131 .nil)))) (by decide +kernel)
private theorem row24918 : Covered 24918 24919 :=
  one (certified_pair (j:=24918) (d:=249) p9935703433 p9935703931 (by decide +kernel))
private theorem p37355267 : Nat.Prime 37355267 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (62467, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p62467 .nil)))) (by decide +kernel)
private theorem p9936501023 : Nat.Prime 9936501023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (37355267, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37355267 .nil)))) (by decide +kernel)
private theorem p2775559 : Nat.Prime 2775559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (19, 1), (97, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 (.cons p251 .nil))))) (by decide +kernel)
private theorem p9936501221 : Nat.Prime 9936501221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (179, 1), (2775559, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p2775559 .nil)))) (by decide +kernel)
private theorem row24919 : Covered 24919 24920 :=
  one (certified_pair (j:=24919) (d:=99) p9936501023 p9936501221 (by decide +kernel))
private theorem p24923 : Nat.Prime 24923 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (733, 1)]) (.cons p2 (.cons p17 (.cons p733 .nil))) (by decide +kernel)
private theorem p9937298561 : Nat.Prime 9937298561 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 7), (5, 1), (7, 1), (89, 1), (24923, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 (.cons p24923 .nil))))) (by decide +kernel)
private theorem p63857 : Nat.Prime 63857 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (307, 1)]) (.cons p2 (.cons p13 (.cons p307 .nil))) (by decide +kernel)
private theorem p9937298627 : Nat.Prime 9937298627 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (199, 1), (63857, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p199 (.cons p63857 .nil))))) (by decide +kernel)
private theorem row24920 : Covered 24920 24921 :=
  one (certified_pair (j:=24920) (d:=33) p9937298561 p9937298627 (by decide +kernel))
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p9938095987 : Nat.Prime 9938095987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (4003, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p4003 (.cons p4547 .nil)))))) (by decide +kernel)
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p131959 : Nat.Prime 131959 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7331, 1)]) (.cons p2 (.cons p3 (.cons p7331 .nil))) (by decide +kernel)
private theorem p9938096209 : Nat.Prime 9938096209 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (523, 1), (131959, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p131959 .nil)))) (by decide +kernel)
private theorem row24921 : Covered 24921 24922 :=
  one (certified_pair (j:=24921) (d:=111) p9938095987 p9938096209 (by decide +kernel))
private theorem p20201 : Nat.Prime 20201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p8282411 : Nat.Prime 8282411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (20201, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p20201 .nil)))) (by decide +kernel)
private theorem p248472331 : Nat.Prime 248472331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (8282411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8282411 .nil)))) (by decide +kernel)
private theorem p9938893241 : Nat.Prime 9938893241 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (248472331, 1)]) (.cons p2 (.cons p5 (.cons p248472331 .nil))) (by decide +kernel)
private theorem p143821 : Nat.Prime 143821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p9938894027 : Nat.Prime 9938894027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (109, 1), (317, 1), (143821, 1)]) (.cons p2 (.cons p109 (.cons p317 (.cons p143821 .nil)))) (by decide +kernel)
private theorem row24922 : Covered 24922 24923 :=
  one (certified_pair (j:=24922) (d:=393) p9938893241 p9938894027 (by decide +kernel))
private theorem p1952021 : Nat.Prime 1952021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (73, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p191 .nil))))) (by decide +kernel)
private theorem p74176799 : Nat.Prime 74176799 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (1952021, 1)]) (.cons p2 (.cons p19 (.cons p1952021 .nil))) (by decide +kernel)
private theorem p9939691067 : Nat.Prime 9939691067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (67, 1), (74176799, 1)]) (.cons p2 (.cons p67 (.cons p74176799 .nil))) (by decide +kernel)
private theorem p30303937 : Nat.Prime 30303937 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (13, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p71 .nil))))) (by decide +kernel)
private theorem p9939691337 : Nat.Prime 9939691337 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (41, 1), (30303937, 1)]) (.cons p2 (.cons p41 (.cons p30303937 .nil))) (by decide +kernel)
private theorem row24923 : Covered 24923 24924 :=
  one (certified_pair (j:=24923) (d:=135) p9939691067 p9939691337 (by decide +kernel))
private theorem p134291 : Nat.Prime 134291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p9940488403 : Nat.Prime 9940488403 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (73, 1), (134291, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 (.cons p134291 .nil))))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p9940489201 : Nat.Prime 9940489201 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (5, 2), (53, 2), (983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p983 .nil))))) (by decide +kernel)
private theorem row24924 : Covered 24924 24925 :=
  one (certified_pair (j:=24924) (d:=399) p9940488403 p9940489201 (by decide +kernel))
private theorem p685039 : Nat.Prime 685039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (29, 1), (31, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 (.cons p127 .nil))))) (by decide +kernel)
private theorem p9941285969 : Nat.Prime 9941285969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (907, 1), (685039, 1)]) (.cons p2 (.cons p907 (.cons p685039 .nil))) (by decide +kernel)
private theorem p8311 : Nat.Prime 8311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p8876149 : Nat.Prime 8876149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1), (8311, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p8311 .nil)))) (by decide +kernel)
private theorem p621330431 : Nat.Prime 621330431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (8876149, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8876149 .nil)))) (by decide +kernel)
private theorem p4970643449 : Nat.Prime 4970643449 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (621330431, 1)]) (.cons p2 (.cons p621330431 .nil)) (by decide +kernel)
private theorem p9941286899 : Nat.Prime 9941286899 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4970643449, 1)]) (.cons p2 (.cons p4970643449 .nil)) (by decide +kernel)
private theorem row24925 : Covered 24925 24926 :=
  one (certified_pair (j:=24925) (d:=465) p9941285969 p9941286899 (by decide +kernel))
private theorem p9767 : Nat.Prime 9767 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (257, 1)]) (.cons p2 (.cons p19 (.cons p257 .nil))) (by decide +kernel)
private theorem p9942083243 : Nat.Prime 9942083243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (13, 1), (17, 1), (47, 1), (9767, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p47 (.cons p9767 .nil)))))) (by decide +kernel)
private theorem p34457 : Nat.Prime 34457 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (73, 1)]) (.cons p2 (.cons p59 (.cons p73 .nil))) (by decide +kernel)
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p36067 : Nat.Prime 36067 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p6011 .nil))) (by decide +kernel)
private theorem p9942084953 : Nat.Prime 9942084953 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (34457, 1), (36067, 1)]) (.cons p2 (.cons p34457 (.cons p36067 .nil))) (by decide +kernel)
private theorem row24926 : Covered 24926 24927 :=
  one (certified_pair (j:=24926) (d:=855) p9942083243 p9942084953 (by decide +kernel))
private theorem p9942881521 : Nat.Prime 9942881521 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (13, 1), (281, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p281 (.cons p1031 .nil))))))) (by decide +kernel)
private theorem p69203 : Nat.Prime 69203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4943, 1)]) (.cons p2 (.cons p7 (.cons p4943 .nil))) (by decide +kernel)
private theorem p138407 : Nat.Prime 138407 :=
  certified_prime (a:=5) (f:=[(2, 1), (69203, 1)]) (.cons p2 (.cons p69203 .nil)) (by decide +kernel)
private theorem p9942882067 : Nat.Prime 9942882067 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (307, 1), (138407, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p307 (.cons p138407 .nil))))) (by decide +kernel)
private theorem row24927 : Covered 24927 24928 :=
  one (certified_pair (j:=24927) (d:=273) p9942881521 p9942882067 (by decide +kernel))
private theorem p47806151 : Nat.Prime 47806151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (137, 1), (997, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 (.cons p997 .nil))))) (by decide +kernel)
private theorem p95612303 : Nat.Prime 95612303 :=
  certified_prime (a:=5) (f:=[(2, 1), (47806151, 1)]) (.cons p2 (.cons p47806151 .nil)) (by decide +kernel)
private theorem p9943679513 : Nat.Prime 9943679513 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (95612303, 1)]) (.cons p2 (.cons p13 (.cons p95612303 .nil))) (by decide +kernel)
private theorem p994367953 : Nat.Prime 994367953 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (97, 1), (257, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p257 (.cons p277 .nil))))) (by decide +kernel)
private theorem p9943679531 : Nat.Prime 9943679531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (994367953, 1)]) (.cons p2 (.cons p5 (.cons p994367953 .nil))) (by decide +kernel)
private theorem row24928 : Covered 24928 24929 :=
  one (certified_pair (j:=24928) (d:=9) p9943679513 p9943679531 (by decide +kernel))
private theorem p54323 : Nat.Prime 54323 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (173, 1)]) (.cons p2 (.cons p157 (.cons p173 .nil))) (by decide +kernel)
private theorem p9944477027 : Nat.Prime 9944477027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (53, 1), (157, 1), (54323, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p157 (.cons p54323 .nil))))) (by decide +kernel)
private theorem p44394989 : Nat.Prime 44394989 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1), (8929, 1)]) (.cons p2 (.cons p11 (.cons p113 (.cons p8929 .nil)))) (by decide +kernel)
private theorem p9944477537 : Nat.Prime 9944477537 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (44394989, 1)]) (.cons p2 (.cons p7 (.cons p44394989 .nil))) (by decide +kernel)
private theorem row24929 : Covered 24929 24930 :=
  one (certified_pair (j:=24929) (d:=255) p9944477027 p9944477537 (by decide +kernel))
private theorem p78930751 : Nat.Prime 78930751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (19, 1), (29, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p9945274627 : Nat.Prime 9945274627 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (78930751, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p78930751 .nil)))) (by decide +kernel)
private theorem p7507 : Nat.Prime 7507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p5179831 : Nat.Prime 5179831 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (7507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p7507 .nil))))) (by decide +kernel)
private theorem p9945275521 : Nat.Prime 9945275521 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 7), (3, 1), (5, 1), (5179831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5179831 .nil)))) (by decide +kernel)
private theorem row24930 : Covered 24930 24931 :=
  one (certified_pair (j:=24930) (d:=447) p9945274627 p9945275521 (by decide +kernel))
private theorem p34259 : Nat.Prime 34259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2447, 1)]) (.cons p2 (.cons p7 (.cons p2447 .nil))) (by decide +kernel)
private theorem p1243259111 : Nat.Prime 1243259111 :=
  certified_prime (a:=31) (f:=[(2, 1), (5, 1), (19, 1), (191, 1), (34259, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p191 (.cons p34259 .nil))))) (by decide +kernel)
private theorem p9946072889 : Nat.Prime 9946072889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1243259111, 1)]) (.cons p2 (.cons p1243259111 .nil)) (by decide +kernel)
private theorem p38977 : Nat.Prime 38977 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p9946072907 : Nat.Prime 9946072907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (1657, 1), (38977, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1657 (.cons p38977 .nil))))) (by decide +kernel)
private theorem row24931 : Covered 24931 24932 :=
  one (certified_pair (j:=24931) (d:=9) p9946072889 p9946072907 (by decide +kernel))
private theorem p50543 : Nat.Prime 50543 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (683, 1)]) (.cons p2 (.cons p37 (.cons p683 .nil))) (by decide +kernel)
private theorem p1213033 : Nat.Prime 1213033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (50543, 1)]) (.cons p2 (.cons p3 (.cons p50543 .nil))) (by decide +kernel)
private theorem p9946870601 : Nat.Prime 9946870601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (41, 1), (1213033, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1213033 .nil)))) (by decide +kernel)
private theorem p16487 : Nat.Prime 16487 :=
  certified_prime (a:=5) (f:=[(2, 1), (8243, 1)]) (.cons p2 (.cons p8243 .nil)) (by decide +kernel)
private theorem p710490779 : Nat.Prime 710490779 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (743, 1), (16487, 1)]) (.cons p2 (.cons p29 (.cons p743 (.cons p16487 .nil)))) (by decide +kernel)
private theorem p9946870907 : Nat.Prime 9946870907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (710490779, 1)]) (.cons p2 (.cons p7 (.cons p710490779 .nil))) (by decide +kernel)
private theorem row24932 : Covered 24932 24933 :=
  one (certified_pair (j:=24932) (d:=153) p9946870601 p9946870907 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p9947667817 : Nat.Prime 9947667817 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (19, 1), (43, 1), (263, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p263 (.cons p643 .nil)))))) (by decide +kernel)
private theorem p236849273 : Nat.Prime 236849273 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (307, 1), (797, 1)]) (.cons p2 (.cons p11 (.cons p307 (.cons p797 .nil)))) (by decide +kernel)
private theorem p9947669467 : Nat.Prime 9947669467 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (236849273, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p236849273 .nil)))) (by decide +kernel)
private theorem row24933 : Covered 24933 24934 :=
  one (certified_pair (j:=24933) (d:=825) p9947667817 p9947669467 (by decide +kernel))
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9948465893 : Nat.Prime 9948465893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (29, 1), (79, 1), (3361, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p29 (.cons p79 (.cons p3361 .nil)))))) (by decide +kernel)
private theorem p5886667 : Nat.Prime 5886667 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (59, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 (.cons p241 .nil))))) (by decide +kernel)
private theorem p9948467231 : Nat.Prime 9948467231 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (13, 2), (5886667, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p5886667 .nil)))) (by decide +kernel)
private theorem row24934 : Covered 24934 24935 :=
  one (certified_pair (j:=24934) (d:=669) p9948465893 p9948467231 (by decide +kernel))
private theorem p25301 : Nat.Prime 25301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p9949264037 : Nat.Prime 9949264037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (2657, 1), (25301, 1)]) (.cons p2 (.cons p37 (.cons p2657 (.cons p25301 .nil)))) (by decide +kernel)
private theorem p15643 : Nat.Prime 15643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p2409023 : Nat.Prime 2409023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (15643, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p15643 .nil)))) (by decide +kernel)
private theorem p9949264991 : Nat.Prime 9949264991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (59, 1), (2409023, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p2409023 .nil))))) (by decide +kernel)
private theorem row24935 : Covered 24935 24936 :=
  one (certified_pair (j:=24935) (d:=477) p9949264037 p9949264991 (by decide +kernel))
private theorem p18426041 : Nat.Prime 18426041 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (277, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p1658343691 : Nat.Prime 1658343691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (18426041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18426041 .nil)))) (by decide +kernel)
private theorem p9950062147 : Nat.Prime 9950062147 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1658343691, 1)]) (.cons p2 (.cons p3 (.cons p1658343691 .nil))) (by decide +kernel)
private theorem p1177801 : Nat.Prime 1177801 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p151 .nil))))) (by decide +kernel)
private theorem p9950062849 : Nat.Prime 9950062849 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 8), (3, 1), (11, 1), (1177801, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1177801 .nil)))) (by decide +kernel)
private theorem row24936 : Covered 24936 24937 :=
  one (certified_pair (j:=24936) (d:=351) p9950062147 p9950062849 (by decide +kernel))
private theorem p7129 : Nat.Prime 7129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3721339 : Nat.Prime 3721339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (7129, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p7129 .nil)))) (by decide +kernel)
private theorem p9950860487 : Nat.Prime 9950860487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (191, 1), (3721339, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p3721339 .nil)))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p9950860541 : Nat.Prime 9950860541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (1901, 1), (3313, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p1901 (.cons p3313 .nil))))) (by decide +kernel)
private theorem row24937 : Covered 24937 24938 :=
  one (certified_pair (j:=24937) (d:=27) p9950860487 p9950860541 (by decide +kernel))
private theorem p55633 : Nat.Prime 55633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 .nil)))) (by decide +kernel)
private theorem p556331 : Nat.Prime 556331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (55633, 1)]) (.cons p2 (.cons p5 (.cons p55633 .nil))) (by decide +kernel)
private theorem p1112663 : Nat.Prime 1112663 :=
  certified_prime (a:=5) (f:=[(2, 1), (556331, 1)]) (.cons p2 (.cons p556331 .nil)) (by decide +kernel)
private theorem p95689019 : Nat.Prime 95689019 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (1112663, 1)]) (.cons p2 (.cons p43 (.cons p1112663 .nil))) (by decide +kernel)
private theorem p9951657977 : Nat.Prime 9951657977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (95689019, 1)]) (.cons p2 (.cons p13 (.cons p95689019 .nil))) (by decide +kernel)
private theorem p1831369 : Nat.Prime 1831369 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p991 .nil))))) (by decide +kernel)
private theorem p9951659147 : Nat.Prime 9951659147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (1831369, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p1831369 .nil))))) (by decide +kernel)
private theorem row24938 : Covered 24938 24939 :=
  one (certified_pair (j:=24938) (d:=585) p9951657977 p9951659147 (by decide +kernel))
private theorem p212987 : Nat.Prime 212987 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (977, 1)]) (.cons p2 (.cons p109 (.cons p977 .nil))) (by decide +kernel)
private theorem p150794797 : Nat.Prime 150794797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (212987, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p212987 .nil)))) (by decide +kernel)
private theorem p9952456603 : Nat.Prime 9952456603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (150794797, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p150794797 .nil)))) (by decide +kernel)
private theorem p22349 : Nat.Prime 22349 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (151, 1)]) (.cons p2 (.cons p37 (.cons p151 .nil))) (by decide +kernel)
private theorem p9952456681 : Nat.Prime 9952456681 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (1237, 1), (22349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1237 (.cons p22349 .nil))))) (by decide +kernel)
private theorem row24939 : Covered 24939 24940 :=
  one (certified_pair (j:=24939) (d:=39) p9952456603 p9952456681 (by decide +kernel))
private theorem p78779 : Nat.Prime 78779 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (331, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p331 .nil)))) (by decide +kernel)
private theorem p9953253977 : Nat.Prime 9953253977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (929, 1), (78779, 1)]) (.cons p2 (.cons p17 (.cons p929 (.cons p78779 .nil)))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p9953255531 : Nat.Prime 9953255531 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (757, 1), (32069, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p757 (.cons p32069 .nil))))) (by decide +kernel)
private theorem row24940 : Covered 24940 24941 :=
  one (certified_pair (j:=24940) (d:=777) p9953253977 p9953255531 (by decide +kernel))
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p9954052877 : Nat.Prime 9954052877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (149, 1), (2999, 1), (5569, 1)]) (.cons p2 (.cons p149 (.cons p2999 (.cons p5569 .nil)))) (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p1249 .nil))) (by decide +kernel)
private theorem p9954052919 : Nat.Prime 9954052919 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (19, 1), (67, 1), (313, 1), (12491, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p313 (.cons p12491 .nil))))) (by decide +kernel)
private theorem row24941 : Covered 24941 24942 :=
  one (certified_pair (j:=24941) (d:=21) p9954052877 p9954052919 (by decide +kernel))
private theorem p79537 : Nat.Prime 79537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p1657 .nil))) (by decide +kernel)
private theorem p9954850921 : Nat.Prime 9954850921 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (149, 1), (79537, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p149 (.cons p79537 .nil)))))) (by decide +kernel)
private theorem p178249 : Nat.Prime 178249 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p9268949 : Nat.Prime 9268949 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (178249, 1)]) (.cons p2 (.cons p13 (.cons p178249 .nil))) (by decide +kernel)
private theorem p9954851227 : Nat.Prime 9954851227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (179, 1), (9268949, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p9268949 .nil)))) (by decide +kernel)
private theorem row24942 : Covered 24942 24943 :=
  one (certified_pair (j:=24942) (d:=153) p9954850921 p9954851227 (by decide +kernel))
private theorem p56923 : Nat.Prime 56923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p179 .nil)))) (by decide +kernel)
private theorem p227693 : Nat.Prime 227693 :=
  certified_prime (a:=2) (f:=[(2, 2), (56923, 1)]) (.cons p2 (.cons p56923 .nil)) (by decide +kernel)
private theorem p9955648733 : Nat.Prime 9955648733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (643, 1), (227693, 1)]) (.cons p2 (.cons p17 (.cons p643 (.cons p227693 .nil)))) (by decide +kernel)
private theorem p258119 : Nat.Prime 258119 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (103, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p179 .nil)))) (by decide +kernel)
private theorem p9955649831 : Nat.Prime 9955649831 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (29, 1), (258119, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p29 (.cons p258119 .nil)))))) (by decide +kernel)
private theorem row24943 : Covered 24943 24944 :=
  one (certified_pair (j:=24943) (d:=549) p9955648733 p9955649831 (by decide +kernel))
private theorem p9956447201 : Nat.Prime 9956447201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 2), (7, 2), (499, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p499 (.cons p509 .nil))))) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p1260629 : Nat.Prime 1260629 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (2789, 1)]) (.cons p2 (.cons p113 (.cons p2789 .nil))) (by decide +kernel)
private theorem p9956447843 : Nat.Prime 9956447843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (359, 1), (1260629, 1)]) (.cons p2 (.cons p11 (.cons p359 (.cons p1260629 .nil)))) (by decide +kernel)
private theorem row24944 : Covered 24944 24945 :=
  one (certified_pair (j:=24944) (d:=321) p9956447201 p9956447843 (by decide +kernel))
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p18077 : Nat.Prime 18077 :=
  certified_prime (a:=2) (f:=[(2, 2), (4519, 1)]) (.cons p2 (.cons p4519 .nil)) (by decide +kernel)
private theorem p9957245449 : Nat.Prime 9957245449 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (59, 1), (389, 1), (18077, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p389 (.cons p18077 .nil))))) (by decide +kernel)
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p9957246139 : Nat.Prime 9957246139 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (67, 1), (109, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p109 (.cons p3607 .nil)))))) (by decide +kernel)
private theorem row24945 : Covered 24945 24946 :=
  one (certified_pair (j:=24945) (d:=345) p9957245449 p9957246139 (by decide +kernel))
private theorem p36877 : Nat.Prime 36877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p135017 : Nat.Prime 135017 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2411, 1)]) (.cons p2 (.cons p7 (.cons p2411 .nil))) (by decide +kernel)
private theorem p9958043819 : Nat.Prime 9958043819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (36877, 1), (135017, 1)]) (.cons p2 (.cons p36877 (.cons p135017 .nil))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p13337 : Nat.Prime 13337 :=
  certified_prime (a:=3) (f:=[(2, 3), (1667, 1)]) (.cons p2 (.cons p1667 .nil)) (by decide +kernel)
private theorem p9958044377 : Nat.Prime 9958044377 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 1), (67, 1), (199, 1), (13337, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p199 (.cons p13337 .nil))))) (by decide +kernel)
private theorem row24946 : Covered 24946 24947 :=
  one (certified_pair (j:=24946) (d:=279) p9958043819 p9958044377 (by decide +kernel))
private theorem p334751 : Nat.Prime 334751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (13, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p9958842251 : Nat.Prime 9958842251 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 3), (7, 1), (17, 1), (334751, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p334751 .nil))))) (by decide +kernel)
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p4352641 : Nat.Prime 4352641 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (5, 1), (2267, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2267 .nil)))) (by decide +kernel)
private theorem p1244855327 : Nat.Prime 1244855327 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (4352641, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p4352641 .nil)))) (by decide +kernel)
private theorem p9958842617 : Nat.Prime 9958842617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1244855327, 1)]) (.cons p2 (.cons p1244855327 .nil)) (by decide +kernel)
private theorem row24947 : Covered 24947 24948 :=
  one (certified_pair (j:=24947) (d:=183) p9958842251 p9958842617 (by decide +kernel))
private theorem p262151 : Nat.Prime 262151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (7, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 .nil)))) (by decide +kernel)
private theorem p9959640793 : Nat.Prime 9959640793 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 1), (1583, 1), (262151, 1)]) (.cons p2 (.cons p3 (.cons p1583 (.cons p262151 .nil)))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p9959640811 : Nat.Prime 9959640811 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1), (1091, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p1091 (.cons p1499 .nil))))))) (by decide +kernel)
private theorem row24948 : Covered 24948 24949 :=
  one (certified_pair (j:=24948) (d:=9) p9959640793 p9959640811 (by decide +kernel))
private theorem p292954093 : Nat.Prime 292954093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (277, 1), (2843, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p277 (.cons p2843 .nil))))) (by decide +kernel)
private theorem p9960439163 : Nat.Prime 9960439163 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (292954093, 1)]) (.cons p2 (.cons p17 (.cons p292954093 .nil))) (by decide +kernel)
private theorem p5101 : Nat.Prime 5101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p550909 : Nat.Prime 550909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5101, 1)]) (.cons p2 (.cons p3 (.cons p5101 .nil))) (by decide +kernel)
private theorem p2203637 : Nat.Prime 2203637 :=
  certified_prime (a:=2) (f:=[(2, 2), (550909, 1)]) (.cons p2 (.cons p550909 .nil)) (by decide +kernel)
private theorem p9960439241 : Nat.Prime 9960439241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (113, 1), (2203637, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p2203637 .nil)))) (by decide +kernel)
private theorem row24949 : Covered 24949 24950 :=
  one (certified_pair (j:=24949) (d:=39) p9960439163 p9960439241 (by decide +kernel))
private theorem p2262889 : Nat.Prime 2262889 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (53, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p593 .nil)))) (by decide +kernel)
private theorem p9961237379 : Nat.Prime 9961237379 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (71, 1), (2262889, 1)]) (.cons p2 (.cons p31 (.cons p71 (.cons p2262889 .nil)))) (by decide +kernel)
private theorem p87539 : Nat.Prime 87539 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (173, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p173 .nil)))) (by decide +kernel)
private theorem p9961237889 : Nat.Prime 9961237889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (7, 1), (127, 1), (87539, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p87539 .nil)))) (by decide +kernel)
private theorem row24950 : Covered 24950 24951 :=
  one (certified_pair (j:=24950) (d:=255) p9961237379 p9961237889 (by decide +kernel))
private theorem p16087 : Nat.Prime 16087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 .nil)))) (by decide +kernel)
private theorem p1660339271 : Nat.Prime 1660339271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (10321, 1), (16087, 1)]) (.cons p2 (.cons p5 (.cons p10321 (.cons p16087 .nil)))) (by decide +kernel)
private theorem p9962035627 : Nat.Prime 9962035627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1660339271, 1)]) (.cons p2 (.cons p3 (.cons p1660339271 .nil))) (by decide +kernel)
private theorem p20929 : Nat.Prime 20929 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p9962036569 : Nat.Prime 9962036569 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 2), (11, 1), (601, 1), (20929, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p601 (.cons p20929 .nil))))) (by decide +kernel)
private theorem row24951 : Covered 24951 24952 :=
  one (certified_pair (j:=24951) (d:=471) p9962035627 p9962036569 (by decide +kernel))
private theorem p22567 : Nat.Prime 22567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3761, 1)]) (.cons p2 (.cons p3 (.cons p3761 .nil))) (by decide +kernel)
private theorem p9962834027 : Nat.Prime 9962834027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (71, 1), (3109, 1), (22567, 1)]) (.cons p2 (.cons p71 (.cons p3109 (.cons p22567 .nil)))) (by decide +kernel)
private theorem p8588651 : Nat.Prime 8588651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (53, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p463 .nil))))) (by decide +kernel)
private theorem p9962835161 : Nat.Prime 9962835161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (8588651, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p8588651 .nil)))) (by decide +kernel)
private theorem row24952 : Covered 24952 24953 :=
  one (certified_pair (j:=24952) (d:=567) p9962834027 p9962835161 (by decide +kernel))
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p58609601 : Nat.Prime 58609601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (7, 1), (5233, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5233 .nil)))) (by decide +kernel)
private theorem p9963632171 : Nat.Prime 9963632171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (58609601, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p58609601 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p15647 : Nat.Prime 15647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7823, 1)]) (.cons p2 (.cons p7823 .nil)) (by decide +kernel)
private theorem p9963634073 : Nat.Prime 9963634073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (83, 1), (137, 1), (15647, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p137 (.cons p15647 .nil))))) (by decide +kernel)
private theorem row24953 : Covered 24953 24954 :=
  one (certified_pair (j:=24953) (d:=951) p9963632171 p9963634073 (by decide +kernel))
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p9964431637 : Nat.Prime 9964431637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (109, 1), (1223, 1), (6229, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1223 (.cons p6229 .nil))))) (by decide +kernel)
private theorem p15859 : Nat.Prime 15859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (881, 1)]) (.cons p2 (.cons p3 (.cons p881 .nil))) (by decide +kernel)
private theorem p9964431727 : Nat.Prime 9964431727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (157, 1), (15859, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p157 (.cons p15859 .nil)))))) (by decide +kernel)
private theorem row24954 : Covered 24954 24955 :=
  one (certified_pair (j:=24954) (d:=45) p9964431637 p9964431727 (by decide +kernel))
private theorem p23117 : Nat.Prime 23117 :=
  certified_prime (a:=2) (f:=[(2, 2), (5779, 1)]) (.cons p2 (.cons p5779 .nil)) (by decide +kernel)
private theorem p9965230127 : Nat.Prime 9965230127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (67, 1), (3217, 1), (23117, 1)]) (.cons p2 (.cons p67 (.cons p3217 (.cons p23117 .nil)))) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p170813 : Nat.Prime 170813 :=
  certified_prime (a:=2) (f:=[(2, 2), (42703, 1)]) (.cons p2 (.cons p42703 .nil)) (by decide +kernel)
private theorem p9965230421 : Nat.Prime 9965230421 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (2917, 1), (170813, 1)]) (.cons p2 (.cons p5 (.cons p2917 (.cons p170813 .nil)))) (by decide +kernel)
private theorem row24955 : Covered 24955 24956 :=
  one (certified_pair (j:=24955) (d:=147) p9965230127 p9965230421 (by decide +kernel))
private theorem p46619 : Nat.Prime 46619 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p2890379 : Nat.Prime 2890379 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (46619, 1)]) (.cons p2 (.cons p31 (.cons p46619 .nil))) (by decide +kernel)
private theorem p5780759 : Nat.Prime 5780759 :=
  certified_prime (a:=17) (f:=[(2, 1), (2890379, 1)]) (.cons p2 (.cons p2890379 .nil)) (by decide +kernel)
private theorem p9966028517 : Nat.Prime 9966028517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (431, 1), (5780759, 1)]) (.cons p2 (.cons p431 (.cons p5780759 .nil))) (by decide +kernel)
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p23743 : Nat.Prime 23743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1319, 1)]) (.cons p2 (.cons p3 (.cons p1319 .nil))) (by decide +kernel)
private theorem p9966029279 : Nat.Prime 9966029279 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (29, 1), (7237, 1), (23743, 1)]) (.cons p2 (.cons p29 (.cons p7237 (.cons p23743 .nil)))) (by decide +kernel)
private theorem row24956 : Covered 24956 24957 :=
  one (certified_pair (j:=24956) (d:=381) p9966028517 p9966029279 (by decide +kernel))
private theorem p52237 : Nat.Prime 52237 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p1253689 : Nat.Prime 1253689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (52237, 1)]) (.cons p2 (.cons p3 (.cons p52237 .nil))) (by decide +kernel)
private theorem p9966827551 : Nat.Prime 9966827551 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (53, 1), (1253689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p1253689 .nil))))) (by decide +kernel)
private theorem p9966827557 : Nat.Prime 9966827557 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 2), (7, 2), (2377, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2377 .nil)))) (by decide +kernel)
private theorem row24957 : Covered 24957 24958 :=
  one (certified_pair (j:=24957) (d:=3) p9966827551 p9966827557 (by decide +kernel))
private theorem p9631 : Nat.Prime 9631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p3351589 : Nat.Prime 3351589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (9631, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p9631 .nil)))) (by decide +kernel)
private theorem p9967625687 : Nat.Prime 9967625687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1487, 1), (3351589, 1)]) (.cons p2 (.cons p1487 (.cons p3351589 .nil))) (by decide +kernel)
private theorem p9967626797 : Nat.Prime 9967626797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (167, 1), (499, 1), (1759, 1)]) (.cons p2 (.cons p17 (.cons p167 (.cons p499 (.cons p1759 .nil))))) (by decide +kernel)
private theorem row24958 : Covered 24958 24959 :=
  one (certified_pair (j:=24958) (d:=555) p9967625687 p9967626797 (by decide +kernel))
private theorem p2590547 : Nat.Prime 2590547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (47, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p47 (.cons p127 .nil))))) (by decide +kernel)
private theorem p9968424857 : Nat.Prime 9968424857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (37, 1), (2590547, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p2590547 .nil)))) (by decide +kernel)
private theorem p30577991 : Nat.Prime 30577991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (997, 1), (3067, 1)]) (.cons p2 (.cons p5 (.cons p997 (.cons p3067 .nil)))) (by decide +kernel)
private theorem p9968425067 : Nat.Prime 9968425067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (163, 1), (30577991, 1)]) (.cons p2 (.cons p163 (.cons p30577991 .nil))) (by decide +kernel)
private theorem row24959 : Covered 24959 24960 :=
  one (certified_pair (j:=24959) (d:=105) p9968424857 p9968425067 (by decide +kernel))
private theorem p15259 : Nat.Prime 15259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p2543 .nil))) (by decide +kernel)
private theorem p9969223507 : Nat.Prime 9969223507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (521, 1), (15259, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p521 (.cons p15259 .nil)))))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p186271 : Nat.Prime 186271 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p887 .nil))))) (by decide +kernel)
private theorem p9969223921 : Nat.Prime 9969223921 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (223, 1), (186271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 (.cons p186271 .nil))))) (by decide +kernel)
private theorem row24960 : Covered 24960 24961 :=
  one (certified_pair (j:=24960) (d:=207) p9969223507 p9969223921 (by decide +kernel))
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p25189 : Nat.Prime 25189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p2099 .nil))) (by decide +kernel)
private theorem p705293 : Nat.Prime 705293 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (25189, 1)]) (.cons p2 (.cons p7 (.cons p25189 .nil))) (by decide +kernel)
private theorem p80403403 : Nat.Prime 80403403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (705293, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p705293 .nil)))) (by decide +kernel)
private theorem p9970021973 : Nat.Prime 9970021973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (80403403, 1)]) (.cons p2 (.cons p31 (.cons p80403403 .nil))) (by decide +kernel)
private theorem p4839817 : Nat.Prime 4839817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (421, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p479 .nil)))) (by decide +kernel)
private theorem p4985011511 : Nat.Prime 4985011511 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (103, 1), (4839817, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p4839817 .nil)))) (by decide +kernel)
private theorem p9970023023 : Nat.Prime 9970023023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4985011511, 1)]) (.cons p2 (.cons p4985011511 .nil)) (by decide +kernel)
private theorem row24961 : Covered 24961 24962 :=
  one (certified_pair (j:=24961) (d:=525) p9970021973 p9970023023 (by decide +kernel))
private theorem p11939 : Nat.Prime 11939 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (127, 1)]) (.cons p2 (.cons p47 (.cons p127 .nil))) (by decide +kernel)
private theorem p23879 : Nat.Prime 23879 :=
  certified_prime (a:=7) (f:=[(2, 1), (11939, 1)]) (.cons p2 (.cons p11939 .nil)) (by decide +kernel)
private theorem p6638363 : Nat.Prime 6638363 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (23879, 1)]) (.cons p2 (.cons p139 (.cons p23879 .nil))) (by decide +kernel)
private theorem p9970821227 : Nat.Prime 9970821227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (751, 1), (6638363, 1)]) (.cons p2 (.cons p751 (.cons p6638363 .nil))) (by decide +kernel)
private theorem p402049 : Nat.Prime 402049 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 2), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p1608197 : Nat.Prime 1608197 :=
  certified_prime (a:=2) (f:=[(2, 2), (402049, 1)]) (.cons p2 (.cons p402049 .nil)) (by decide +kernel)
private theorem p9970821401 : Nat.Prime 9970821401 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (31, 1), (1608197, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1608197 .nil)))) (by decide +kernel)
private theorem row24962 : Covered 24962 24963 :=
  one (certified_pair (j:=24962) (d:=87) p9970821227 p9970821401 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p1661936671 : Nat.Prime 1661936671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (43, 2), (3329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p3329 .nil))))) (by decide +kernel)
private theorem p9971620027 : Nat.Prime 9971620027 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (1661936671, 1)]) (.cons p2 (.cons p3 (.cons p1661936671 .nil))) (by decide +kernel)
private theorem p27773 : Nat.Prime 27773 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (131, 1)]) (.cons p2 (.cons p53 (.cons p131 .nil))) (by decide +kernel)
private theorem p4721411 : Nat.Prime 4721411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (27773, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p27773 .nil)))) (by decide +kernel)
private theorem p37771289 : Nat.Prime 37771289 :=
  certified_prime (a:=3) (f:=[(2, 3), (4721411, 1)]) (.cons p2 (.cons p4721411 .nil)) (by decide +kernel)
private theorem p9971620297 : Nat.Prime 9971620297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (37771289, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37771289 .nil)))) (by decide +kernel)
private theorem row24963 : Covered 24963 24964 :=
  one (certified_pair (j:=24963) (d:=135) p9971620027 p9971620297 (by decide +kernel))
private theorem p151681 : Nat.Prime 151681 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p9972419027 : Nat.Prime 9972419027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (71, 1), (463, 1), (151681, 1)]) (.cons p2 (.cons p71 (.cons p463 (.cons p151681 .nil)))) (by decide +kernel)
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p623276191 : Nat.Prime 623276191 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (73, 1), (4993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p73 (.cons p4993 .nil)))))) (by decide +kernel)
private theorem p9972419057 : Nat.Prime 9972419057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (623276191, 1)]) (.cons p2 (.cons p623276191 .nil)) (by decide +kernel)
private theorem row24964 : Covered 24964 24965 :=
  one (certified_pair (j:=24964) (d:=15) p9972419027 p9972419057 (by decide +kernel))
private theorem p9973216961 : Nat.Prime 9973216961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (7, 2), (61, 1), (10427, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p10427 .nil))))) (by decide +kernel)
private theorem p20753 : Nat.Prime 20753 :=
  certified_prime (a:=3) (f:=[(2, 4), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p41507 : Nat.Prime 41507 :=
  certified_prime (a:=2) (f:=[(2, 1), (20753, 1)]) (.cons p2 (.cons p20753 .nil)) (by decide +kernel)
private theorem p9973218947 : Nat.Prime 9973218947 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (191, 1), (41507, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p191 (.cons p41507 .nil))))) (by decide +kernel)
private theorem row24965 : Covered 24965 24966 :=
  one (certified_pair (j:=24965) (d:=993) p9973216961 p9973218947 (by decide +kernel))
private theorem p16623361 : Nat.Prime 16623361 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 3), (5, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p1662336101 : Nat.Prime 1662336101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (16623361, 1)]) (.cons p2 (.cons p5 (.cons p16623361 .nil))) (by decide +kernel)
private theorem p9974016607 : Nat.Prime 9974016607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1662336101, 1)]) (.cons p2 (.cons p3 (.cons p1662336101 .nil))) (by decide +kernel)
private theorem p49307 : Nat.Prime 49307 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (277, 1)]) (.cons p2 (.cons p89 (.cons p277 .nil))) (by decide +kernel)
private theorem p9974017189 : Nat.Prime 9974017189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 3), (1873, 1), (49307, 1)]) (.cons p2 (.cons p3 (.cons p1873 (.cons p49307 .nil)))) (by decide +kernel)
private theorem row24966 : Covered 24966 24967 :=
  one (certified_pair (j:=24966) (d:=291) p9974016607 p9974017189 (by decide +kernel))
private theorem p9974815751 : Nat.Prime 9974815751 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 3), (31, 1), (479, 1), (2687, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p479 (.cons p2687 .nil))))) (by decide +kernel)
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p13552739 : Nat.Prime 13552739 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (83, 1), (4297, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p4297 .nil)))) (by decide +kernel)
private theorem p108421913 : Nat.Prime 108421913 :=
  certified_prime (a:=3) (f:=[(2, 3), (13552739, 1)]) (.cons p2 (.cons p13552739 .nil)) (by decide +kernel)
private theorem p9974815997 : Nat.Prime 9974815997 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (23, 1), (108421913, 1)]) (.cons p2 (.cons p23 (.cons p108421913 .nil))) (by decide +kernel)
private theorem row24967 : Covered 24967 24968 :=
  one (certified_pair (j:=24967) (d:=123) p9974815751 p9974815997 (by decide +kernel))
private theorem p43177 : Nat.Prime 43177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p32814521 : Nat.Prime 32814521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (43177, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43177 .nil)))) (by decide +kernel)
private theorem p262516169 : Nat.Prime 262516169 :=
  certified_prime (a:=3) (f:=[(2, 3), (32814521, 1)]) (.cons p2 (.cons p32814521 .nil)) (by decide +kernel)
private theorem p9975614423 : Nat.Prime 9975614423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (262516169, 1)]) (.cons p2 (.cons p19 (.cons p262516169 .nil))) (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p162947 : Nat.Prime 162947 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (103, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p113 .nil)))) (by decide +kernel)
private theorem p9975615341 : Nat.Prime 9975615341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (3061, 1), (162947, 1)]) (.cons p2 (.cons p5 (.cons p3061 (.cons p162947 .nil)))) (by decide +kernel)
private theorem row24968 : Covered 24968 24969 :=
  one (certified_pair (j:=24968) (d:=459) p9975614423 p9975615341 (by decide +kernel))
private theorem p26119 : Nat.Prime 26119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p9976413241 : Nat.Prime 9976413241 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (1061, 1), (26119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1061 (.cons p26119 .nil))))) (by decide +kernel)
private theorem p7027 : Nat.Prime 7027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p9976414603 : Nat.Prime 9976414603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (439, 1), (7027, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p439 (.cons p7027 .nil)))))) (by decide +kernel)
private theorem row24969 : Covered 24969 24970 :=
  one (certified_pair (j:=24969) (d:=681) p9976413241 p9976414603 (by decide +kernel))
private theorem p4988606393 : Nat.Prime 4988606393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (11, 2), (461, 1), (1597, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p461 (.cons p1597 .nil))))) (by decide +kernel)
private theorem p9977212787 : Nat.Prime 9977212787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4988606393, 1)]) (.cons p2 (.cons p4988606393 .nil)) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p26339 : Nat.Prime 26339 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1013, 1)]) (.cons p2 (.cons p13 (.cons p1013 .nil))) (by decide +kernel)
private theorem p9977213201 : Nat.Prime 9977213201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (947, 1), (26339, 1)]) (.cons p2 (.cons p5 (.cons p947 (.cons p26339 .nil)))) (by decide +kernel)
private theorem row24970 : Covered 24970 24971 :=
  one (certified_pair (j:=24970) (d:=207) p9977212787 p9977213201 (by decide +kernel))
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p9337 : Nat.Prime 9337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p389 .nil))) (by decide +kernel)
private theorem p93371 : Nat.Prime 93371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (9337, 1)]) (.cons p2 (.cons p5 (.cons p9337 .nil))) (by decide +kernel)
private theorem p746969 : Nat.Prime 746969 :=
  certified_prime (a:=3) (f:=[(2, 3), (93371, 1)]) (.cons p2 (.cons p93371 .nil)) (by decide +kernel)
private theorem p9978011903 : Nat.Prime 9978011903 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6679, 1), (746969, 1)]) (.cons p2 (.cons p6679 (.cons p746969 .nil))) (by decide +kernel)
private theorem p14779 : Nat.Prime 14779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (821, 1)]) (.cons p2 (.cons p3 (.cons p821 .nil))) (by decide +kernel)
private theorem p9978012293 : Nat.Prime 9978012293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (2767, 1), (14779, 1)]) (.cons p2 (.cons p61 (.cons p2767 (.cons p14779 .nil)))) (by decide +kernel)
private theorem row24971 : Covered 24971 24972 :=
  one (certified_pair (j:=24971) (d:=195) p9978011903 p9978012293 (by decide +kernel))
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p11879537 : Nat.Prime 11879537 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1), (3847, 1)]) (.cons p2 (.cons p193 (.cons p3847 .nil))) (by decide +kernel)
private theorem p9978811081 : Nat.Prime 9978811081 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11879537, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11879537 .nil))))) (by decide +kernel)
private theorem p13095553 : Nat.Prime 13095553 :=
  certified_prime (a:=17) (f:=[(2, 7), (3, 1), (67, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p509 .nil)))) (by decide +kernel)
private theorem p9978811387 : Nat.Prime 9978811387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (13095553, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p13095553 .nil)))) (by decide +kernel)
private theorem row24972 : Covered 24972 24973 :=
  one (certified_pair (j:=24972) (d:=153) p9978811081 p9978811387 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4004659 : Nat.Prime 4004659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (37, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p859 .nil))))) (by decide +kernel)
private theorem p712829303 : Nat.Prime 712829303 :=
  certified_prime (a:=5) (f:=[(2, 1), (89, 1), (4004659, 1)]) (.cons p2 (.cons p89 (.cons p4004659 .nil))) (by decide +kernel)
private theorem p9979610243 : Nat.Prime 9979610243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (712829303, 1)]) (.cons p2 (.cons p7 (.cons p712829303 .nil))) (by decide +kernel)
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p9979610561 : Nat.Prime 9979610561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (5209, 1), (5987, 1)]) (.cons p2 (.cons p5 (.cons p5209 (.cons p5987 .nil)))) (by decide +kernel)
private theorem row24973 : Covered 24973 24974 :=
  one (certified_pair (j:=24973) (d:=159) p9979610243 p9979610561 (by decide +kernel))
private theorem p224299 : Nat.Prime 224299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p733 .nil)))) (by decide +kernel)
private theorem p24224293 : Nat.Prime 24224293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (224299, 1)]) (.cons p2 (.cons p3 (.cons p224299 .nil))) (by decide +kernel)
private theorem p9980408717 : Nat.Prime 9980408717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (103, 1), (24224293, 1)]) (.cons p2 (.cons p103 (.cons p24224293 .nil))) (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p58013 : Nat.Prime 58013 :=
  certified_prime (a:=2) (f:=[(2, 2), (14503, 1)]) (.cons p2 (.cons p14503 .nil)) (by decide +kernel)
private theorem p116027 : Nat.Prime 116027 :=
  certified_prime (a:=2) (f:=[(2, 1), (58013, 1)]) (.cons p2 (.cons p58013 .nil)) (by decide +kernel)
private theorem p9980410487 : Nat.Prime 9980410487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (1049, 1), (116027, 1)]) (.cons p2 (.cons p41 (.cons p1049 (.cons p116027 .nil)))) (by decide +kernel)
private theorem row24974 : Covered 24974 24975 :=
  one (certified_pair (j:=24974) (d:=885) p9980408717 p9980410487 (by decide +kernel))
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p9981208669 : Nat.Prime 9981208669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (89, 1), (107, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p89 (.cons p107 (.cons p4597 .nil)))))) (by decide +kernel)
private theorem p429521 : Nat.Prime 429521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p59 .nil))))) (by decide +kernel)
private theorem p9981208999 : Nat.Prime 9981208999 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (1291, 1), (429521, 1)]) (.cons p2 (.cons p3 (.cons p1291 (.cons p429521 .nil)))) (by decide +kernel)
private theorem row24975 : Covered 24975 24976 :=
  one (certified_pair (j:=24975) (d:=165) p9981208669 p9981208999 (by decide +kernel))
private theorem p18149 : Nat.Prime 18149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (349, 1)]) (.cons p2 (.cons p13 (.cons p349 .nil))) (by decide +kernel)
private theorem p36299 : Nat.Prime 36299 :=
  certified_prime (a:=2) (f:=[(2, 1), (18149, 1)]) (.cons p2 (.cons p18149 .nil)) (by decide +kernel)
private theorem p9982007207 : Nat.Prime 9982007207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (359, 1), (383, 1), (36299, 1)]) (.cons p2 (.cons p359 (.cons p383 (.cons p36299 .nil)))) (by decide +kernel)
private theorem p17957 : Nat.Prime 17957 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 2)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p19853 : Nat.Prime 19853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (709, 1)]) (.cons p2 (.cons p7 (.cons p709 .nil))) (by decide +kernel)
private theorem p9982008989 : Nat.Prime 9982008989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (17957, 1), (19853, 1)]) (.cons p2 (.cons p7 (.cons p17957 (.cons p19853 .nil)))) (by decide +kernel)
private theorem row24976 : Covered 24976 24977 :=
  one (certified_pair (j:=24976) (d:=891) p9982007207 p9982008989 (by decide +kernel))
private theorem p2495701729 : Nat.Prime 2495701729 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 2), (13, 1), (17, 1), (113, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p113 (.cons p347 .nil)))))) (by decide +kernel)
private theorem p9982806917 : Nat.Prime 9982806917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2495701729, 1)]) (.cons p2 (.cons p2495701729 .nil)) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p17977 : Nat.Prime 17977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 .nil)))) (by decide +kernel)
private theorem p9982807871 : Nat.Prime 9982807871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (7933, 1), (17977, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7933 (.cons p17977 .nil))))) (by decide +kernel)
private theorem row24977 : Covered 24977 24978 :=
  one (certified_pair (j:=24977) (d:=477) p9982806917 p9982807871 (by decide +kernel))
private theorem p1225283 : Nat.Prime 1225283 :=
  certified_prime (a:=2) (f:=[(2, 1), (479, 1), (1279, 1)]) (.cons p2 (.cons p479 (.cons p1279 .nil))) (by decide +kernel)
private theorem p17153963 : Nat.Prime 17153963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1225283, 1)]) (.cons p2 (.cons p7 (.cons p1225283 .nil))) (by decide +kernel)
private theorem p9983606467 : Nat.Prime 9983606467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (97, 1), (17153963, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p17153963 .nil)))) (by decide +kernel)
private theorem p12569 : Nat.Prime 12569 :=
  certified_prime (a:=3) (f:=[(2, 3), (1571, 1)]) (.cons p2 (.cons p1571 .nil)) (by decide +kernel)
private theorem p9983606977 : Nat.Prime 9983606977 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 2), (7, 1), (197, 1), (12569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 (.cons p12569 .nil))))) (by decide +kernel)
private theorem row24978 : Covered 24978 24979 :=
  one (certified_pair (j:=24978) (d:=255) p9983606467 p9983606977 (by decide +kernel))
private theorem p58787 : Nat.Prime 58787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p470297 : Nat.Prime 470297 :=
  certified_prime (a:=3) (f:=[(2, 3), (58787, 1)]) (.cons p2 (.cons p58787 .nil)) (by decide +kernel)
private theorem p9984405311 : Nat.Prime 9984405311 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (193, 1), (470297, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p193 (.cons p470297 .nil))))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p219979 : Nat.Prime 219979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p101 .nil)))) (by decide +kernel)
private theorem p9984406853 : Nat.Prime 9984406853 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (1621, 1), (219979, 1)]) (.cons p2 (.cons p7 (.cons p1621 (.cons p219979 .nil)))) (by decide +kernel)
private theorem row24979 : Covered 24979 24980 :=
  one (certified_pair (j:=24979) (d:=771) p9984405311 p9984406853 (by decide +kernel))
private theorem p19727 : Nat.Prime 19727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1409, 1)]) (.cons p2 (.cons p7 (.cons p1409 .nil))) (by decide +kernel)
private theorem p512903 : Nat.Prime 512903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19727, 1)]) (.cons p2 (.cons p13 (.cons p19727 .nil))) (by decide +kernel)
private theorem p1025807 : Nat.Prime 1025807 :=
  certified_prime (a:=5) (f:=[(2, 1), (512903, 1)]) (.cons p2 (.cons p512903 .nil)) (by decide +kernel)
private theorem p9985205339 : Nat.Prime 9985205339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (157, 1), (1025807, 1)]) (.cons p2 (.cons p31 (.cons p157 (.cons p1025807 .nil)))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p9985205609 : Nat.Prime 9985205609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (97, 1), (821, 1), (2239, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p821 (.cons p2239 .nil))))) (by decide +kernel)
private theorem row24980 : Covered 24980 24981 :=
  one (certified_pair (j:=24980) (d:=135) p9985205339 p9985205609 (by decide +kernel))
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p43973 : Nat.Prime 43973 :=
  certified_prime (a:=2) (f:=[(2, 2), (10993, 1)]) (.cons p2 (.cons p10993 .nil)) (by decide +kernel)
private theorem p9986004463 : Nat.Prime 9986004463 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (5407, 1), (43973, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5407 (.cons p43973 .nil))))) (by decide +kernel)
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p394579 : Nat.Prime 394579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7307, 1)]) (.cons p2 (.cons p3 (.cons p7307 .nil))) (by decide +kernel)
private theorem p9986005333 : Nat.Prime 9986005333 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (37, 1), (394579, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p394579 .nil))))) (by decide +kernel)
private theorem row24981 : Covered 24981 24982 :=
  one (certified_pair (j:=24981) (d:=435) p9986004463 p9986005333 (by decide +kernel))
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p2555477 : Nat.Prime 2555477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (8297, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p8297 .nil)))) (by decide +kernel)
private theorem p9986804117 : Nat.Prime 9986804117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (977, 1), (2555477, 1)]) (.cons p2 (.cons p977 (.cons p2555477 .nil))) (by decide +kernel)
private theorem p7477 : Nat.Prime 7477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p19081 : Nat.Prime 19081 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p9986804591 : Nat.Prime 9986804591 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (7477, 1), (19081, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7477 (.cons p19081 .nil))))) (by decide +kernel)
private theorem row24982 : Covered 24982 24983 :=
  one (certified_pair (j:=24982) (d:=237) p9986804117 p9986804591 (by decide +kernel))
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p9987603671 : Nat.Prime 9987603671 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (157, 1), (167, 1), (3463, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p157 (.cons p167 (.cons p3463 .nil)))))) (by decide +kernel)
private theorem p2382539 : Nat.Prime 2382539 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (61, 1), (331, 1)]) (.cons p2 (.cons p59 (.cons p61 (.cons p331 .nil)))) (by decide +kernel)
private theorem p19060313 : Nat.Prime 19060313 :=
  certified_prime (a:=3) (f:=[(2, 3), (2382539, 1)]) (.cons p2 (.cons p2382539 .nil)) (by decide +kernel)
private theorem p9987604013 : Nat.Prime 9987604013 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (131, 1), (19060313, 1)]) (.cons p2 (.cons p131 (.cons p19060313 .nil))) (by decide +kernel)
private theorem row24983 : Covered 24983 24984 :=
  one (certified_pair (j:=24983) (d:=171) p9987603671 p9987604013 (by decide +kernel))
private theorem p2391859 : Nat.Prime 2391859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p463 .nil))))) (by decide +kernel)
private theorem p554911289 : Nat.Prime 554911289 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (2391859, 1)]) (.cons p2 (.cons p29 (.cons p2391859 .nil))) (by decide +kernel)
private theorem p9988403203 : Nat.Prime 9988403203 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (554911289, 1)]) (.cons p2 (.cons p3 (.cons p554911289 .nil))) (by decide +kernel)
private theorem p9988403521 : Nat.Prime 9988403521 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (61, 1), (281, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p281 (.cons p607 .nil)))))) (by decide +kernel)
private theorem row24984 : Covered 24984 24985 :=
  one (certified_pair (j:=24984) (d:=159) p9988403203 p9988403521 (by decide +kernel))
private theorem p436591 : Nat.Prime 436591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p22702733 : Nat.Prime 22702733 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (436591, 1)]) (.cons p2 (.cons p13 (.cons p436591 .nil))) (by decide +kernel)
private theorem p9989202521 : Nat.Prime 9989202521 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (22702733, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p22702733 .nil)))) (by decide +kernel)
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p14551 : Nat.Prime 14551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1248650413 : Nat.Prime 1248650413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7151, 1), (14551, 1)]) (.cons p2 (.cons p3 (.cons p7151 (.cons p14551 .nil)))) (by decide +kernel)
private theorem p4994601653 : Nat.Prime 4994601653 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1248650413, 1)]) (.cons p2 (.cons p1248650413 .nil)) (by decide +kernel)
private theorem p9989203307 : Nat.Prime 9989203307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4994601653, 1)]) (.cons p2 (.cons p4994601653 .nil)) (by decide +kernel)
private theorem row24985 : Covered 24985 24986 :=
  one (certified_pair (j:=24985) (d:=393) p9989202521 p9989203307 (by decide +kernel))
private theorem p100267 : Nat.Prime 100267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p983 .nil)))) (by decide +kernel)
private theorem p9990002279 : Nat.Prime 9990002279 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (31, 1), (1607, 1), (100267, 1)]) (.cons p2 (.cons p31 (.cons p1607 (.cons p100267 .nil)))) (by decide +kernel)
private theorem p583801 : Nat.Prime 583801 :=
  certified_prime (a:=43) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p139 .nil))))) (by decide +kernel)
private theorem p2497500679 : Nat.Prime 2497500679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (31, 1), (583801, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p583801 .nil))))) (by decide +kernel)
private theorem p9990002717 : Nat.Prime 9990002717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2497500679, 1)]) (.cons p2 (.cons p2497500679 .nil)) (by decide +kernel)
private theorem row24986 : Covered 24986 24987 :=
  one (certified_pair (j:=24986) (d:=219) p9990002279 p9990002717 (by decide +kernel))
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p101999 : Nat.Prime 101999 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (3923, 1)]) (.cons p2 (.cons p13 (.cons p3923 .nil))) (by decide +kernel)
private theorem p9990802051 : Nat.Prime 9990802051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (653, 1), (101999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p653 (.cons p101999 .nil))))) (by decide +kernel)
private theorem p6563 : Nat.Prime 6563 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p13127 : Nat.Prime 13127 :=
  certified_prime (a:=5) (f:=[(2, 1), (6563, 1)]) (.cons p2 (.cons p6563 .nil)) (by decide +kernel)
private theorem p9990802177 : Nat.Prime 9990802177 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 8), (3, 1), (991, 1), (13127, 1)]) (.cons p2 (.cons p3 (.cons p991 (.cons p13127 .nil)))) (by decide +kernel)
private theorem row24987 : Covered 24987 24988 :=
  one (certified_pair (j:=24987) (d:=63) p9990802051 p9990802177 (by decide +kernel))
private theorem p6577 : Nat.Prime 6577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p1486403 : Nat.Prime 1486403 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (6577, 1)]) (.cons p2 (.cons p113 (.cons p6577 .nil))) (by decide +kernel)
private theorem p9991600967 : Nat.Prime 9991600967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3361, 1), (1486403, 1)]) (.cons p2 (.cons p3361 (.cons p1486403 .nil))) (by decide +kernel)
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p274103 : Nat.Prime 274103 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (4421, 1)]) (.cons p2 (.cons p31 (.cons p4421 .nil))) (by decide +kernel)
private theorem p9991602557 : Nat.Prime 9991602557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (701, 1), (274103, 1)]) (.cons p2 (.cons p13 (.cons p701 (.cons p274103 .nil)))) (by decide +kernel)
private theorem row24988 : Covered 24988 24989 :=
  one (certified_pair (j:=24988) (d:=795) p9991600967 p9991602557 (by decide +kernel))
private theorem p6959 : Nat.Prime 6959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p9269389 : Nat.Prime 9269389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (37, 1), (6959, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p6959 .nil)))) (by decide +kernel)
private theorem p9992401343 : Nat.Prime 9992401343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (11, 1), (9269389, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p9269389 .nil)))) (by decide +kernel)
private theorem p547229 : Nat.Prime 547229 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (12437, 1)]) (.cons p2 (.cons p11 (.cons p12437 .nil))) (by decide +kernel)
private theorem p9992401541 : Nat.Prime 9992401541 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (83, 1), (547229, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p547229 .nil))))) (by decide +kernel)
private theorem row24989 : Covered 24989 24990 :=
  one (certified_pair (j:=24989) (d:=99) p9992401343 p9992401541 (by decide +kernel))
private theorem p9151283 : Nat.Prime 9151283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (107, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p107 (.cons p149 .nil))))) (by decide +kernel)
private theorem p9993201037 : Nat.Prime 9993201037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (9151283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p9151283 .nil))))) (by decide +kernel)
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p130069 : Nat.Prime 130069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (3613, 1)]) (.cons p2 (.cons p3 (.cons p3613 .nil))) (by decide +kernel)
private theorem p9993201271 : Nat.Prime 9993201271 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (197, 1), (130069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p197 (.cons p130069 .nil)))))) (by decide +kernel)
private theorem row24990 : Covered 24990 24991 :=
  one (certified_pair (j:=24990) (d:=117) p9993201037 p9993201271 (by decide +kernel))
private theorem p4997000369 : Nat.Prime 4997000369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (37, 1), (251, 1), (33629, 1)]) (.cons p2 (.cons p37 (.cons p251 (.cons p33629 .nil)))) (by decide +kernel)
private theorem p9994000739 : Nat.Prime 9994000739 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4997000369, 1)]) (.cons p2 (.cons p4997000369 .nil)) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p100519 : Nat.Prime 100519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p9994001057 : Nat.Prime 9994001057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (13, 1), (239, 1), (100519, 1)]) (.cons p2 (.cons p13 (.cons p239 (.cons p100519 .nil)))) (by decide +kernel)
private theorem row24991 : Covered 24991 24992 :=
  one (certified_pair (j:=24991) (d:=159) p9994000739 p9994001057 (by decide +kernel))
private theorem p73491181 : Nat.Prime 73491181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 3), (3571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3571 .nil))))) (by decide +kernel)
private theorem p9994800617 : Nat.Prime 9994800617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (73491181, 1)]) (.cons p2 (.cons p17 (.cons p73491181 .nil))) (by decide +kernel)
private theorem p13613 : Nat.Prime 13613 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (83, 1)]) (.cons p2 (.cons p41 (.cons p83 .nil))) (by decide +kernel)
private theorem p73421 : Nat.Prime 73421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3671, 1)]) (.cons p2 (.cons p5 (.cons p3671 .nil))) (by decide +kernel)
private theorem p9994800731 : Nat.Prime 9994800731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (13613, 1), (73421, 1)]) (.cons p2 (.cons p5 (.cons p13613 (.cons p73421 .nil)))) (by decide +kernel)
private theorem row24992 : Covered 24992 24993 :=
  one (certified_pair (j:=24992) (d:=57) p9994800617 p9994800731 (by decide +kernel))
private theorem p282889 : Nat.Prime 282889 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (3929, 1)]) (.cons p2 (.cons p3 (.cons p3929 .nil))) (by decide +kernel)
private theorem p9995599927 : Nat.Prime 9995599927 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (151, 1), (282889, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p151 (.cons p282889 .nil))))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p10733 : Nat.Prime 10733 :=
  certified_prime (a:=2) (f:=[(2, 2), (2683, 1)]) (.cons p2 (.cons p2683 .nil)) (by decide +kernel)
private theorem p9359177 : Nat.Prime 9359177 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (10733, 1)]) (.cons p2 (.cons p109 (.cons p10733 .nil))) (by decide +kernel)
private theorem p9995601037 : Nat.Prime 9995601037 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (89, 1), (9359177, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p9359177 .nil)))) (by decide +kernel)
private theorem row24993 : Covered 24993 24994 :=
  one (certified_pair (j:=24993) (d:=555) p9995599927 p9995601037 (by decide +kernel))
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p9996399473 : Nat.Prime 9996399473 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (19, 1), (23, 1), (257, 1), (5563, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p257 (.cons p5563 .nil))))) (by decide +kernel)
private theorem p1334633 : Nat.Prime 1334633 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (41, 1), (313, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p313 .nil)))) (by decide +kernel)
private theorem p9996401171 : Nat.Prime 9996401171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (107, 1), (1334633, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 (.cons p1334633 .nil))))) (by decide +kernel)
private theorem row24994 : Covered 24994 24995 :=
  one (certified_pair (j:=24994) (d:=849) p9996399473 p9996401171 (by decide +kernel))
private theorem p714085727 : Nat.Prime 714085727 :=
  certified_prime (a:=5) (f:=[(2, 1), (521, 1), (607, 1), (1129, 1)]) (.cons p2 (.cons p521 (.cons p607 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p9997200179 : Nat.Prime 9997200179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (714085727, 1)]) (.cons p2 (.cons p7 (.cons p714085727 .nil))) (by decide +kernel)
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p539107 : Nat.Prime 539107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (4729, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4729 .nil)))) (by decide +kernel)
private theorem p9997200209 : Nat.Prime 9997200209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (19, 1), (61, 1), (539107, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p539107 .nil)))) (by decide +kernel)
private theorem row24995 : Covered 24995 24996 :=
  one (certified_pair (j:=24995) (d:=15) p9997200179 p9997200209 (by decide +kernel))
private theorem p305413 : Nat.Prime 305413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p821 .nil)))) (by decide +kernel)
private theorem p9997999969 : Nat.Prime 9997999969 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 5), (3, 1), (11, 1), (31, 1), (305413, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p305413 .nil))))) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p34949 : Nat.Prime 34949 :=
  certified_prime (a:=2) (f:=[(2, 2), (8737, 1)]) (.cons p2 (.cons p8737 .nil)) (by decide +kernel)
private theorem p9998000227 : Nat.Prime 9998000227 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (691, 1), (34949, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p691 (.cons p34949 .nil))))) (by decide +kernel)
private theorem row24996 : Covered 24996 24997 :=
  one (certified_pair (j:=24996) (d:=129) p9997999969 p9998000227 (by decide +kernel))
private theorem p24977 : Nat.Prime 24977 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (223, 1)]) (.cons p2 (.cons p7 (.cons p223 .nil))) (by decide +kernel)
private theorem p1498621 : Nat.Prime 1498621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (24977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24977 .nil)))) (by decide +kernel)
private theorem p17983453 : Nat.Prime 17983453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1498621, 1)]) (.cons p2 (.cons p3 (.cons p1498621 .nil))) (by decide +kernel)
private theorem p9998799869 : Nat.Prime 9998799869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (139, 1), (17983453, 1)]) (.cons p2 (.cons p139 (.cons p17983453 .nil))) (by decide +kernel)
private theorem p11593 : Nat.Prime 11593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p22697 : Nat.Prime 22697 :=
  certified_prime (a:=3) (f:=[(2, 3), (2837, 1)]) (.cons p2 (.cons p2837 .nil)) (by decide +kernel)
private theorem p9998800199 : Nat.Prime 9998800199 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (19, 1), (11593, 1), (22697, 1)]) (.cons p2 (.cons p19 (.cons p11593 (.cons p22697 .nil)))) (by decide +kernel)
private theorem row24997 : Covered 24997 24998 :=
  one (certified_pair (j:=24997) (d:=165) p9998799869 p9998800199 (by decide +kernel))
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p520433 : Nat.Prime 520433 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (2957, 1)]) (.cons p2 (.cons p11 (.cons p2957 .nil))) (by decide +kernel)
private theorem p9999599663 : Nat.Prime 9999599663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (739, 1), (520433, 1)]) (.cons p2 (.cons p13 (.cons p739 (.cons p520433 .nil)))) (by decide +kernel)
private theorem p15061 : Nat.Prime 15061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 .nil)))) (by decide +kernel)
private theorem p9999600341 : Nat.Prime 9999600341 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (89, 1), (373, 1), (15061, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p373 (.cons p15061 .nil))))) (by decide +kernel)
private theorem row24998 : Covered 24998 24999 :=
  one (certified_pair (j:=24998) (d:=339) p9999599663 p9999600341 (by decide +kernel))
private theorem p138433 : Nat.Prime 138433 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p10000399921 : Nat.Prime 10000399921 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (43, 1), (138433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p138433 .nil)))))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p10151 : Nat.Prime 10151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p31447799 : Nat.Prime 31447799 :=
  certified_prime (a:=11) (f:=[(2, 1), (1549, 1), (10151, 1)]) (.cons p2 (.cons p1549 (.cons p10151 .nil))) (by decide +kernel)
private theorem p10000400083 : Nat.Prime 10000400083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (31447799, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p31447799 .nil)))) (by decide +kernel)
private theorem row24999 : Covered 24999 25000 :=
  one (certified_pair (j:=24999) (d:=81) p10000399921 p10000400083 (by decide +kernel))
private theorem p348401 : Nat.Prime 348401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (13, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p10001199107 : Nat.Prime 10001199107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (463, 1), (348401, 1)]) (.cons p2 (.cons p31 (.cons p463 (.cons p348401 .nil)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p10001200961 : Nat.Prime 10001200961 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (5, 1), (1447, 1), (21599, 1)]) (.cons p2 (.cons p5 (.cons p1447 (.cons p21599 .nil)))) (by decide +kernel)
private theorem row25000 : Covered 25000 25001 :=
  one (certified_pair (j:=25000) (d:=927) p10001199107 p10001200961 (by decide +kernel))
private theorem p21839 : Nat.Prime 21839 :=
  certified_prime (a:=11) (f:=[(2, 1), (61, 1), (179, 1)]) (.cons p2 (.cons p61 (.cons p179 .nil))) (by decide +kernel)
private theorem p10001999933 : Nat.Prime 10001999933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (1877, 1), (21839, 1)]) (.cons p2 (.cons p61 (.cons p1877 (.cons p21839 .nil)))) (by decide +kernel)
private theorem p221489 : Nat.Prime 221489 :=
  certified_prime (a:=3) (f:=[(2, 4), (109, 1), (127, 1)]) (.cons p2 (.cons p109 (.cons p127 .nil))) (by decide +kernel)
private theorem p10002000263 : Nat.Prime 10002000263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (67, 1), (337, 1), (221489, 1)]) (.cons p2 (.cons p67 (.cons p337 (.cons p221489 .nil)))) (by decide +kernel)
private theorem row25001 : Covered 25001 25002 :=
  one (certified_pair (j:=25001) (d:=165) p10001999933 p10002000263 (by decide +kernel))
private theorem p27259 : Nat.Prime 27259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p10002799087 : Nat.Prime 10002799087 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (8737, 1), (27259, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8737 (.cons p27259 .nil))))) (by decide +kernel)
private theorem p10002801301 : Nat.Prime 10002801301 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (53, 1), (631, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p631 (.cons p997 .nil)))))) (by decide +kernel)
private theorem row25002 : Covered 25002 25003 :=
  one (certified_pair (j:=25002) (d:=1107) p10002799087 p10002801301 (by decide +kernel))
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p23372897 : Nat.Prime 23372897 :=
  certified_prime (a:=3) (f:=[(2, 5), (163, 1), (4481, 1)]) (.cons p2 (.cons p163 (.cons p4481 .nil))) (by decide +kernel)
private theorem p10003599917 : Nat.Prime 10003599917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (107, 1), (23372897, 1)]) (.cons p2 (.cons p107 (.cons p23372897 .nil))) (by decide +kernel)
private theorem p106031 : Nat.Prime 106031 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (23, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p461 .nil)))) (by decide +kernel)
private theorem p10003600727 : Nat.Prime 10003600727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (293, 1), (106031, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p293 (.cons p106031 .nil))))) (by decide +kernel)
private theorem row25003 : Covered 25003 25004 :=
  one (certified_pair (j:=25003) (d:=405) p10003599917 p10003600727 (by decide +kernel))
private theorem p67597297 : Nat.Prime 67597297 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 3), (641, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p641 .nil)))) (by decide +kernel)
private theorem p10004399957 : Nat.Prime 10004399957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (67597297, 1)]) (.cons p2 (.cons p37 (.cons p67597297 .nil))) (by decide +kernel)
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p278581 : Nat.Prime 278581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (4643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4643 .nil)))) (by decide +kernel)
private theorem p74659709 : Nat.Prime 74659709 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (278581, 1)]) (.cons p2 (.cons p67 (.cons p278581 .nil))) (by decide +kernel)
private theorem p10004401007 : Nat.Prime 10004401007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (67, 1), (74659709, 1)]) (.cons p2 (.cons p67 (.cons p74659709 .nil))) (by decide +kernel)
private theorem row25004 : Covered 25004 25005 :=
  one (certified_pair (j:=25004) (d:=525) p10004399957 p10004401007 (by decide +kernel))
private theorem p13033 : Nat.Prime 13033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p42649 : Nat.Prime 42649 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p10005199507 : Nat.Prime 10005199507 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (13033, 1), (42649, 1)]) (.cons p2 (.cons p3 (.cons p13033 (.cons p42649 .nil)))) (by decide +kernel)
private theorem p10005201841 : Nat.Prime 10005201841 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (29, 1), (761, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p761 (.cons p1889 .nil)))))) (by decide +kernel)
private theorem row25005 : Covered 25005 25006 :=
  one (certified_pair (j:=25005) (d:=1167) p10005199507 p10005201841 (by decide +kernel))
private theorem p21757 : Nat.Prime 21757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p57487 : Nat.Prime 57487 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p67 .nil))))) (by decide +kernel)
private theorem p229949 : Nat.Prime 229949 :=
  certified_prime (a:=2) (f:=[(2, 2), (57487, 1)]) (.cons p2 (.cons p57487 .nil)) (by decide +kernel)
private theorem p10006000787 : Nat.Prime 10006000787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (21757, 1), (229949, 1)]) (.cons p2 (.cons p21757 (.cons p229949 .nil))) (by decide +kernel)
private theorem p32914477 : Nat.Prime 32914477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 2), (47, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p397 .nil))))) (by decide +kernel)
private theorem p10006001009 : Nat.Prime 10006001009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (19, 1), (32914477, 1)]) (.cons p2 (.cons p19 (.cons p32914477 .nil))) (by decide +kernel)
private theorem row25006 : Covered 25006 25007 :=
  one (certified_pair (j:=25006) (d:=111) p10006000787 p10006001009 (by decide +kernel))
private theorem p10006801121 : Nat.Prime 10006801121 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 5), (5, 1), (17, 1), (41, 1), (61, 1), (1471, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 (.cons p61 (.cons p1471 .nil)))))) (by decide +kernel)
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p27367 : Nat.Prime 27367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4561, 1)]) (.cons p2 (.cons p3 (.cons p4561 .nil))) (by decide +kernel)
private theorem p3448243 : Nat.Prime 3448243 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (27367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p27367 .nil)))) (by decide +kernel)
private theorem p10006801187 : Nat.Prime 10006801187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1451, 1), (3448243, 1)]) (.cons p2 (.cons p1451 (.cons p3448243 .nil))) (by decide +kernel)
private theorem row25007 : Covered 25007 25008 :=
  one (certified_pair (j:=25007) (d:=33) p10006801121 p10006801187 (by decide +kernel))
private theorem p10007601391 : Nat.Prime 10007601391 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (73, 1), (149, 1), (10223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p149 (.cons p10223 .nil)))))) (by decide +kernel)
private theorem p169471 : Nat.Prime 169471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p269 .nil))))) (by decide +kernel)
private theorem p10007601493 : Nat.Prime 10007601493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (37, 1), (169471, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 (.cons p169471 .nil)))))) (by decide +kernel)
private theorem row25008 : Covered 25008 25009 :=
  one (certified_pair (j:=25008) (d:=51) p10007601391 p10007601493 (by decide +kernel))
private theorem p80712913 : Nat.Prime 80712913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (47, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p47 (.cons p269 .nil)))))) (by decide +kernel)
private theorem p10008401213 : Nat.Prime 10008401213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (31, 1), (80712913, 1)]) (.cons p2 (.cons p31 (.cons p80712913 .nil))) (by decide +kernel)
private theorem p141023 : Nat.Prime 141023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (1439, 1)]) (.cons p2 (.cons p7 (.cons p1439 .nil))) (by decide +kernel)
private theorem p10008402311 : Nat.Prime 10008402311 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (47, 1), (151, 1), (141023, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p151 (.cons p141023 .nil))))) (by decide +kernel)
private theorem row25009 : Covered 25009 25010 :=
  one (certified_pair (j:=25009) (d:=549) p10008401213 p10008402311 (by decide +kernel))
private theorem p10009201457 : Nat.Prime 10009201457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (23, 1), (239, 1), (317, 1), (359, 1)]) (.cons p2 (.cons p23 (.cons p239 (.cons p317 (.cons p359 .nil))))) (by decide +kernel)
private theorem p4766287 : Nat.Prime 4766287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (283, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 (.cons p401 .nil))))) (by decide +kernel)
private theorem p142988611 : Nat.Prime 142988611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (4766287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4766287 .nil)))) (by decide +kernel)
private theorem p10009202771 : Nat.Prime 10009202771 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (142988611, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p142988611 .nil)))) (by decide +kernel)
private theorem row25010 : Covered 25010 25011 :=
  one (certified_pair (j:=25010) (d:=657) p10009201457 p10009202771 (by decide +kernel))
private theorem p19013 : Nat.Prime 19013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (97, 1)]) (.cons p2 (.cons p7 (.cons p97 .nil))) (by decide +kernel)
private theorem p10010002267 : Nat.Prime 10010002267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (2659, 1), (19013, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2659 (.cons p19013 .nil))))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p17449 : Nat.Prime 17449 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p10010002729 : Nat.Prime 10010002729 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (41, 1), (53, 1), (17449, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p53 (.cons p17449 .nil)))))) (by decide +kernel)
private theorem row25011 : Covered 25011 25012 :=
  one (certified_pair (j:=25011) (d:=231) p10010002267 p10010002729 (by decide +kernel))
private theorem p84401 : Nat.Prime 84401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p10010802611 : Nat.Prime 10010802611 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (409, 1), (84401, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p409 (.cons p84401 .nil))))) (by decide +kernel)
private theorem p12451 : Nat.Prime 12451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p10010803217 : Nat.Prime 10010803217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (31, 1), (1621, 1), (12451, 1)]) (.cons p2 (.cons p31 (.cons p1621 (.cons p12451 .nil)))) (by decide +kernel)
private theorem row25012 : Covered 25012 25013 :=
  one (certified_pair (j:=25012) (d:=303) p10010802611 p10010803217 (by decide +kernel))
private theorem p1133047 : Nat.Prime 1133047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (3313, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3313 .nil)))) (by decide +kernel)
private theorem p10011603293 : Nat.Prime 10011603293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (47, 2), (1133047, 1)]) (.cons p2 (.cons p47 (.cons p1133047 .nil))) (by decide +kernel)
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p1001160343 : Nat.Prime 1001160343 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (173, 1), (3533, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p173 (.cons p3533 .nil)))))) (by decide +kernel)
private theorem p10011603431 : Nat.Prime 10011603431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1001160343, 1)]) (.cons p2 (.cons p5 (.cons p1001160343 .nil))) (by decide +kernel)
private theorem row25013 : Covered 25013 25014 :=
  one (certified_pair (j:=25013) (d:=69) p10011603293 p10011603431 (by decide +kernel))
private theorem p3604177 : Nat.Prime 3604177 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 7), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p10012403707 : Nat.Prime 10012403707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (463, 1), (3604177, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p3604177 .nil)))) (by decide +kernel)
private theorem p14407 : Nat.Prime 14407 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (7, 4)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10012403977 : Nat.Prime 10012403977 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (1259, 1), (14407, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1259 (.cons p14407 .nil))))) (by decide +kernel)
private theorem row25014 : Covered 25014 25015 :=
  one (certified_pair (j:=25014) (d:=135) p10012403707 p10012403977 (by decide +kernel))
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p122112229 : Nat.Prime 122112229 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (457, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p457 (.cons p3181 .nil))))) (by decide +kernel)
private theorem p10013202779 : Nat.Prime 10013202779 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (41, 1), (122112229, 1)]) (.cons p2 (.cons p41 (.cons p122112229 .nil))) (by decide +kernel)
private theorem p13399 : Nat.Prime 13399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p53597 : Nat.Prime 53597 :=
  certified_prime (a:=2) (f:=[(2, 2), (13399, 1)]) (.cons p2 (.cons p13399 .nil)) (by decide +kernel)
private theorem p10013205929 : Nat.Prime 10013205929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 2), (193, 1), (53597, 1)]) (.cons p2 (.cons p11 (.cons p193 (.cons p53597 .nil)))) (by decide +kernel)
private theorem row25015 : Covered 25015 25016 :=
  one (certified_pair (j:=25015) (d:=1575) p10013202779 p10013205929 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p10014004499 : Nat.Prime 10014004499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (521, 1), (2657, 1), (3617, 1)]) (.cons p2 (.cons p521 (.cons p2657 (.cons p3617 .nil)))) (by decide +kernel)
private theorem p6452323 : Nat.Prime 6452323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (89, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p89 (.cons p281 .nil))))) (by decide +kernel)
private theorem p10014005297 : Nat.Prime 10014005297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (97, 1), (6452323, 1)]) (.cons p2 (.cons p97 (.cons p6452323 .nil))) (by decide +kernel)
private theorem row25016 : Covered 25016 25017 :=
  one (certified_pair (j:=25016) (d:=399) p10014004499 p10014005297 (by decide +kernel))
private theorem p9907 : Nat.Prime 9907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p594421 : Nat.Prime 594421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (9907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9907 .nil)))) (by decide +kernel)
private theorem p46364839 : Nat.Prime 46364839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (594421, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p594421 .nil)))) (by decide +kernel)
private theorem p834567103 : Nat.Prime 834567103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (46364839, 1)]) (.cons p2 (.cons p3 (.cons p46364839 .nil))) (by decide +kernel)
private theorem p10014805237 : Nat.Prime 10014805237 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (834567103, 1)]) (.cons p2 (.cons p3 (.cons p834567103 .nil))) (by decide +kernel)
private theorem p14557 : Nat.Prime 14557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p1213 .nil))) (by decide +kernel)
private theorem p58229 : Nat.Prime 58229 :=
  certified_prime (a:=2) (f:=[(2, 2), (14557, 1)]) (.cons p2 (.cons p14557 .nil)) (by decide +kernel)
private theorem p10014805711 : Nat.Prime 10014805711 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 2), (13, 1), (58229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p58229 .nil)))))) (by decide +kernel)
private theorem row25017 : Covered 25017 25018 :=
  one (certified_pair (j:=25017) (d:=237) p10014805237 p10014805711 (by decide +kernel))
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p500780303 : Nat.Prime 500780303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (181, 1), (6619, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p181 (.cons p6619 .nil))))) (by decide +kernel)
private theorem p10015606061 : Nat.Prime 10015606061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (500780303, 1)]) (.cons p2 (.cons p5 (.cons p500780303 .nil))) (by decide +kernel)
private theorem p15233 : Nat.Prime 15233 :=
  certified_prime (a:=3) (f:=[(2, 7), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p10015606103 : Nat.Prime 10015606103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (547, 1), (601, 1), (15233, 1)]) (.cons p2 (.cons p547 (.cons p601 (.cons p15233 .nil)))) (by decide +kernel)
private theorem row25018 : Covered 25018 25019 :=
  one (certified_pair (j:=25018) (d:=21) p10015606061 p10015606103 (by decide +kernel))
private theorem p6427 : Nat.Prime 6427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p179957 : Nat.Prime 179957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (6427, 1)]) (.cons p2 (.cons p7 (.cons p6427 .nil))) (by decide +kernel)
private theorem p5008203311 : Nat.Prime 5008203311 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 2), (23, 1), (179957, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p179957 .nil))))) (by decide +kernel)
private theorem p10016406623 : Nat.Prime 10016406623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5008203311, 1)]) (.cons p2 (.cons p5008203311 .nil)) (by decide +kernel)
private theorem p10016406821 : Nat.Prime 10016406821 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (151, 1), (179, 1), (2647, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p151 (.cons p179 (.cons p2647 .nil)))))) (by decide +kernel)
private theorem row25019 : Covered 25019 25020 :=
  one (certified_pair (j:=25019) (d:=99) p10016406623 p10016406821 (by decide +kernel))
private theorem p6863 : Nat.Prime 6863 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p47 (.cons p73 .nil))) (by decide +kernel)
private theorem p121633 : Nat.Prime 121633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p10017207349 : Nat.Prime 10017207349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (6863, 1), (121633, 1)]) (.cons p2 (.cons p3 (.cons p6863 (.cons p121633 .nil)))) (by decide +kernel)
private theorem p238504939 : Nat.Prime 238504939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2383, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p10017207439 : Nat.Prime 10017207439 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (238504939, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p238504939 .nil)))) (by decide +kernel)
private theorem row25020 : Covered 25020 25021 :=
  one (certified_pair (j:=25020) (d:=45) p10017207349 p10017207439 (by decide +kernel))
private theorem p10018007543 : Nat.Prime 10018007543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (113, 1), (769, 1), (977, 1)]) (.cons p2 (.cons p59 (.cons p113 (.cons p769 (.cons p977 .nil))))) (by decide +kernel)
private theorem p1345783 : Nat.Prime 1345783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (61, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p3677 .nil)))) (by decide +kernel)
private theorem p10018008653 : Nat.Prime 10018008653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1861, 1), (1345783, 1)]) (.cons p2 (.cons p1861 (.cons p1345783 .nil))) (by decide +kernel)
private theorem row25021 : Covered 25021 25022 :=
  one (certified_pair (j:=25021) (d:=555) p10018007543 p10018008653 (by decide +kernel))
private theorem p29429 : Nat.Prime 29429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1051, 1)]) (.cons p2 (.cons p7 (.cons p1051 .nil))) (by decide +kernel)
private theorem p1001880877 : Nat.Prime 1001880877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2837, 1), (29429, 1)]) (.cons p2 (.cons p3 (.cons p2837 (.cons p29429 .nil)))) (by decide +kernel)
private theorem p10018808771 : Nat.Prime 10018808771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1001880877, 1)]) (.cons p2 (.cons p5 (.cons p1001880877 .nil))) (by decide +kernel)
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1463027 : Nat.Prime 1463027 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (10303, 1)]) (.cons p2 (.cons p71 (.cons p10303 .nil))) (by decide +kernel)
private theorem p10018808897 : Nat.Prime 10018808897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (107, 1), (1463027, 1)]) (.cons p2 (.cons p107 (.cons p1463027 .nil))) (by decide +kernel)
private theorem row25022 : Covered 25022 25023 :=
  one (certified_pair (j:=25022) (d:=63) p10018808771 p10018808897 (by decide +kernel))
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p57583963 : Nat.Prime 57583963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (883, 1), (3623, 1)]) (.cons p2 (.cons p3 (.cons p883 (.cons p3623 .nil)))) (by decide +kernel)
private theorem p10019609563 : Nat.Prime 10019609563 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (57583963, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p57583963 .nil)))) (by decide +kernel)
private theorem p27832249 : Nat.Prime 27832249 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 5), (103, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p139 .nil)))) (by decide +kernel)
private theorem p10019609641 : Nat.Prime 10019609641 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (27832249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27832249 .nil)))) (by decide +kernel)
private theorem row25023 : Covered 25023 25024 :=
  one (certified_pair (j:=25023) (d:=39) p10019609563 p10019609641 (by decide +kernel))
private theorem p22963 : Nat.Prime 22963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p89 .nil)))) (by decide +kernel)
private theorem p10020410237 : Nat.Prime 10020410237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (127, 1), (859, 1), (22963, 1)]) (.cons p2 (.cons p127 (.cons p859 (.cons p22963 .nil)))) (by decide +kernel)
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1117601 : Nat.Prime 1117601 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 2), (11, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p10020410567 : Nat.Prime 10020410567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (4483, 1), (1117601, 1)]) (.cons p2 (.cons p4483 (.cons p1117601 .nil))) (by decide +kernel)
private theorem row25024 : Covered 25024 25025 :=
  one (certified_pair (j:=25024) (d:=165) p10020410237 p10020410567 (by decide +kernel))
private theorem p1684237 : Nat.Prime 1684237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (83, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 (.cons p89 .nil))))) (by decide +kernel)
private theorem p10021210151 : Nat.Prime 10021210151 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (17, 1), (1684237, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p1684237 .nil))))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11285149 : Nat.Prime 11285149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p3631 .nil))))) (by decide +kernel)
private theorem p2505303079 : Nat.Prime 2505303079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (11285149, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p11285149 .nil)))) (by decide +kernel)
private theorem p10021212317 : Nat.Prime 10021212317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2505303079, 1)]) (.cons p2 (.cons p2505303079 .nil)) (by decide +kernel)
private theorem row25025 : Covered 25025 25026 :=
  one (certified_pair (j:=25025) (d:=1083) p10021210151 p10021212317 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p10022012017 : Nat.Prime 10022012017 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (167, 1), (541, 1), (2311, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p541 (.cons p2311 .nil))))) (by decide +kernel)
private theorem p45144199 : Nat.Prime 45144199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (41, 1), (67, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p67 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p10022012179 : Nat.Prime 10022012179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (45144199, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p45144199 .nil)))) (by decide +kernel)
private theorem row25026 : Covered 25026 25027 :=
  one (certified_pair (j:=25026) (d:=81) p10022012017 p10022012179 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p376373 : Nat.Prime 376373 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (4091, 1)]) (.cons p2 (.cons p23 (.cons p4091 .nil))) (by decide +kernel)
private theorem p10022812991 : Nat.Prime 10022812991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (2663, 1), (376373, 1)]) (.cons p2 (.cons p5 (.cons p2663 (.cons p376373 .nil)))) (by decide +kernel)
private theorem p10022812997 : Nat.Prime 10022812997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 2), (7151, 2)]) (.cons p2 (.cons p7 (.cons p7151 .nil))) (by decide +kernel)
private theorem row25027 : Covered 25027 25028 :=
  one (certified_pair (j:=25027) (d:=3) p10022812991 p10022812997 (by decide +kernel))
private theorem p2900351 : Nat.Prime 2900351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (19, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p71 .nil))))) (by decide +kernel)
private theorem p17402107 : Nat.Prime 17402107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2900351, 1)]) (.cons p2 (.cons p3 (.cons p2900351 .nil))) (by decide +kernel)
private theorem p2505903409 : Nat.Prime 2505903409 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (17402107, 1)]) (.cons p2 (.cons p3 (.cons p17402107 .nil))) (by decide +kernel)
private theorem p10023613637 : Nat.Prime 10023613637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2505903409, 1)]) (.cons p2 (.cons p2505903409 .nil)) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p10023614207 : Nat.Prime 10023614207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (739, 1), (2341, 1), (2897, 1)]) (.cons p2 (.cons p739 (.cons p2341 (.cons p2897 .nil)))) (by decide +kernel)
private theorem row25028 : Covered 25028 25029 :=
  one (certified_pair (j:=25028) (d:=285) p10023613637 p10023614207 (by decide +kernel))
private theorem p93983 : Nat.Prime 93983 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 3), (137, 1)]) (.cons p2 (.cons p7 (.cons p137 .nil))) (by decide +kernel)
private theorem p10024414747 : Nat.Prime 10024414747 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (613, 1), (93983, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p613 (.cons p93983 .nil))))) (by decide +kernel)
private theorem p10024415017 : Nat.Prime 10024415017 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (587, 1), (9241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p587 (.cons p9241 .nil)))))) (by decide +kernel)
private theorem row25029 : Covered 25029 25030 :=
  one (certified_pair (j:=25029) (d:=135) p10024414747 p10024415017 (by decide +kernel))
private theorem p1522201 : Nat.Prime 1522201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (43, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p59 .nil))))) (by decide +kernel)
private theorem p10025215787 : Nat.Prime 10025215787 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (89, 1), (1522201, 1)]) (.cons p2 (.cons p37 (.cons p89 (.cons p1522201 .nil)))) (by decide +kernel)
private theorem p10771 : Nat.Prime 10771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 .nil)))) (by decide +kernel)
private theorem p23269 : Nat.Prime 23269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p10025215961 : Nat.Prime 10025215961 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (10771, 1), (23269, 1)]) (.cons p2 (.cons p5 (.cons p10771 (.cons p23269 .nil)))) (by decide +kernel)
private theorem row25030 : Covered 25030 25031 :=
  one (certified_pair (j:=25030) (d:=87) p10025215787 p10025215961 (by decide +kernel))
private theorem p89963 : Nat.Prime 89963 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1451, 1)]) (.cons p2 (.cons p31 (.cons p1451 .nil))) (by decide +kernel)
private theorem p10026016499 : Nat.Prime 10026016499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (103, 1), (541, 1), (89963, 1)]) (.cons p2 (.cons p103 (.cons p541 (.cons p89963 .nil)))) (by decide +kernel)
private theorem p81677 : Nat.Prime 81677 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (2917, 1)]) (.cons p2 (.cons p7 (.cons p2917 .nil))) (by decide +kernel)
private theorem p4573913 : Nat.Prime 4573913 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (81677, 1)]) (.cons p2 (.cons p7 (.cons p81677 .nil))) (by decide +kernel)
private theorem p10026017297 : Nat.Prime 10026017297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (137, 1), (4573913, 1)]) (.cons p2 (.cons p137 (.cons p4573913 .nil))) (by decide +kernel)
private theorem row25031 : Covered 25031 25032 :=
  one (certified_pair (j:=25031) (d:=399) p10026016499 p10026017297 (by decide +kernel))
private theorem p28109 : Nat.Prime 28109 :=
  certified_prime (a:=2) (f:=[(2, 2), (7027, 1)]) (.cons p2 (.cons p7027 .nil)) (by decide +kernel)
private theorem p10026817609 : Nat.Prime 10026817609 :=
  certified_prime_with_fuel (fuel:=34) (a:=22) (f:=[(2, 3), (3, 1), (89, 1), (167, 1), (28109, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p167 (.cons p28109 .nil))))) (by decide +kernel)
private theorem p79577923 : Nat.Prime 79577923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1609, 1), (8243, 1)]) (.cons p2 (.cons p3 (.cons p1609 (.cons p8243 .nil)))) (by decide +kernel)
private theorem p10026818299 : Nat.Prime 10026818299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (79577923, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79577923 .nil)))) (by decide +kernel)
private theorem row25032 : Covered 25032 25033 :=
  one (certified_pair (j:=25032) (d:=345) p10026817609 p10026818299 (by decide +kernel))
private theorem p624229 : Nat.Prime 624229 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (11, 1), (4729, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4729 .nil)))) (by decide +kernel)
private theorem p2496917 : Nat.Prime 2496917 :=
  certified_prime (a:=2) (f:=[(2, 2), (624229, 1)]) (.cons p2 (.cons p624229 .nil)) (by decide +kernel)
private theorem p10027618673 : Nat.Prime 10027618673 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (251, 1), (2496917, 1)]) (.cons p2 (.cons p251 (.cons p2496917 .nil))) (by decide +kernel)
private theorem p972611 : Nat.Prime 972611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (19, 1), (5119, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p5119 .nil)))) (by decide +kernel)
private theorem p10027619411 : Nat.Prime 10027619411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1031, 1), (972611, 1)]) (.cons p2 (.cons p5 (.cons p1031 (.cons p972611 .nil)))) (by decide +kernel)
private theorem row25033 : Covered 25033 25034 :=
  one (certified_pair (j:=25033) (d:=369) p10027618673 p10027619411 (by decide +kernel))
private theorem p795023 : Nat.Prime 795023 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (67, 1), (349, 1)]) (.cons p2 (.cons p17 (.cons p67 (.cons p349 .nil)))) (by decide +kernel)
private theorem p10028420123 : Nat.Prime 10028420123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (53, 1), (795023, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 (.cons p795023 .nil))))) (by decide +kernel)
private theorem p50142101 : Nat.Prime 50142101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (389, 1), (1289, 1)]) (.cons p2 (.cons p5 (.cons p389 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p10028420201 : Nat.Prime 10028420201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (50142101, 1)]) (.cons p2 (.cons p5 (.cons p50142101 .nil))) (by decide +kernel)
private theorem row25034 : Covered 25034 25035 :=
  one (certified_pair (j:=25034) (d:=39) p10028420123 p10028420201 (by decide +kernel))
private theorem p43661 : Nat.Prime 43661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p87323 : Nat.Prime 87323 :=
  certified_prime (a:=2) (f:=[(2, 1), (43661, 1)]) (.cons p2 (.cons p43661 .nil)) (by decide +kernel)
private theorem p10029221197 : Nat.Prime 10029221197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (563, 1), (87323, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p563 (.cons p87323 .nil))))) (by decide +kernel)
private theorem p10029221431 : Nat.Prime 10029221431 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (79, 1), (179, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p79 (.cons p179 (.cons p503 .nil))))))) (by decide +kernel)
private theorem row25035 : Covered 25035 25036 :=
  one (certified_pair (j:=25035) (d:=117) p10029221197 p10029221431 (by decide +kernel))
private theorem p935113 : Nat.Prime 935113 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (47, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p829 .nil)))) (by decide +kernel)
private theorem p10030022039 : Nat.Prime 10030022039 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (31, 1), (173, 1), (935113, 1)]) (.cons p2 (.cons p31 (.cons p173 (.cons p935113 .nil)))) (by decide +kernel)
private theorem p24733 : Nat.Prime 24733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p101383 : Nat.Prime 101383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p277 .nil)))) (by decide +kernel)
private theorem p10030022957 : Nat.Prime 10030022957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (24733, 1), (101383, 1)]) (.cons p2 (.cons p24733 (.cons p101383 .nil))) (by decide +kernel)
private theorem row25036 : Covered 25036 25037 :=
  one (certified_pair (j:=25036) (d:=459) p10030022039 p10030022957 (by decide +kernel))
private theorem p10809077 : Nat.Prime 10809077 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1), (3877, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p3877 .nil)))) (by decide +kernel)
private theorem p5015411729 : Nat.Prime 5015411729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (29, 1), (10809077, 1)]) (.cons p2 (.cons p29 (.cons p10809077 .nil))) (by decide +kernel)
private theorem p10030823459 : Nat.Prime 10030823459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5015411729, 1)]) (.cons p2 (.cons p5015411729 .nil)) (by decide +kernel)
private theorem p662713 : Nat.Prime 662713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p521 .nil)))) (by decide +kernel)
private theorem p10030823969 : Nat.Prime 10030823969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (11, 1), (43, 1), (662713, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p662713 .nil)))) (by decide +kernel)
private theorem row25037 : Covered 25037 25038 :=
  one (certified_pair (j:=25037) (d:=255) p10030823459 p10030823969 (by decide +kernel))
private theorem p38923 : Nat.Prime 38923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p499 .nil)))) (by decide +kernel)
private theorem p10031624791 : Nat.Prime 10031624791 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (71, 1), (38923, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 (.cons p38923 .nil)))))) (by decide +kernel)
private theorem p10031625133 : Nat.Prime 10031625133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (29, 1), (467, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p467 (.cons p3631 .nil)))))) (by decide +kernel)
private theorem row25038 : Covered 25038 25039 :=
  one (certified_pair (j:=25038) (d:=171) p10031624791 p10031625133 (by decide +kernel))
private theorem p14657 : Nat.Prime 14657 :=
  certified_prime (a:=3) (f:=[(2, 6), (229, 1)]) (.cons p2 (.cons p229 .nil)) (by decide +kernel)
private theorem p4045333 : Nat.Prime 4045333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (14657, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p14657 .nil)))) (by decide +kernel)
private theorem p501621293 : Nat.Prime 501621293 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (4045333, 1)]) (.cons p2 (.cons p31 (.cons p4045333 .nil))) (by decide +kernel)
private theorem p10032425861 : Nat.Prime 10032425861 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (501621293, 1)]) (.cons p2 (.cons p5 (.cons p501621293 .nil))) (by decide +kernel)
private theorem p501621331 : Nat.Prime 501621331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (103, 1), (3313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p103 (.cons p3313 .nil)))))) (by decide +kernel)
private theorem p5016213311 : Nat.Prime 5016213311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (501621331, 1)]) (.cons p2 (.cons p5 (.cons p501621331 .nil))) (by decide +kernel)
private theorem p10032426623 : Nat.Prime 10032426623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5016213311, 1)]) (.cons p2 (.cons p5016213311 .nil)) (by decide +kernel)
private theorem row25039 : Covered 25039 25040 :=
  one (certified_pair (j:=25039) (d:=381) p10032425861 p10032426623 (by decide +kernel))
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p16747 : Nat.Prime 16747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p2791 .nil))) (by decide +kernel)
private theorem p100483 : Nat.Prime 100483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (16747, 1)]) (.cons p2 (.cons p3 (.cons p16747 .nil))) (by decide +kernel)
private theorem p10033227551 : Nat.Prime 10033227551 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (1997, 1), (100483, 1)]) (.cons p2 (.cons p5 (.cons p1997 (.cons p100483 .nil)))) (by decide +kernel)
private theorem p10033227557 : Nat.Prime 10033227557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (29, 2), (157, 2)]) (.cons p2 (.cons p11 (.cons p29 (.cons p157 .nil)))) (by decide +kernel)
private theorem row25040 : Covered 25040 25041 :=
  one (certified_pair (j:=25040) (d:=3) p10033227551 p10033227557 (by decide +kernel))
private theorem p8101 : Nat.Prime 8101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p17203 : Nat.Prime 17203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1672338037 : Nat.Prime 1672338037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8101, 1), (17203, 1)]) (.cons p2 (.cons p3 (.cons p8101 (.cons p17203 .nil)))) (by decide +kernel)
private theorem p10034028223 : Nat.Prime 10034028223 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1672338037, 1)]) (.cons p2 (.cons p3 (.cons p1672338037 .nil))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p4266169 : Nat.Prime 4266169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (149, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p119452733 : Nat.Prime 119452733 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4266169, 1)]) (.cons p2 (.cons p7 (.cons p4266169 .nil))) (by decide +kernel)
private theorem p10034029573 : Nat.Prime 10034029573 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (119452733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p119452733 .nil)))) (by decide +kernel)
private theorem row25041 : Covered 25041 25042 :=
  one (certified_pair (j:=25041) (d:=675) p10034028223 p10034029573 (by decide +kernel))
private theorem p4428433 : Nat.Prime 4428433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 5), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p10034829179 : Nat.Prime 10034829179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (103, 1), (4428433, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p4428433 .nil)))) (by decide +kernel)
private theorem p13751 : Nat.Prime 13751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 4), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p82507 : Nat.Prime 82507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13751, 1)]) (.cons p2 (.cons p3 (.cons p13751 .nil))) (by decide +kernel)
private theorem p10034831369 : Nat.Prime 10034831369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (661, 1), (82507, 1)]) (.cons p2 (.cons p23 (.cons p661 (.cons p82507 .nil)))) (by decide +kernel)
private theorem row25042 : Covered 25042 25043 :=
  one (certified_pair (j:=25042) (d:=1095) p10034829179 p10034831369 (by decide +kernel))
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p64969 : Nat.Prime 64969 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (2707, 1)]) (.cons p2 (.cons p3 (.cons p2707 .nil))) (by decide +kernel)
private theorem p10035631493 : Nat.Prime 10035631493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 2), (73, 1), (64969, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p64969 .nil)))) (by decide +kernel)
private theorem p91233017 : Nat.Prime 91233017 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (17, 1), (47, 1), (2039, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p47 (.cons p2039 .nil))))) (by decide +kernel)
private theorem p10035631871 : Nat.Prime 10035631871 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (91233017, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p91233017 .nil)))) (by decide +kernel)
private theorem row25043 : Covered 25043 25044 :=
  one (certified_pair (j:=25043) (d:=189) p10035631493 p10035631871 (by decide +kernel))
private theorem p10036432801 : Nat.Prime 10036432801 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (3, 2), (5, 2), (17, 1), (167, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p167 (.cons p491 .nil)))))) (by decide +kernel)
private theorem p102647 : Nat.Prime 102647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (3019, 1)]) (.cons p2 (.cons p17 (.cons p3019 .nil))) (by decide +kernel)
private theorem p615883 : Nat.Prime 615883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (102647, 1)]) (.cons p2 (.cons p3 (.cons p102647 .nil))) (by decide +kernel)
private theorem p2463533 : Nat.Prime 2463533 :=
  certified_prime (a:=2) (f:=[(2, 2), (615883, 1)]) (.cons p2 (.cons p615883 .nil)) (by decide +kernel)
private theorem p10036433443 : Nat.Prime 10036433443 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (2463533, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p2463533 .nil))))) (by decide +kernel)
private theorem row25044 : Covered 25044 25045 :=
  one (certified_pair (j:=25044) (d:=321) p10036432801 p10036433443 (by decide +kernel))
private theorem p9817 : Nat.Prime 9817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p10037234579 : Nat.Prime 10037234579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (9817, 1), (10433, 1)]) (.cons p2 (.cons p7 (.cons p9817 (.cons p10433 .nil)))) (by decide +kernel)
private theorem p16411 : Nat.Prime 16411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p547 .nil)))) (by decide +kernel)
private theorem p2264719 : Nat.Prime 2264719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (16411, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p16411 .nil)))) (by decide +kernel)
private theorem p10037234609 : Nat.Prime 10037234609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (277, 1), (2264719, 1)]) (.cons p2 (.cons p277 (.cons p2264719 .nil))) (by decide +kernel)
private theorem row25045 : Covered 25045 25046 :=
  one (certified_pair (j:=25045) (d:=15) p10037234579 p10037234609 (by decide +kernel))
private theorem p9419 : Nat.Prime 9419 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (277, 1)]) (.cons p2 (.cons p17 (.cons p277 .nil))) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p76123 : Nat.Prime 76123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4229, 1)]) (.cons p2 (.cons p3 (.cons p4229 .nil))) (by decide +kernel)
private theorem p10038035519 : Nat.Prime 10038035519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (9419, 1), (76123, 1)]) (.cons p2 (.cons p7 (.cons p9419 (.cons p76123 .nil)))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p2633273 : Nat.Prime 2633273 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1), (3259, 1)]) (.cons p2 (.cons p101 (.cons p3259 .nil))) (by decide +kernel)
private theorem p10038036677 : Nat.Prime 10038036677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (953, 1), (2633273, 1)]) (.cons p2 (.cons p953 (.cons p2633273 .nil))) (by decide +kernel)
private theorem row25046 : Covered 25046 25047 :=
  one (certified_pair (j:=25046) (d:=579) p10038035519 p10038036677 (by decide +kernel))
private theorem p620831 : Nat.Prime 620831 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (7, 3), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p10038837271 : Nat.Prime 10038837271 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (620831, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p620831 .nil)))))) (by decide +kernel)
private theorem p25350601 : Nat.Prime 25350601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (11, 1), (23, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p10038837997 : Nat.Prime 10038837997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (25350601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p25350601 .nil)))) (by decide +kernel)
private theorem row25047 : Covered 25047 25048 :=
  one (certified_pair (j:=25047) (d:=363) p10038837271 p10038837997 (by decide +kernel))
private theorem p10039639073 : Nat.Prime 10039639073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (103, 1), (149, 1), (20443, 1)]) (.cons p2 (.cons p103 (.cons p149 (.cons p20443 .nil)))) (by decide +kernel)
private theorem p90947 : Nat.Prime 90947 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1229, 1)]) (.cons p2 (.cons p37 (.cons p1229 .nil))) (by decide +kernel)
private theorem p10039639331 : Nat.Prime 10039639331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (83, 1), (90947, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p83 (.cons p90947 .nil)))))) (by decide +kernel)
private theorem row25048 : Covered 25048 25049 :=
  one (certified_pair (j:=25048) (d:=129) p10039639073 p10039639331 (by decide +kernel))
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p173111047 : Nat.Prime 173111047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (239, 1), (1979, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p239 (.cons p1979 .nil))))) (by decide +kernel)
private theorem p10040440727 : Nat.Prime 10040440727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (173111047, 1)]) (.cons p2 (.cons p29 (.cons p173111047 .nil))) (by decide +kernel)
private theorem p85259 : Nat.Prime 85259 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (907, 1)]) (.cons p2 (.cons p47 (.cons p907 .nil))) (by decide +kernel)
private theorem p10040440877 : Nat.Prime 10040440877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (59, 1), (499, 1), (85259, 1)]) (.cons p2 (.cons p59 (.cons p499 (.cons p85259 .nil)))) (by decide +kernel)
private theorem row25049 : Covered 25049 25050 :=
  one (certified_pair (j:=25049) (d:=75) p10040440727 p10040440877 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3575941 : Nat.Prime 3575941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (107, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p557 .nil))))) (by decide +kernel)
private theorem p10041242329 : Nat.Prime 10041242329 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 3), (13, 1), (3575941, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3575941 .nil)))) (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p175829 : Nat.Prime 175829 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (389, 1)]) (.cons p2 (.cons p113 (.cons p389 .nil))) (by decide +kernel)
private theorem p1673540423 : Nat.Prime 1673540423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4759, 1), (175829, 1)]) (.cons p2 (.cons p4759 (.cons p175829 .nil))) (by decide +kernel)
private theorem p10041242539 : Nat.Prime 10041242539 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1673540423, 1)]) (.cons p2 (.cons p3 (.cons p1673540423 .nil))) (by decide +kernel)
private theorem row25050 : Covered 25050 25051 :=
  one (certified_pair (j:=25050) (d:=105) p10041242329 p10041242539 (by decide +kernel))
private theorem p11689 : Nat.Prime 11689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p429551 : Nat.Prime 429551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (11, 2), (71, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p71 .nil)))) (by decide +kernel)
private theorem p10042043279 : Nat.Prime 10042043279 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11689, 1), (429551, 1)]) (.cons p2 (.cons p11689 (.cons p429551 .nil))) (by decide +kernel)
private theorem p138641 : Nat.Prime 138641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1733, 1)]) (.cons p2 (.cons p5 (.cons p1733 .nil))) (by decide +kernel)
private theorem p2510511229 : Nat.Prime 2510511229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (503, 1), (138641, 1)]) (.cons p2 (.cons p3 (.cons p503 (.cons p138641 .nil)))) (by decide +kernel)
private theorem p10042044917 : Nat.Prime 10042044917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2510511229, 1)]) (.cons p2 (.cons p2510511229 .nil)) (by decide +kernel)
private theorem row25051 : Covered 25051 25052 :=
  one (certified_pair (j:=25051) (d:=819) p10042043279 p10042044917 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p2158823 : Nat.Prime 2158823 :=
  certified_prime (a:=5) (f:=[(2, 1), (337, 1), (3203, 1)]) (.cons p2 (.cons p337 (.cons p3203 .nil))) (by decide +kernel)
private theorem p10042844597 : Nat.Prime 10042844597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1163, 1), (2158823, 1)]) (.cons p2 (.cons p1163 (.cons p2158823 .nil))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p347143 : Nat.Prime 347143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p10042846991 : Nat.Prime 10042846991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (263, 1), (347143, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p263 (.cons p347143 .nil))))) (by decide +kernel)
private theorem row25052 : Covered 25052 25053 :=
  one (certified_pair (j:=25052) (d:=1197) p10042844597 p10042846991 (by decide +kernel))
private theorem p793337 : Nat.Prime 793337 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1), (757, 1)]) (.cons p2 (.cons p131 (.cons p757 .nil))) (by decide +kernel)
private theorem p10043646421 : Nat.Prime 10043646421 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (211, 1), (793337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p793337 .nil))))) (by decide +kernel)
private theorem p8856833 : Nat.Prime 8856833 :=
  certified_prime (a:=3) (f:=[(2, 8), (29, 1), (1193, 1)]) (.cons p2 (.cons p29 (.cons p1193 .nil))) (by decide +kernel)
private theorem p10043648623 : Nat.Prime 10043648623 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 4), (7, 1), (8856833, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8856833 .nil)))) (by decide +kernel)
private theorem row25053 : Covered 25053 25054 :=
  one (certified_pair (j:=25053) (d:=1101) p10043646421 p10043648623 (by decide +kernel))
private theorem p8780113 : Nat.Prime 8780113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p241 .nil))))) (by decide +kernel)
private theorem p10044449273 : Nat.Prime 10044449273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (8780113, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p8780113 .nil)))) (by decide +kernel)
private theorem p27031 : Nat.Prime 27031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p37159 : Nat.Prime 37159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p563 .nil)))) (by decide +kernel)
private theorem p10044449291 : Nat.Prime 10044449291 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (27031, 1), (37159, 1)]) (.cons p2 (.cons p5 (.cons p27031 (.cons p37159 .nil)))) (by decide +kernel)
private theorem row25054 : Covered 25054 25055 :=
  one (certified_pair (j:=25054) (d:=9) p10044449273 p10044449291 (by decide +kernel))
private theorem p10045250849 : Nat.Prime 10045250849 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (73, 1), (619, 1), (6947, 1)]) (.cons p2 (.cons p73 (.cons p619 (.cons p6947 .nil)))) (by decide +kernel)
private theorem p313914103 : Nat.Prime 313914103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (571, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p571 (.cons p1553 .nil))))) (by decide +kernel)
private theorem p5022625649 : Nat.Prime 5022625649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (313914103, 1)]) (.cons p2 (.cons p313914103 .nil)) (by decide +kernel)
private theorem p10045251299 : Nat.Prime 10045251299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5022625649, 1)]) (.cons p2 (.cons p5022625649 .nil)) (by decide +kernel)
private theorem row25055 : Covered 25055 25056 :=
  one (certified_pair (j:=25055) (d:=225) p10045250849 p10045251299 (by decide +kernel))
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p21499 : Nat.Prime 21499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3583, 1)]) (.cons p2 (.cons p3 (.cons p3583 .nil))) (by decide +kernel)
private theorem p76106461 : Nat.Prime 76106461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (59, 1), (21499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p21499 .nil))))) (by decide +kernel)
private theorem p10046052853 : Nat.Prime 10046052853 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (76106461, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p76106461 .nil)))) (by decide +kernel)
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p139528513 : Nat.Prime 139528513 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (29, 1), (8353, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p8353 .nil)))) (by decide +kernel)
private theorem p1674342157 : Nat.Prime 1674342157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139528513, 1)]) (.cons p2 (.cons p3 (.cons p139528513 .nil))) (by decide +kernel)
private theorem p10046052943 : Nat.Prime 10046052943 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1674342157, 1)]) (.cons p2 (.cons p3 (.cons p1674342157 .nil))) (by decide +kernel)
private theorem row25056 : Covered 25056 25057 :=
  one (certified_pair (j:=25056) (d:=45) p10046052853 p10046052943 (by decide +kernel))
private theorem p5189491 : Nat.Prime 5189491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p109 .nil))))) (by decide +kernel)
private theorem p10046854577 : Nat.Prime 10046854577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 2), (5189491, 1)]) (.cons p2 (.cons p11 (.cons p5189491 .nil))) (by decide +kernel)
private theorem p21169 : Nat.Prime 21169 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p211691 : Nat.Prime 211691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (21169, 1)]) (.cons p2 (.cons p5 (.cons p21169 .nil))) (by decide +kernel)
private theorem p143526499 : Nat.Prime 143526499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (211691, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p211691 .nil)))) (by decide +kernel)
private theorem p10046854931 : Nat.Prime 10046854931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (143526499, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p143526499 .nil)))) (by decide +kernel)
private theorem row25057 : Covered 25057 25058 :=
  one (certified_pair (j:=25057) (d:=177) p10046854577 p10046854931 (by decide +kernel))
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p18917 : Nat.Prime 18917 :=
  certified_prime (a:=2) (f:=[(2, 2), (4729, 1)]) (.cons p2 (.cons p4729 .nil)) (by decide +kernel)
private theorem p2043037 : Nat.Prime 2043037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (18917, 1)]) (.cons p2 (.cons p3 (.cons p18917 .nil))) (by decide +kernel)
private theorem p10047655967 : Nat.Prime 10047655967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (2459, 1), (2043037, 1)]) (.cons p2 (.cons p2459 (.cons p2043037 .nil))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p31337 : Nat.Prime 31337 :=
  certified_prime (a:=3) (f:=[(2, 3), (3917, 1)]) (.cons p2 (.cons p3917 .nil)) (by decide +kernel)
private theorem p814763 : Nat.Prime 814763 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (31337, 1)]) (.cons p2 (.cons p13 (.cons p31337 .nil))) (by decide +kernel)
private theorem p10047657317 : Nat.Prime 10047657317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3083, 1), (814763, 1)]) (.cons p2 (.cons p3083 (.cons p814763 .nil))) (by decide +kernel)
private theorem row25058 : Covered 25058 25059 :=
  one (certified_pair (j:=25058) (d:=675) p10047655967 p10047657317 (by decide +kernel))
private theorem p10048458367 : Nat.Prime 10048458367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (4157, 1), (134291, 1)]) (.cons p2 (.cons p3 (.cons p4157 (.cons p134291 .nil)))) (by decide +kernel)
private theorem p17597 : Nat.Prime 17597 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (83, 1)]) (.cons p2 (.cons p53 (.cons p83 .nil))) (by decide +kernel)
private theorem p1161403 : Nat.Prime 1161403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17597, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17597 .nil)))) (by decide +kernel)
private theorem p10048458757 : Nat.Prime 10048458757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (103, 1), (1161403, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p1161403 .nil))))) (by decide +kernel)
private theorem row25059 : Covered 25059 25060 :=
  one (certified_pair (j:=25059) (d:=195) p10048458367 p10048458757 (by decide +kernel))
private theorem p1173979 : Nat.Prime 1173979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (29, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p173 .nil))))) (by decide +kernel)
private theorem p10049260241 : Nat.Prime 10049260241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (107, 1), (1173979, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p1173979 .nil)))) (by decide +kernel)
private theorem p127681 : Nat.Prime 127681 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p10049260787 : Nat.Prime 10049260787 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (29, 1), (59, 1), (127681, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p59 (.cons p127681 .nil))))) (by decide +kernel)
private theorem row25060 : Covered 25060 25061 :=
  one (certified_pair (j:=25060) (d:=273) p10049260241 p10049260787 (by decide +kernel))
private theorem p24337 : Nat.Prime 24337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p206477 : Nat.Prime 206477 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (1259, 1)]) (.cons p2 (.cons p41 (.cons p1259 .nil))) (by decide +kernel)
private theorem p10050061499 : Nat.Prime 10050061499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (24337, 1), (206477, 1)]) (.cons p2 (.cons p24337 (.cons p206477 .nil))) (by decide +kernel)
private theorem p100799 : Nat.Prime 100799 :=
  certified_prime (a:=17) (f:=[(2, 1), (101, 1), (499, 1)]) (.cons p2 (.cons p101 (.cons p499 .nil))) (by decide +kernel)
private theorem p10050063497 : Nat.Prime 10050063497 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (11, 2), (103, 1), (100799, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p100799 .nil)))) (by decide +kernel)
private theorem row25061 : Covered 25061 25062 :=
  one (certified_pair (j:=25061) (d:=999) p10050061499 p10050063497 (by decide +kernel))
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p329299 : Nat.Prime 329299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p773 .nil)))) (by decide +kernel)
private theorem p10050864079 : Nat.Prime 10050864079 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5087, 1), (329299, 1)]) (.cons p2 (.cons p3 (.cons p5087 (.cons p329299 .nil)))) (by decide +kernel)
private theorem p14694247 : Nat.Prime 14694247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (139, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p839 .nil))))) (by decide +kernel)
private theorem p10050864949 : Nat.Prime 10050864949 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (14694247, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p14694247 .nil)))) (by decide +kernel)
private theorem row25062 : Covered 25062 25063 :=
  one (certified_pair (j:=25062) (d:=435) p10050864079 p10050864949 (by decide +kernel))
private theorem p318979 : Nat.Prime 318979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 .nil)))) (by decide +kernel)
private theorem p2512916563 : Nat.Prime 2512916563 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (13, 1), (101, 1), (318979, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 (.cons p318979 .nil))))) (by decide +kernel)
private theorem p10051666253 : Nat.Prime 10051666253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2512916563, 1)]) (.cons p2 (.cons p2512916563 .nil)) (by decide +kernel)
private theorem p41263 : Nat.Prime 41263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p143595241 : Nat.Prime 143595241 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (41263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p41263 .nil))))) (by decide +kernel)
private theorem p10051666871 : Nat.Prime 10051666871 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (143595241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p143595241 .nil)))) (by decide +kernel)
private theorem row25063 : Covered 25063 25064 :=
  one (certified_pair (j:=25063) (d:=309) p10051666253 p10051666871 (by decide +kernel))
private theorem p11351 : Nat.Prime 11351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (227, 1)]) (.cons p2 (.cons p5 (.cons p227 .nil))) (by decide +kernel)
private theorem p15269 : Nat.Prime 15269 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (347, 1)]) (.cons p2 (.cons p11 (.cons p347 .nil))) (by decide +kernel)
private theorem p10052468303 : Nat.Prime 10052468303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (11351, 1), (15269, 1)]) (.cons p2 (.cons p29 (.cons p11351 (.cons p15269 .nil)))) (by decide +kernel)
private theorem p19751 : Nat.Prime 19751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p502623449 : Nat.Prime 502623449 :=
  certified_prime (a:=3) (f:=[(2, 3), (3181, 1), (19751, 1)]) (.cons p2 (.cons p3181 (.cons p19751 .nil))) (by decide +kernel)
private theorem p10052468981 : Nat.Prime 10052468981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (502623449, 1)]) (.cons p2 (.cons p5 (.cons p502623449 .nil))) (by decide +kernel)
private theorem row25064 : Covered 25064 25065 :=
  one (certified_pair (j:=25064) (d:=339) p10052468303 p10052468981 (by decide +kernel))
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p1480163 : Nat.Prime 1480163 :=
  certified_prime (a:=2) (f:=[(2, 1), (199, 1), (3719, 1)]) (.cons p2 (.cons p199 (.cons p3719 .nil))) (by decide +kernel)
private theorem p2960327 : Nat.Prime 2960327 :=
  certified_prime (a:=5) (f:=[(2, 1), (1480163, 1)]) (.cons p2 (.cons p1480163 .nil)) (by decide +kernel)
private theorem p1675545083 : Nat.Prime 1675545083 :=
  certified_prime (a:=2) (f:=[(2, 1), (283, 1), (2960327, 1)]) (.cons p2 (.cons p283 (.cons p2960327 .nil))) (by decide +kernel)
private theorem p10053270499 : Nat.Prime 10053270499 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1675545083, 1)]) (.cons p2 (.cons p3 (.cons p1675545083 .nil))) (by decide +kernel)
private theorem p3173381 : Nat.Prime 3173381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (1193, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p10053271009 : Nat.Prime 10053271009 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 5), (3, 2), (11, 1), (3173381, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3173381 .nil)))) (by decide +kernel)
private theorem row25065 : Covered 25065 25066 :=
  one (certified_pair (j:=25065) (d:=255) p10053270499 p10053271009 (by decide +kernel))
private theorem p2730601 : Nat.Prime 2730601 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 2), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p10054072883 : Nat.Prime 10054072883 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (263, 1), (2730601, 1)]) (.cons p2 (.cons p7 (.cons p263 (.cons p2730601 .nil)))) (by decide +kernel)
private theorem p78853 : Nat.Prime 78853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (6571, 1)]) (.cons p2 (.cons p3 (.cons p6571 .nil))) (by decide +kernel)
private theorem p10054072913 : Nat.Prime 10054072913 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (613, 1), (78853, 1)]) (.cons p2 (.cons p13 (.cons p613 (.cons p78853 .nil)))) (by decide +kernel)
private theorem row25066 : Covered 25066 25067 :=
  one (certified_pair (j:=25066) (d:=15) p10054072883 p10054072913 (by decide +kernel))
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p352481 : Nat.Prime 352481 :=
  certified_prime (a:=7) (f:=[(2, 5), (5, 1), (2203, 1)]) (.cons p2 (.cons p5 (.cons p2203 .nil))) (by decide +kernel)
private theorem p10054873007 : Nat.Prime 10054873007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (839, 1), (352481, 1)]) (.cons p2 (.cons p17 (.cons p839 (.cons p352481 .nil)))) (by decide +kernel)
private theorem p343639 : Nat.Prime 343639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (17, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1123 .nil)))) (by decide +kernel)
private theorem p10054877141 : Nat.Prime 10054877141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (19, 1), (343639, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p343639 .nil)))))) (by decide +kernel)
private theorem row25067 : Covered 25067 25068 :=
  one (certified_pair (j:=25067) (d:=2067) p10054873007 p10054877141 (by decide +kernel))
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p3080783 : Nat.Prime 3080783 :=
  certified_prime (a:=5) (f:=[(2, 1), (263, 1), (5857, 1)]) (.cons p2 (.cons p263 (.cons p5857 .nil))) (by decide +kernel)
private theorem p10055675713 : Nat.Prime 10055675713 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (17, 1), (3080783, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3080783 .nil)))) (by decide +kernel)
private theorem p10331 : Nat.Prime 10331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p1033 .nil))) (by decide +kernel)
private theorem p10055678851 : Nat.Prime 10055678851 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 3), (5, 2), (7, 1), (103, 1), (10331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p103 (.cons p10331 .nil)))))) (by decide +kernel)
private theorem row25068 : Covered 25068 25069 :=
  one (certified_pair (j:=25068) (d:=1569) p10055675713 p10055678851 (by decide +kernel))
private theorem p10056479297 : Nat.Prime 10056479297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (19, 1), (113, 1), (163, 1), (449, 1)]) (.cons p2 (.cons p19 (.cons p113 (.cons p163 (.cons p449 .nil))))) (by decide +kernel)
private theorem p7829 : Nat.Prime 7829 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (103, 1)]) (.cons p2 (.cons p19 (.cons p103 .nil))) (by decide +kernel)
private theorem p62633 : Nat.Prime 62633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7829, 1)]) (.cons p2 (.cons p7829 .nil)) (by decide +kernel)
private theorem p10056479747 : Nat.Prime 10056479747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (1867, 1), (62633, 1)]) (.cons p2 (.cons p43 (.cons p1867 (.cons p62633 .nil)))) (by decide +kernel)
private theorem row25069 : Covered 25069 25070 :=
  one (certified_pair (j:=25069) (d:=225) p10056479297 p10056479747 (by decide +kernel))
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p32029559 : Nat.Prime 32029559 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (367, 1), (3967, 1)]) (.cons p2 (.cons p11 (.cons p367 (.cons p3967 .nil)))) (by decide +kernel)
private theorem p10057281527 : Nat.Prime 10057281527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (157, 1), (32029559, 1)]) (.cons p2 (.cons p157 (.cons p32029559 .nil))) (by decide +kernel)
private theorem p1011799 : Nat.Prime 1011799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (41, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p457 .nil)))) (by decide +kernel)
private theorem p10057282061 : Nat.Prime 10057282061 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (71, 1), (1011799, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p1011799 .nil))))) (by decide +kernel)
private theorem row25070 : Covered 25070 25071 :=
  one (certified_pair (j:=25070) (d:=267) p10057281527 p10057282061 (by decide +kernel))
private theorem p12699601 : Nat.Prime 12699601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (19, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p557 .nil))))) (by decide +kernel)
private theorem p10058083993 : Nat.Prime 10058083993 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (12699601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p12699601 .nil)))) (by decide +kernel)
private theorem p12060053 : Nat.Prime 12060053 :=
  certified_prime (a:=2) (f:=[(2, 2), (1021, 1), (2953, 1)]) (.cons p2 (.cons p1021 (.cons p2953 .nil))) (by decide +kernel)
private theorem p10058084203 : Nat.Prime 10058084203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (139, 1), (12060053, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p12060053 .nil)))) (by decide +kernel)
private theorem row25071 : Covered 25071 25072 :=
  one (certified_pair (j:=25071) (d:=105) p10058083993 p10058084203 (by decide +kernel))
private theorem p2655461 : Nat.Prime 2655461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (4283, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p4283 .nil)))) (by decide +kernel)
private theorem p10058886269 : Nat.Prime 10058886269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (947, 1), (2655461, 1)]) (.cons p2 (.cons p947 (.cons p2655461 .nil))) (by decide +kernel)
private theorem p27893 : Nat.Prime 27893 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (367, 1)]) (.cons p2 (.cons p19 (.cons p367 .nil))) (by decide +kernel)
private theorem p7363753 : Nat.Prime 7363753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (27893, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p27893 .nil)))) (by decide +kernel)
private theorem p10058886599 : Nat.Prime 10058886599 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (683, 1), (7363753, 1)]) (.cons p2 (.cons p683 (.cons p7363753 .nil))) (by decide +kernel)
private theorem row25072 : Covered 25072 25073 :=
  one (certified_pair (j:=25072) (d:=165) p10058886269 p10058886599 (by decide +kernel))
private theorem p41603 : Nat.Prime 41603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p10059688607 : Nat.Prime 10059688607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (379, 1), (41603, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p379 (.cons p41603 .nil))))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p227533 : Nat.Prime 227533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p283 .nil)))) (by decide +kernel)
private theorem p10059688997 : Nat.Prime 10059688997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (1579, 1), (227533, 1)]) (.cons p2 (.cons p7 (.cons p1579 (.cons p227533 .nil)))) (by decide +kernel)
private theorem row25073 : Covered 25073 25074 :=
  one (certified_pair (j:=25073) (d:=195) p10059688607 p10059688997 (by decide +kernel))
private theorem p127219 : Nat.Prime 127219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p233 .nil))))) (by decide +kernel)
private theorem p1272191 : Nat.Prime 1272191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (127219, 1)]) (.cons p2 (.cons p5 (.cons p127219 .nil))) (by decide +kernel)
private theorem p2544383 : Nat.Prime 2544383 :=
  certified_prime (a:=5) (f:=[(2, 1), (1272191, 1)]) (.cons p2 (.cons p1272191 .nil)) (by decide +kernel)
private theorem p10060490383 : Nat.Prime 10060490383 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (659, 1), (2544383, 1)]) (.cons p2 (.cons p3 (.cons p659 (.cons p2544383 .nil)))) (by decide +kernel)
private theorem p21577 : Nat.Prime 21577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p10060492021 : Nat.Prime 10060492021 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (409, 1), (21577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p409 (.cons p21577 .nil)))))) (by decide +kernel)
private theorem row25074 : Covered 25074 25075 :=
  one (certified_pair (j:=25074) (d:=819) p10060490383 p10060492021 (by decide +kernel))
private theorem p51071 : Nat.Prime 51071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (5107, 1)]) (.cons p2 (.cons p5 (.cons p5107 .nil))) (by decide +kernel)
private theorem p10061293427 : Nat.Prime 10061293427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (137, 1), (719, 1), (51071, 1)]) (.cons p2 (.cons p137 (.cons p719 (.cons p51071 .nil)))) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p120929 : Nat.Prime 120929 :=
  certified_prime (a:=3) (f:=[(2, 5), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p9674321 : Nat.Prime 9674321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (120929, 1)]) (.cons p2 (.cons p5 (.cons p120929 .nil))) (by decide +kernel)
private theorem p10061293841 : Nat.Prime 10061293841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (9674321, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p9674321 .nil)))) (by decide +kernel)
private theorem row25075 : Covered 25075 25076 :=
  one (certified_pair (j:=25075) (d:=207) p10061293427 p10061293841 (by decide +kernel))
private theorem p6835663 : Nat.Prime 6835663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (307, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p314440499 : Nat.Prime 314440499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (6835663, 1)]) (.cons p2 (.cons p23 (.cons p6835663 .nil))) (by decide +kernel)
private theorem p10062095969 : Nat.Prime 10062095969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (314440499, 1)]) (.cons p2 (.cons p314440499 .nil)) (by decide +kernel)
private theorem p2513011 : Nat.Prime 2513011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (211, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p397 .nil))))) (by decide +kernel)
private theorem p55286243 : Nat.Prime 55286243 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2513011, 1)]) (.cons p2 (.cons p11 (.cons p2513011 .nil))) (by decide +kernel)
private theorem p10062096227 : Nat.Prime 10062096227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (55286243, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p55286243 .nil)))) (by decide +kernel)
private theorem row25076 : Covered 25076 25077 :=
  one (certified_pair (j:=25076) (d:=129) p10062095969 p10062096227 (by decide +kernel))
private theorem p482633 : Nat.Prime 482633 :=
  certified_prime (a:=6) (f:=[(2, 3), (23, 1), (43, 1), (61, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p61 .nil)))) (by decide +kernel)
private theorem p10062898051 : Nat.Prime 10062898051 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (139, 1), (482633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p482633 .nil))))) (by decide +kernel)
private theorem p1455859 : Nat.Prime 1455859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1), (2789, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2789 .nil)))) (by decide +kernel)
private theorem p5823437 : Nat.Prime 5823437 :=
  certified_prime (a:=2) (f:=[(2, 2), (1455859, 1)]) (.cons p2 (.cons p1455859 .nil)) (by decide +kernel)
private theorem p10062899137 : Nat.Prime 10062899137 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 3), (5823437, 1)]) (.cons p2 (.cons p3 (.cons p5823437 .nil))) (by decide +kernel)
private theorem row25077 : Covered 25077 25078 :=
  one (certified_pair (j:=25077) (d:=543) p10062898051 p10062899137 (by decide +kernel))
private theorem p314707 : Nat.Prime 314707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p127 .nil))))) (by decide +kernel)
private theorem p10063700447 : Nat.Prime 10063700447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59, 1), (271, 1), (314707, 1)]) (.cons p2 (.cons p59 (.cons p271 (.cons p314707 .nil)))) (by decide +kernel)
private theorem p88789 : Nat.Prime 88789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p7813433 : Nat.Prime 7813433 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (88789, 1)]) (.cons p2 (.cons p11 (.cons p88789 .nil))) (by decide +kernel)
private theorem p109388063 : Nat.Prime 109388063 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (7813433, 1)]) (.cons p2 (.cons p7 (.cons p7813433 .nil))) (by decide +kernel)
private theorem p10063701797 : Nat.Prime 10063701797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (109388063, 1)]) (.cons p2 (.cons p23 (.cons p109388063 .nil))) (by decide +kernel)
private theorem row25078 : Covered 25078 25079 :=
  one (certified_pair (j:=25078) (d:=675) p10063700447 p10063701797 (by decide +kernel))
private theorem p10391 : Nat.Prime 10391 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (1039, 1)]) (.cons p2 (.cons p5 (.cons p1039 .nil))) (by decide +kernel)
private theorem p332513 : Nat.Prime 332513 :=
  certified_prime (a:=3) (f:=[(2, 5), (10391, 1)]) (.cons p2 (.cons p10391 .nil)) (by decide +kernel)
private theorem p5032251743 : Nat.Prime 5032251743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (47, 1), (332513, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 (.cons p332513 .nil))))) (by decide +kernel)
private theorem p10064503487 : Nat.Prime 10064503487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5032251743, 1)]) (.cons p2 (.cons p5032251743 .nil)) (by decide +kernel)
private theorem p32191 : Nat.Prime 32191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p193147 : Nat.Prime 193147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (32191, 1)]) (.cons p2 (.cons p3 (.cons p32191 .nil))) (by decide +kernel)
private theorem p10064503877 : Nat.Prime 10064503877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (1861, 1), (193147, 1)]) (.cons p2 (.cons p7 (.cons p1861 (.cons p193147 .nil)))) (by decide +kernel)
private theorem row25079 : Covered 25079 25080 :=
  one (certified_pair (j:=25079) (d:=195) p10064503487 p10064503877 (by decide +kernel))
private theorem p19319 : Nat.Prime 19319 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (743, 1)]) (.cons p2 (.cons p13 (.cons p743 .nil))) (by decide +kernel)
private theorem p38639 : Nat.Prime 38639 :=
  certified_prime (a:=29) (f:=[(2, 1), (19319, 1)]) (.cons p2 (.cons p19319 .nil)) (by decide +kernel)
private theorem p12519037 : Nat.Prime 12519037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (38639, 1)]) (.cons p2 (.cons p3 (.cons p38639 .nil))) (by decide +kernel)
private theorem p10065305749 : Nat.Prime 10065305749 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (12519037, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p12519037 .nil)))) (by decide +kernel)
private theorem p204679 : Nat.Prime 204679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (83, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p137 .nil)))) (by decide +kernel)
private theorem p818717 : Nat.Prime 818717 :=
  certified_prime (a:=2) (f:=[(2, 2), (204679, 1)]) (.cons p2 (.cons p204679 .nil)) (by decide +kernel)
private theorem p10065306799 : Nat.Prime 10065306799 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (683, 1), (818717, 1)]) (.cons p2 (.cons p3 (.cons p683 (.cons p818717 .nil)))) (by decide +kernel)
private theorem row25080 : Covered 25080 25081 :=
  one (certified_pair (j:=25080) (d:=525) p10065305749 p10065306799 (by decide +kernel))
private theorem p154787 : Nat.Prime 154787 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (401, 1)]) (.cons p2 (.cons p193 (.cons p401 .nil))) (by decide +kernel)
private theorem p228775187 : Nat.Prime 228775187 :=
  certified_prime (a:=2) (f:=[(2, 1), (739, 1), (154787, 1)]) (.cons p2 (.cons p739 (.cons p154787 .nil))) (by decide +kernel)
private theorem p10066108229 : Nat.Prime 10066108229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (228775187, 1)]) (.cons p2 (.cons p11 (.cons p228775187 .nil))) (by decide +kernel)
private theorem p21147289 : Nat.Prime 21147289 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (277, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p3181 .nil)))) (by decide +kernel)
private theorem p5033054783 : Nat.Prime 5033054783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (21147289, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p21147289 .nil)))) (by decide +kernel)
private theorem p10066109567 : Nat.Prime 10066109567 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5033054783, 1)]) (.cons p2 (.cons p5033054783 .nil)) (by decide +kernel)
private theorem row25081 : Covered 25081 25082 :=
  one (certified_pair (j:=25081) (d:=669) p10066108229 p10066109567 (by decide +kernel))
private theorem p16132871 : Nat.Prime 16132871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (193, 1), (643, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p193 (.cons p643 .nil))))) (by decide +kernel)
private theorem p2516727877 : Nat.Prime 2516727877 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (16132871, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p16132871 .nil)))) (by decide +kernel)
private theorem p10066911509 : Nat.Prime 10066911509 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2516727877, 1)]) (.cons p2 (.cons p2516727877 .nil)) (by decide +kernel)
private theorem p66739 : Nat.Prime 66739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 .nil)))) (by decide +kernel)
private theorem p12013021 : Nat.Prime 12013021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (66739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p66739 .nil)))) (by decide +kernel)
private theorem p10066911599 : Nat.Prime 10066911599 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (419, 1), (12013021, 1)]) (.cons p2 (.cons p419 (.cons p12013021 .nil))) (by decide +kernel)
private theorem row25082 : Covered 25082 25083 :=
  one (certified_pair (j:=25082) (d:=45) p10066911509 p10066911599 (by decide +kernel))
private theorem p87103 : Nat.Prime 87103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p104872013 : Nat.Prime 104872013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (87103, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p87103 .nil)))) (by decide +kernel)
private theorem p209744027 : Nat.Prime 209744027 :=
  certified_prime (a:=2) (f:=[(2, 1), (104872013, 1)]) (.cons p2 (.cons p104872013 .nil)) (by decide +kernel)
private theorem p10067713297 : Nat.Prime 10067713297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (209744027, 1)]) (.cons p2 (.cons p3 (.cons p209744027 .nil))) (by decide +kernel)
private theorem p54127501 : Nat.Prime 54127501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 4), (7, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1031 .nil))))) (by decide +kernel)
private theorem p10067715187 : Nat.Prime 10067715187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (54127501, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p54127501 .nil)))) (by decide +kernel)
private theorem row25083 : Covered 25083 25084 :=
  one (certified_pair (j:=25083) (d:=945) p10067713297 p10067715187 (by decide +kernel))
private theorem p49355473 : Nat.Prime 49355473 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (31, 1), (41, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p809 .nil))))) (by decide +kernel)
private theorem p296132839 : Nat.Prime 296132839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (49355473, 1)]) (.cons p2 (.cons p3 (.cons p49355473 .nil))) (by decide +kernel)
private theorem p10068516527 : Nat.Prime 10068516527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (296132839, 1)]) (.cons p2 (.cons p17 (.cons p296132839 .nil))) (by decide +kernel)
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p359589907 : Nat.Prime 359589907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (263, 1), (5843, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p263 (.cons p5843 .nil))))) (by decide +kernel)
private theorem p10068517397 : Nat.Prime 10068517397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (359589907, 1)]) (.cons p2 (.cons p7 (.cons p359589907 .nil))) (by decide +kernel)
private theorem row25084 : Covered 25084 25085 :=
  one (certified_pair (j:=25084) (d:=435) p10068516527 p10068517397 (by decide +kernel))
private theorem p45853 : Nat.Prime 45853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p3821 .nil))) (by decide +kernel)
private theorem p16507081 : Nat.Prime 16507081 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (45853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p45853 .nil)))) (by decide +kernel)
private theorem p10069319411 : Nat.Prime 10069319411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (16507081, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p16507081 .nil)))) (by decide +kernel)
private theorem p292849 : Nat.Prime 292849 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (6101, 1)]) (.cons p2 (.cons p3 (.cons p6101 .nil))) (by decide +kernel)
private theorem p10069320017 : Nat.Prime 10069320017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (307, 1), (292849, 1)]) (.cons p2 (.cons p7 (.cons p307 (.cons p292849 .nil)))) (by decide +kernel)
private theorem row25085 : Covered 25085 25086 :=
  one (certified_pair (j:=25085) (d:=303) p10069319411 p10069320017 (by decide +kernel))
private theorem p20979421 : Nat.Prime 20979421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p239 .nil))))))) (by decide +kernel)
private theorem p839176841 : Nat.Prime 839176841 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (20979421, 1)]) (.cons p2 (.cons p5 (.cons p20979421 .nil))) (by decide +kernel)
private theorem p10070122093 : Nat.Prime 10070122093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (839176841, 1)]) (.cons p2 (.cons p3 (.cons p839176841 .nil))) (by decide +kernel)
private theorem p3930571 : Nat.Prime 3930571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p367 .nil)))))) (by decide +kernel)
private theorem p10070122903 : Nat.Prime 10070122903 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (3930571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p3930571 .nil))))) (by decide +kernel)
private theorem row25086 : Covered 25086 25087 :=
  one (certified_pair (j:=25086) (d:=405) p10070122093 p10070122903 (by decide +kernel))
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p28697 : Nat.Prime 28697 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (211, 1)]) (.cons p2 (.cons p17 (.cons p211 .nil))) (by decide +kernel)
private theorem p1007092519 : Nat.Prime 1007092519 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5849, 1), (28697, 1)]) (.cons p2 (.cons p3 (.cons p5849 (.cons p28697 .nil)))) (by decide +kernel)
private theorem p10070925191 : Nat.Prime 10070925191 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (1007092519, 1)]) (.cons p2 (.cons p5 (.cons p1007092519 .nil))) (by decide +kernel)
private theorem p17911 : Nat.Prime 17911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p10070925437 : Nat.Prime 10070925437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (983, 1), (17911, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p983 (.cons p17911 .nil))))) (by decide +kernel)
private theorem row25087 : Covered 25087 25088 :=
  one (certified_pair (j:=25087) (d:=123) p10070925191 p10070925437 (by decide +kernel))

theorem block24576 : Covered 24576 25088 :=
  (join (join (join (join (join (join (join (join (join row24576 row24577) (join row24578 row24579)) (join (join row24580 row24581) (join row24582 row24583))) (join (join (join row24584 row24585) (join row24586 row24587)) (join (join row24588 row24589) (join row24590 row24591)))) (join (join (join (join row24592 row24593) (join row24594 row24595)) (join (join row24596 row24597) (join row24598 row24599))) (join (join (join row24600 row24601) (join row24602 row24603)) (join (join row24604 row24605) (join row24606 row24607))))) (join (join (join (join (join row24608 row24609) (join row24610 row24611)) (join (join row24612 row24613) (join row24614 row24615))) (join (join (join row24616 row24617) (join row24618 row24619)) (join (join row24620 row24621) (join row24622 row24623)))) (join (join (join (join row24624 row24625) (join row24626 row24627)) (join (join row24628 row24629) (join row24630 row24631))) (join (join (join row24632 row24633) (join row24634 row24635)) (join (join row24636 row24637) (join row24638 row24639)))))) (join (join (join (join (join (join row24640 row24641) (join row24642 row24643)) (join (join row24644 row24645) (join row24646 row24647))) (join (join (join row24648 row24649) (join row24650 row24651)) (join (join row24652 row24653) (join row24654 row24655)))) (join (join (join (join row24656 row24657) (join row24658 row24659)) (join (join row24660 row24661) (join row24662 row24663))) (join (join (join row24664 row24665) (join row24666 row24667)) (join (join row24668 row24669) (join row24670 row24671))))) (join (join (join (join (join row24672 row24673) (join row24674 row24675)) (join (join row24676 row24677) (join row24678 row24679))) (join (join (join row24680 row24681) (join row24682 row24683)) (join (join row24684 row24685) (join row24686 row24687)))) (join (join (join (join row24688 row24689) (join row24690 row24691)) (join (join row24692 row24693) (join row24694 row24695))) (join (join (join row24696 row24697) (join row24698 row24699)) (join (join row24700 row24701) (join row24702 row24703))))))) (join (join (join (join (join (join (join row24704 row24705) (join row24706 row24707)) (join (join row24708 row24709) (join row24710 row24711))) (join (join (join row24712 row24713) (join row24714 row24715)) (join (join row24716 row24717) (join row24718 row24719)))) (join (join (join (join row24720 row24721) (join row24722 row24723)) (join (join row24724 row24725) (join row24726 row24727))) (join (join (join row24728 row24729) (join row24730 row24731)) (join (join row24732 row24733) (join row24734 row24735))))) (join (join (join (join (join row24736 row24737) (join row24738 row24739)) (join (join row24740 row24741) (join row24742 row24743))) (join (join (join row24744 row24745) (join row24746 row24747)) (join (join row24748 row24749) (join row24750 row24751)))) (join (join (join (join row24752 row24753) (join row24754 row24755)) (join (join row24756 row24757) (join row24758 row24759))) (join (join (join row24760 row24761) (join row24762 row24763)) (join (join row24764 row24765) (join row24766 row24767)))))) (join (join (join (join (join (join row24768 row24769) (join row24770 row24771)) (join (join row24772 row24773) (join row24774 row24775))) (join (join (join row24776 row24777) (join row24778 row24779)) (join (join row24780 row24781) (join row24782 row24783)))) (join (join (join (join row24784 row24785) (join row24786 row24787)) (join (join row24788 row24789) (join row24790 row24791))) (join (join (join row24792 row24793) (join row24794 row24795)) (join (join row24796 row24797) (join row24798 row24799))))) (join (join (join (join (join row24800 row24801) (join row24802 row24803)) (join (join row24804 row24805) (join row24806 row24807))) (join (join (join row24808 row24809) (join row24810 row24811)) (join (join row24812 row24813) (join row24814 row24815)))) (join (join (join (join row24816 row24817) (join row24818 row24819)) (join (join row24820 row24821) (join row24822 row24823))) (join (join (join row24824 row24825) (join row24826 row24827)) (join (join row24828 row24829) (join row24830 row24831)))))))) (join (join (join (join (join (join (join (join row24832 row24833) (join row24834 row24835)) (join (join row24836 row24837) (join row24838 row24839))) (join (join (join row24840 row24841) (join row24842 row24843)) (join (join row24844 row24845) (join row24846 row24847)))) (join (join (join (join row24848 row24849) (join row24850 row24851)) (join (join row24852 row24853) (join row24854 row24855))) (join (join (join row24856 row24857) (join row24858 row24859)) (join (join row24860 row24861) (join row24862 row24863))))) (join (join (join (join (join row24864 row24865) (join row24866 row24867)) (join (join row24868 row24869) (join row24870 row24871))) (join (join (join row24872 row24873) (join row24874 row24875)) (join (join row24876 row24877) (join row24878 row24879)))) (join (join (join (join row24880 row24881) (join row24882 row24883)) (join (join row24884 row24885) (join row24886 row24887))) (join (join (join row24888 row24889) (join row24890 row24891)) (join (join row24892 row24893) (join row24894 row24895)))))) (join (join (join (join (join (join row24896 row24897) (join row24898 row24899)) (join (join row24900 row24901) (join row24902 row24903))) (join (join (join row24904 row24905) (join row24906 row24907)) (join (join row24908 row24909) (join row24910 row24911)))) (join (join (join (join row24912 row24913) (join row24914 row24915)) (join (join row24916 row24917) (join row24918 row24919))) (join (join (join row24920 row24921) (join row24922 row24923)) (join (join row24924 row24925) (join row24926 row24927))))) (join (join (join (join (join row24928 row24929) (join row24930 row24931)) (join (join row24932 row24933) (join row24934 row24935))) (join (join (join row24936 row24937) (join row24938 row24939)) (join (join row24940 row24941) (join row24942 row24943)))) (join (join (join (join row24944 row24945) (join row24946 row24947)) (join (join row24948 row24949) (join row24950 row24951))) (join (join (join row24952 row24953) (join row24954 row24955)) (join (join row24956 row24957) (join row24958 row24959))))))) (join (join (join (join (join (join (join row24960 row24961) (join row24962 row24963)) (join (join row24964 row24965) (join row24966 row24967))) (join (join (join row24968 row24969) (join row24970 row24971)) (join (join row24972 row24973) (join row24974 row24975)))) (join (join (join (join row24976 row24977) (join row24978 row24979)) (join (join row24980 row24981) (join row24982 row24983))) (join (join (join row24984 row24985) (join row24986 row24987)) (join (join row24988 row24989) (join row24990 row24991))))) (join (join (join (join (join row24992 row24993) (join row24994 row24995)) (join (join row24996 row24997) (join row24998 row24999))) (join (join (join row25000 row25001) (join row25002 row25003)) (join (join row25004 row25005) (join row25006 row25007)))) (join (join (join (join row25008 row25009) (join row25010 row25011)) (join (join row25012 row25013) (join row25014 row25015))) (join (join (join row25016 row25017) (join row25018 row25019)) (join (join row25020 row25021) (join row25022 row25023)))))) (join (join (join (join (join (join row25024 row25025) (join row25026 row25027)) (join (join row25028 row25029) (join row25030 row25031))) (join (join (join row25032 row25033) (join row25034 row25035)) (join (join row25036 row25037) (join row25038 row25039)))) (join (join (join (join row25040 row25041) (join row25042 row25043)) (join (join row25044 row25045) (join row25046 row25047))) (join (join (join row25048 row25049) (join row25050 row25051)) (join (join row25052 row25053) (join row25054 row25055))))) (join (join (join (join (join row25056 row25057) (join row25058 row25059)) (join (join row25060 row25061) (join row25062 row25063))) (join (join (join row25064 row25065) (join row25066 row25067)) (join (join row25068 row25069) (join row25070 row25071)))) (join (join (join (join row25072 row25073) (join row25074 row25075)) (join (join row25076 row25077) (join row25078 row25079))) (join (join (join row25080 row25081) (join row25082 row25083)) (join (join row25084 row25085) (join row25086 row25087)))))))))

end Erdos470PrimePairs.Finite
