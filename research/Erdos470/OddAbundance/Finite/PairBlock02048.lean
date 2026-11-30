module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p2100221 : Nat.Prime 2100221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p607 .nil)))) (by decide +kernel)
private theorem p67207073 : Nat.Prime 67207073 :=
  certified_prime (a:=3) (f:=[(2, 5), (2100221, 1)]) (.cons p2 (.cons p2100221 .nil)) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p67207331 : Nat.Prime 67207331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2539, 1), (2647, 1)]) (.cons p2 (.cons p5 (.cons p2539 (.cons p2647 .nil)))) (by decide +kernel)
private theorem row2048 : Covered 2048 2049 :=
  one (certified_pair (j:=2048) (d:=129) p67207073 p67207331 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p67272091 : Nat.Prime 67272091 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (941, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p941 (.cons p2383 .nil))))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p67273513 : Nat.Prime 67273513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (509, 1), (5507, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p5507 .nil)))) (by decide +kernel)
private theorem row2049 : Covered 2049 2050 :=
  one (certified_pair (j:=2049) (d:=711) p67272091 p67273513 (by decide +kernel))
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6311 : Nat.Prime 6311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p631 .nil))) (by decide +kernel)
private theorem p67338371 : Nat.Prime 67338371 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (97, 1), (6311, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 (.cons p6311 .nil))))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p15473 : Nat.Prime 15473 :=
  certified_prime (a:=3) (f:=[(2, 4), (967, 1)]) (.cons p2 (.cons p967 .nil)) (by decide +kernel)
private theorem p67338497 : Nat.Prime 67338497 :=
  certified_prime (a:=3) (f:=[(2, 8), (17, 1), (15473, 1)]) (.cons p2 (.cons p17 (.cons p15473 .nil))) (by decide +kernel)
private theorem row2050 : Covered 2050 2051 :=
  one (certified_pair (j:=2050) (d:=63) p67338371 p67338497 (by decide +kernel))
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1982467 : Nat.Prime 1982467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (241, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p457 .nil)))) (by decide +kernel)
private theorem p67403879 : Nat.Prime 67403879 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (1982467, 1)]) (.cons p2 (.cons p17 (.cons p1982467 .nil))) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p2407297 : Nat.Prime 2407297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (6269, 1)]) (.cons p2 (.cons p3 (.cons p6269 .nil))) (by decide +kernel)
private theorem p67404317 : Nat.Prime 67404317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2407297, 1)]) (.cons p2 (.cons p7 (.cons p2407297 .nil))) (by decide +kernel)
private theorem row2051 : Covered 2051 2052 :=
  one (certified_pair (j:=2051) (d:=219) p67403879 p67404317 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p11244943 : Nat.Prime 11244943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (457, 1), (1367, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p1367 .nil)))) (by decide +kernel)
private theorem p67469659 : Nat.Prime 67469659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11244943, 1)]) (.cons p2 (.cons p3 (.cons p11244943 .nil))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p34283 : Nat.Prime 34283 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (281, 1)]) (.cons p2 (.cons p61 (.cons p281 .nil))) (by decide +kernel)
private theorem p68567 : Nat.Prime 68567 :=
  certified_prime (a:=5) (f:=[(2, 1), (34283, 1)]) (.cons p2 (.cons p34283 .nil)) (by decide +kernel)
private theorem p67469929 : Nat.Prime 67469929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (41, 1), (68567, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p68567 .nil)))) (by decide +kernel)
private theorem row2052 : Covered 2052 2053 :=
  one (certified_pair (j:=2052) (d:=135) p67469659 p67469929 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p67535483 : Nat.Prime 67535483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1721, 1), (2803, 1)]) (.cons p2 (.cons p7 (.cons p1721 (.cons p2803 .nil)))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p99317 : Nat.Prime 99317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3547, 1)]) (.cons p2 (.cons p7 (.cons p3547 .nil))) (by decide +kernel)
private theorem p67535561 : Nat.Prime 67535561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (99317, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p99317 .nil)))) (by decide +kernel)
private theorem row2053 : Covered 2053 2054 :=
  one (certified_pair (j:=2053) (d:=39) p67535483 p67535561 (by decide +kernel))
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p33073 : Nat.Prime 33073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p67601213 : Nat.Prime 67601213 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (73, 1), (33073, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p33073 .nil)))) (by decide +kernel)
private theorem p79531 : Nat.Prime 79531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p241 .nil))))) (by decide +kernel)
private theorem p67601351 : Nat.Prime 67601351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (17, 1), (79531, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p79531 .nil)))) (by decide +kernel)
private theorem row2054 : Covered 2054 2055 :=
  one (certified_pair (j:=2054) (d:=69) p67601213 p67601351 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p67666411 : Nat.Prime 67666411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (19, 1), (5653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p5653 .nil)))))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2819489 : Nat.Prime 2819489 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (41, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p307 .nil)))) (by decide +kernel)
private theorem p67667737 : Nat.Prime 67667737 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (2819489, 1)]) (.cons p2 (.cons p3 (.cons p2819489 .nil))) (by decide +kernel)
private theorem row2055 : Covered 2055 2056 :=
  one (certified_pair (j:=2055) (d:=663) p67666411 p67667737 (by decide +kernel))
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p55793 : Nat.Prime 55793 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (317, 1)]) (.cons p2 (.cons p11 (.cons p317 .nil))) (by decide +kernel)
private theorem p67732703 : Nat.Prime 67732703 :=
  certified_prime (a:=5) (f:=[(2, 1), (607, 1), (55793, 1)]) (.cons p2 (.cons p607 (.cons p55793 .nil))) (by decide +kernel)
private theorem p345577 : Nat.Prime 345577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p67733093 : Nat.Prime 67733093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (345577, 1)]) (.cons p2 (.cons p7 (.cons p345577 .nil))) (by decide +kernel)
private theorem row2056 : Covered 2056 2057 :=
  one (certified_pair (j:=2056) (d:=195) p67732703 p67733093 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p28949 : Nat.Prime 28949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7237, 1)]) (.cons p2 (.cons p7237 .nil)) (by decide +kernel)
private theorem p67798559 : Nat.Prime 67798559 :=
  certified_prime (a:=11) (f:=[(2, 1), (1171, 1), (28949, 1)]) (.cons p2 (.cons p1171 (.cons p28949 .nil))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p9349 : Nat.Prime 9349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p67798949 : Nat.Prime 67798949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1), (9349, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p9349 .nil)))) (by decide +kernel)
private theorem row2057 : Covered 2057 2058 :=
  one (certified_pair (j:=2057) (d:=195) p67798559 p67798949 (by decide +kernel))
private theorem p12007 : Nat.Prime 12007 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p72043 : Nat.Prime 72043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (12007, 1)]) (.cons p2 (.cons p3 (.cons p12007 .nil))) (by decide +kernel)
private theorem p67864507 : Nat.Prime 67864507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (157, 1), (72043, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p72043 .nil)))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p403957 : Nat.Prime 403957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p67864777 : Nat.Prime 67864777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (403957, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p403957 .nil)))) (by decide +kernel)
private theorem row2058 : Covered 2058 2059 :=
  one (certified_pair (j:=2058) (d:=135) p67864507 p67864777 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p8491319 : Nat.Prime 8491319 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (109, 1), (3541, 1)]) (.cons p2 (.cons p11 (.cons p109 (.cons p3541 .nil)))) (by decide +kernel)
private theorem p67930553 : Nat.Prime 67930553 :=
  certified_prime (a:=3) (f:=[(2, 3), (8491319, 1)]) (.cons p2 (.cons p8491319 .nil)) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p25253 : Nat.Prime 25253 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (107, 1)]) (.cons p2 (.cons p59 (.cons p107 .nil))) (by decide +kernel)
private theorem p67930571 : Nat.Prime 67930571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (269, 1), (25253, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p25253 .nil)))) (by decide +kernel)
private theorem row2059 : Covered 2059 2060 :=
  one (certified_pair (j:=2059) (d:=9) p67930553 p67930571 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p23447 : Nat.Prime 23447 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (617, 1)]) (.cons p2 (.cons p19 (.cons p617 .nil))) (by decide +kernel)
private theorem p67996301 : Nat.Prime 67996301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (23447, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p23447 .nil)))) (by decide +kernel)
private theorem p16633 : Nat.Prime 16633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p66533 : Nat.Prime 66533 :=
  certified_prime (a:=2) (f:=[(2, 2), (16633, 1)]) (.cons p2 (.cons p16633 .nil)) (by decide +kernel)
private theorem p67996727 : Nat.Prime 67996727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (73, 1), (66533, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p66533 .nil)))) (by decide +kernel)
private theorem row2060 : Covered 2060 2061 :=
  one (certified_pair (j:=2060) (d:=213) p67996301 p67996727 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p68062447 : Nat.Prime 68062447 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (71, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p2803 .nil))))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p68062549 : Nat.Prime 68062549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1621, 1), (3499, 1)]) (.cons p2 (.cons p3 (.cons p1621 (.cons p3499 .nil)))) (by decide +kernel)
private theorem row2061 : Covered 2061 2062 :=
  one (certified_pair (j:=2061) (d:=51) p68062447 p68062549 (by decide +kernel))
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p25121 : Nat.Prime 25121 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p17032039 : Nat.Prime 17032039 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (113, 1), (25121, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p25121 .nil)))) (by decide +kernel)
private theorem p68128157 : Nat.Prime 68128157 :=
  certified_prime (a:=2) (f:=[(2, 2), (17032039, 1)]) (.cons p2 (.cons p17032039 .nil)) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p29881 : Nat.Prime 29881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p358573 : Nat.Prime 358573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29881, 1)]) (.cons p2 (.cons p3 (.cons p29881 .nil))) (by decide +kernel)
private theorem p68128871 : Nat.Prime 68128871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (19, 1), (358573, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p358573 .nil)))) (by decide +kernel)
private theorem row2062 : Covered 2062 2063 :=
  one (certified_pair (j:=2062) (d:=357) p68128157 p68128871 (by decide +kernel))
private theorem p148249 : Nat.Prime 148249 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p71 .nil)))) (by decide +kernel)
private theorem p68194541 : Nat.Prime 68194541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (148249, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p148249 .nil)))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p2005723 : Nat.Prime 2005723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (4127, 1)]) (.cons p2 (.cons p3 (.cons p4127 .nil))) (by decide +kernel)
private theorem p68194583 : Nat.Prime 68194583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (2005723, 1)]) (.cons p2 (.cons p17 (.cons p2005723 .nil))) (by decide +kernel)
private theorem row2063 : Covered 2063 2064 :=
  one (certified_pair (j:=2063) (d:=21) p68194541 p68194583 (by decide +kernel))
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11411 : Nat.Prime 11411 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p68260603 : Nat.Prime 68260603 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (997, 1), (11411, 1)]) (.cons p2 (.cons p3 (.cons p997 (.cons p11411 .nil)))) (by decide +kernel)
private theorem p189613 : Nat.Prime 189613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p229 .nil)))) (by decide +kernel)
private theorem p68260681 : Nat.Prime 68260681 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (189613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p189613 .nil)))) (by decide +kernel)
private theorem row2064 : Covered 2064 2065 :=
  one (certified_pair (j:=2064) (d:=39) p68260603 p68260681 (by decide +kernel))
private theorem p1138777 : Nat.Prime 1138777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2063 .nil)))) (by decide +kernel)
private theorem p6832663 : Nat.Prime 6832663 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (1138777, 1)]) (.cons p2 (.cons p3 (.cons p1138777 .nil))) (by decide +kernel)
private theorem p68326631 : Nat.Prime 68326631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6832663, 1)]) (.cons p2 (.cons p5 (.cons p6832663 .nil))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p68326877 : Nat.Prime 68326877 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (397, 1), (2531, 1)]) (.cons p2 (.cons p17 (.cons p397 (.cons p2531 .nil)))) (by decide +kernel)
private theorem row2065 : Covered 2065 2066 :=
  one (certified_pair (j:=2065) (d:=123) p68326631 p68326877 (by decide +kernel))
private theorem p68392829 : Nat.Prime 68392829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (79, 1), (631, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p631 .nil)))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p28099 : Nat.Prime 28099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 .nil)))) (by decide +kernel)
private theorem p68392967 : Nat.Prime 68392967 :=
  certified_prime (a:=5) (f:=[(2, 1), (1217, 1), (28099, 1)]) (.cons p2 (.cons p1217 (.cons p28099 .nil))) (by decide +kernel)
private theorem row2066 : Covered 2066 2067 :=
  one (certified_pair (j:=2066) (d:=69) p68392829 p68392967 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p68458909 : Nat.Prime 68458909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1), (157, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p157 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p68459239 : Nat.Prime 68459239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (409, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p409 (.cons p547 .nil))))) (by decide +kernel)
private theorem row2067 : Covered 2067 2068 :=
  one (certified_pair (j:=2067) (d:=165) p68458909 p68459239 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p68525141 : Nat.Prime 68525141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (829, 1), (4133, 1)]) (.cons p2 (.cons p5 (.cons p829 (.cons p4133 .nil)))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p68525423 : Nat.Prime 68525423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (193, 1), (3623, 1)]) (.cons p2 (.cons p7 (.cons p193 (.cons p3623 .nil)))) (by decide +kernel)
private theorem row2068 : Covered 2068 2069 :=
  one (certified_pair (j:=2068) (d:=141) p68525141 p68525423 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p36877 : Nat.Prime 36877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p6859123 : Nat.Prime 6859123 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (36877, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p36877 .nil)))) (by decide +kernel)
private theorem p68591231 : Nat.Prime 68591231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6859123, 1)]) (.cons p2 (.cons p5 (.cons p6859123 .nil))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p30137 : Nat.Prime 30137 :=
  certified_prime (a:=3) (f:=[(2, 3), (3767, 1)]) (.cons p2 (.cons p3767 .nil)) (by decide +kernel)
private theorem p68591813 : Nat.Prime 68591813 :=
  certified_prime (a:=2) (f:=[(2, 2), (569, 1), (30137, 1)]) (.cons p2 (.cons p569 (.cons p30137 .nil))) (by decide +kernel)
private theorem row2069 : Covered 2069 2070 :=
  one (certified_pair (j:=2069) (d:=291) p68591231 p68591813 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p55819 : Nat.Prime 55819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p443 .nil)))) (by decide +kernel)
private theorem p68657371 : Nat.Prime 68657371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (55819, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p55819 .nil))))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p68658217 : Nat.Prime 68658217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (139, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p1871 .nil))))) (by decide +kernel)
private theorem row2070 : Covered 2070 2071 :=
  one (certified_pair (j:=2070) (d:=423) p68657371 p68658217 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p68723957 : Nat.Prime 68723957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (593, 1), (4139, 1)]) (.cons p2 (.cons p7 (.cons p593 (.cons p4139 .nil)))) (by decide +kernel)
private theorem p68724239 : Nat.Prime 68724239 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (101, 1), (157, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p101 (.cons p157 (.cons p197 .nil))))) (by decide +kernel)
private theorem row2071 : Covered 2071 2072 :=
  one (certified_pair (j:=2071) (d:=141) p68723957 p68724239 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p8629 : Nat.Prime 8629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p68790389 : Nat.Prime 68790389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1993, 1), (8629, 1)]) (.cons p2 (.cons p1993 (.cons p8629 .nil))) (by decide +kernel)
private theorem p1074851 : Nat.Prime 1074851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p83 .nil))))) (by decide +kernel)
private theorem p8598809 : Nat.Prime 8598809 :=
  certified_prime (a:=3) (f:=[(2, 3), (1074851, 1)]) (.cons p2 (.cons p1074851 .nil)) (by decide +kernel)
private theorem p17197619 : Nat.Prime 17197619 :=
  certified_prime (a:=2) (f:=[(2, 1), (8598809, 1)]) (.cons p2 (.cons p8598809 .nil)) (by decide +kernel)
private theorem p34395239 : Nat.Prime 34395239 :=
  certified_prime (a:=7) (f:=[(2, 1), (17197619, 1)]) (.cons p2 (.cons p17197619 .nil)) (by decide +kernel)
private theorem p68790479 : Nat.Prime 68790479 :=
  certified_prime (a:=7) (f:=[(2, 1), (34395239, 1)]) (.cons p2 (.cons p34395239 .nil)) (by decide +kernel)
private theorem row2072 : Covered 2072 2073 :=
  one (certified_pair (j:=2072) (d:=45) p68790389 p68790479 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p882779 : Nat.Prime 882779 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (1787, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p1787 .nil)))) (by decide +kernel)
private theorem p68856763 : Nat.Prime 68856763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (882779, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p882779 .nil)))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p14713 : Nat.Prime 14713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p613 .nil))) (by decide +kernel)
private theorem p68856841 : Nat.Prime 68856841 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (14713, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p14713 .nil))))) (by decide +kernel)
private theorem row2073 : Covered 2073 2074 :=
  one (certified_pair (j:=2073) (d:=39) p68856763 p68856841 (by decide +kernel))
private theorem p21013 : Nat.Prime 21013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103 .nil)))) (by decide +kernel)
private theorem p210131 : Nat.Prime 210131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (21013, 1)]) (.cons p2 (.cons p5 (.cons p21013 .nil))) (by decide +kernel)
private theorem p420263 : Nat.Prime 420263 :=
  certified_prime (a:=5) (f:=[(2, 1), (210131, 1)]) (.cons p2 (.cons p210131 .nil)) (by decide +kernel)
private theorem p68923133 : Nat.Prime 68923133 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (420263, 1)]) (.cons p2 (.cons p41 (.cons p420263 .nil))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p68923271 : Nat.Prime 68923271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 2), (17, 1), (2399, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p2399 .nil))))) (by decide +kernel)
private theorem row2074 : Covered 2074 2075 :=
  one (certified_pair (j:=2074) (d:=69) p68923133 p68923271 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p68989367 : Nat.Prime 68989367 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1009, 1), (2011, 1)]) (.cons p2 (.cons p17 (.cons p1009 (.cons p2011 .nil)))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p68989901 : Nat.Prime 68989901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (67, 1), (1471, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p1471 .nil))))) (by decide +kernel)
private theorem row2075 : Covered 2075 2076 :=
  one (certified_pair (j:=2075) (d:=267) p68989367 p68989901 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p69055837 : Nat.Prime 69055837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (167, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p167 (.cons p2027 .nil))))) (by decide +kernel)
private theorem p274033 : Nat.Prime 274033 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p173 .nil)))) (by decide +kernel)
private theorem p1644199 : Nat.Prime 1644199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (274033, 1)]) (.cons p2 (.cons p3 (.cons p274033 .nil))) (by decide +kernel)
private theorem p69056359 : Nat.Prime 69056359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1644199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1644199 .nil)))) (by decide +kernel)
private theorem row2076 : Covered 2076 2077 :=
  one (certified_pair (j:=2076) (d:=261) p69055837 p69056359 (by decide +kernel))
private theorem p392741 : Nat.Prime 392741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p269 .nil)))) (by decide +kernel)
private theorem p785483 : Nat.Prime 785483 :=
  certified_prime (a:=2) (f:=[(2, 1), (392741, 1)]) (.cons p2 (.cons p392741 .nil)) (by decide +kernel)
private theorem p34561253 : Nat.Prime 34561253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (785483, 1)]) (.cons p2 (.cons p11 (.cons p785483 .nil))) (by decide +kernel)
private theorem p69122507 : Nat.Prime 69122507 :=
  certified_prime (a:=2) (f:=[(2, 1), (34561253, 1)]) (.cons p2 (.cons p34561253 .nil)) (by decide +kernel)
private theorem p9241 : Nat.Prime 9241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p69122681 : Nat.Prime 69122681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (17, 1), (9241, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p9241 .nil))))) (by decide +kernel)
private theorem row2077 : Covered 2077 2078 :=
  one (certified_pair (j:=2077) (d:=87) p69122507 p69122681 (by decide +kernel))
private theorem p9421 : Nat.Prime 9421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p56527 : Nat.Prime 56527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9421, 1)]) (.cons p2 (.cons p3 (.cons p9421 .nil))) (by decide +kernel)
private theorem p17297263 : Nat.Prime 17297263 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (17, 1), (56527, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p56527 .nil)))) (by decide +kernel)
private theorem p69189053 : Nat.Prime 69189053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17297263, 1)]) (.cons p2 (.cons p17297263 .nil)) (by decide +kernel)
private theorem p988417 : Nat.Prime 988417 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p69189191 : Nat.Prime 69189191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (988417, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p988417 .nil)))) (by decide +kernel)
private theorem row2078 : Covered 2078 2079 :=
  one (certified_pair (j:=2078) (d:=69) p69189053 p69189191 (by decide +kernel))
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p69255481 : Nat.Prime 69255481 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (29, 1), (2843, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p2843 .nil)))))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p3847549 : Nat.Prime 3847549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (83, 1), (3863, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p3863 .nil)))) (by decide +kernel)
private theorem p69255883 : Nat.Prime 69255883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3847549, 1)]) (.cons p2 (.cons p3 (.cons p3847549 .nil))) (by decide +kernel)
private theorem row2079 : Covered 2079 2080 :=
  one (certified_pair (j:=2079) (d:=201) p69255481 p69255883 (by decide +kernel))
private theorem p1733041 : Nat.Prime 1733041 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (29, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p83 .nil))))) (by decide +kernel)
private theorem p69321641 : Nat.Prime 69321641 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (1733041, 1)]) (.cons p2 (.cons p5 (.cons p1733041 .nil))) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p69322907 : Nat.Prime 69322907 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (239, 1), (449, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p239 (.cons p449 .nil))))) (by decide +kernel)
private theorem row2080 : Covered 2080 2081 :=
  one (certified_pair (j:=2080) (d:=633) p69321641 p69322907 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p8167 : Nat.Prime 8167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p49003 : Nat.Prime 49003 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (8167, 1)]) (.cons p2 (.cons p3 (.cons p8167 .nil))) (by decide +kernel)
private theorem p588037 : Nat.Prime 588037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (49003, 1)]) (.cons p2 (.cons p3 (.cons p49003 .nil))) (by decide +kernel)
private theorem p69388367 : Nat.Prime 69388367 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (588037, 1)]) (.cons p2 (.cons p59 (.cons p588037 .nil))) (by decide +kernel)
private theorem p147011 : Nat.Prime 147011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (61, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p241 .nil)))) (by decide +kernel)
private theorem p294023 : Nat.Prime 294023 :=
  certified_prime (a:=5) (f:=[(2, 1), (147011, 1)]) (.cons p2 (.cons p147011 .nil)) (by decide +kernel)
private theorem p69389429 : Nat.Prime 69389429 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (294023, 1)]) (.cons p2 (.cons p59 (.cons p294023 .nil))) (by decide +kernel)
private theorem row2081 : Covered 2081 2082 :=
  one (certified_pair (j:=2081) (d:=531) p69388367 p69389429 (by decide +kernel))
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p15559 : Nat.Prime 15559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p2593 .nil))) (by decide +kernel)
private theorem p5787949 : Nat.Prime 5787949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (15559, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p15559 .nil)))) (by decide +kernel)
private theorem p69455389 : Nat.Prime 69455389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5787949, 1)]) (.cons p2 (.cons p3 (.cons p5787949 .nil))) (by decide +kernel)
private theorem p69455719 : Nat.Prime 69455719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (241, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p593 .nil)))) (by decide +kernel)
private theorem row2082 : Covered 2082 2083 :=
  one (certified_pair (j:=2082) (d:=165) p69455389 p69455719 (by decide +kernel))
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p73181 : Nat.Prime 73181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3659, 1)]) (.cons p2 (.cons p5 (.cons p3659 .nil))) (by decide +kernel)
private theorem p69521951 : Nat.Prime 69521951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (19, 1), (73181, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p73181 .nil)))) (by decide +kernel)
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p69522533 : Nat.Prime 69522533 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 2), (4993, 1)]) (.cons p2 (.cons p59 (.cons p4993 .nil))) (by decide +kernel)
private theorem row2083 : Covered 2083 2084 :=
  one (certified_pair (j:=2083) (d:=291) p69521951 p69522533 (by decide +kernel))
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p9551 : Nat.Prime 9551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p69588587 : Nat.Prime 69588587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3643, 1), (9551, 1)]) (.cons p2 (.cons p3643 (.cons p9551 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p21911 : Nat.Prime 21911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p69589337 : Nat.Prime 69589337 :=
  certified_prime (a:=3) (f:=[(2, 3), (397, 1), (21911, 1)]) (.cons p2 (.cons p397 (.cons p21911 .nil))) (by decide +kernel)
private theorem row2084 : Covered 2084 2085 :=
  one (certified_pair (j:=2084) (d:=375) p69588587 p69589337 (by decide +kernel))
private theorem p69655249 : Nat.Prime 69655249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (13, 1), (79, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 (.cons p157 .nil))))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p25183 : Nat.Prime 25183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p69656179 : Nat.Prime 69656179 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (461, 1), (25183, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p25183 .nil)))) (by decide +kernel)
private theorem row2085 : Covered 2085 2086 :=
  one (certified_pair (j:=2085) (d:=465) p69655249 p69656179 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p69721499 : Nat.Prime 69721499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (167, 1), (2711, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p167 (.cons p2711 .nil))))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p69723497 : Nat.Prime 69723497 :=
  certified_prime (a:=3) (f:=[(2, 3), (863, 1), (10099, 1)]) (.cons p2 (.cons p863 (.cons p10099 .nil))) (by decide +kernel)
private theorem row2086 : Covered 2086 2087 :=
  one (certified_pair (j:=2086) (d:=999) p69721499 p69723497 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p69789281 : Nat.Prime 69789281 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (19, 1), (2087, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p2087 .nil))))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p264353 : Nat.Prime 264353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (751, 1)]) (.cons p2 (.cons p11 (.cons p751 .nil))) (by decide +kernel)
private theorem p528707 : Nat.Prime 528707 :=
  certified_prime (a:=2) (f:=[(2, 1), (264353, 1)]) (.cons p2 (.cons p264353 .nil)) (by decide +kernel)
private theorem p3172243 : Nat.Prime 3172243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (528707, 1)]) (.cons p2 (.cons p3 (.cons p528707 .nil))) (by decide +kernel)
private theorem p69789347 : Nat.Prime 69789347 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3172243, 1)]) (.cons p2 (.cons p11 (.cons p3172243 .nil))) (by decide +kernel)
private theorem row2087 : Covered 2087 2088 :=
  one (certified_pair (j:=2087) (d:=33) p69789281 p69789347 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p831619 : Nat.Prime 831619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p983 .nil)))) (by decide +kernel)
private theorem p69855997 : Nat.Prime 69855997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (831619, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p831619 .nil)))) (by decide +kernel)
private theorem p485113 : Nat.Prime 485113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1940453 : Nat.Prime 1940453 :=
  certified_prime (a:=2) (f:=[(2, 2), (485113, 1)]) (.cons p2 (.cons p485113 .nil)) (by decide +kernel)
private theorem p3880907 : Nat.Prime 3880907 :=
  certified_prime (a:=2) (f:=[(2, 1), (1940453, 1)]) (.cons p2 (.cons p1940453 .nil)) (by decide +kernel)
private theorem p69856327 : Nat.Prime 69856327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (3880907, 1)]) (.cons p2 (.cons p3 (.cons p3880907 .nil))) (by decide +kernel)
private theorem row2088 : Covered 2088 2089 :=
  one (certified_pair (j:=2088) (d:=165) p69855997 p69856327 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p92003 : Nat.Prime 92003 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (293, 1)]) (.cons p2 (.cons p157 (.cons p293 .nil))) (by decide +kernel)
private theorem p184007 : Nat.Prime 184007 :=
  certified_prime (a:=5) (f:=[(2, 1), (92003, 1)]) (.cons p2 (.cons p92003 .nil)) (by decide +kernel)
private theorem p69922661 : Nat.Prime 69922661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (184007, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p184007 .nil)))) (by decide +kernel)
private theorem p34961711 : Nat.Prime 34961711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (97, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p97 (.cons p271 .nil)))))) (by decide +kernel)
private theorem p69923423 : Nat.Prime 69923423 :=
  certified_prime (a:=5) (f:=[(2, 1), (34961711, 1)]) (.cons p2 (.cons p34961711 .nil)) (by decide +kernel)
private theorem row2089 : Covered 2089 2090 :=
  one (certified_pair (j:=2089) (d:=381) p69922661 p69923423 (by decide +kernel))
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p161267 : Nat.Prime 161267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11519, 1)]) (.cons p2 (.cons p7 (.cons p11519 .nil))) (by decide +kernel)
private theorem p69989879 : Nat.Prime 69989879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (31, 1), (161267, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p161267 .nil)))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p56081 : Nat.Prime 56081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p701 .nil))) (by decide +kernel)
private theorem p112163 : Nat.Prime 112163 :=
  certified_prime (a:=2) (f:=[(2, 1), (56081, 1)]) (.cons p2 (.cons p56081 .nil)) (by decide +kernel)
private theorem p224327 : Nat.Prime 224327 :=
  certified_prime (a:=5) (f:=[(2, 1), (112163, 1)]) (.cons p2 (.cons p112163 .nil)) (by decide +kernel)
private theorem p17497507 : Nat.Prime 17497507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (224327, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p224327 .nil)))) (by decide +kernel)
private theorem p69990029 : Nat.Prime 69990029 :=
  certified_prime (a:=2) (f:=[(2, 2), (17497507, 1)]) (.cons p2 (.cons p17497507 .nil)) (by decide +kernel)
private theorem row2090 : Covered 2090 2091 :=
  one (certified_pair (j:=2090) (d:=75) p69989879 p69990029 (by decide +kernel))
private theorem p364879 : Nat.Prime 364879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (29, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p233 .nil)))) (by decide +kernel)
private theorem p1459517 : Nat.Prime 1459517 :=
  certified_prime (a:=2) (f:=[(2, 2), (364879, 1)]) (.cons p2 (.cons p364879 .nil)) (by decide +kernel)
private theorem p70056817 : Nat.Prime 70056817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1459517, 1)]) (.cons p2 (.cons p3 (.cons p1459517 .nil))) (by decide +kernel)
private theorem p70056979 : Nat.Prime 70056979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (71, 1), (3499, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p71 (.cons p3499 .nil))))) (by decide +kernel)
private theorem row2091 : Covered 2091 2092 :=
  one (certified_pair (j:=2091) (d:=81) p70056817 p70056979 (by decide +kernel))
private theorem p70123637 : Nat.Prime 70123637 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (103, 1), (15473, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p15473 .nil)))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p70124111 : Nat.Prime 70124111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (139, 1), (7207, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p139 (.cons p7207 .nil))))) (by decide +kernel)
private theorem row2092 : Covered 2092 2093 :=
  one (certified_pair (j:=2092) (d:=237) p70123637 p70124111 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p294919 : Nat.Prime 294919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p199 .nil))))) (by decide +kernel)
private theorem p70190723 : Nat.Prime 70190723 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (294919, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p294919 .nil)))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p70191041 : Nat.Prime 70191041 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (401, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p401 (.cons p547 .nil)))) (by decide +kernel)
private theorem row2093 : Covered 2093 2094 :=
  one (certified_pair (j:=2093) (d:=159) p70190723 p70191041 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p14057 : Nat.Prime 14057 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p251 .nil))) (by decide +kernel)
private theorem p70256887 : Nat.Prime 70256887 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 2), (17, 1), (14057, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p14057 .nil))))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p70258957 : Nat.Prime 70258957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1069, 1), (5477, 1)]) (.cons p2 (.cons p3 (.cons p1069 (.cons p5477 .nil)))) (by decide +kernel)
private theorem row2094 : Covered 2094 2095 :=
  one (certified_pair (j:=2094) (d:=1035) p70256887 p70258957 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p70324487 : Nat.Prime 70324487 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (337, 1), (1013, 1)]) (.cons p2 (.cons p103 (.cons p337 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p70325501 : Nat.Prime 70325501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (71, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p283 .nil))))) (by decide +kernel)
private theorem row2095 : Covered 2095 2096 :=
  one (certified_pair (j:=2095) (d:=507) p70324487 p70325501 (by decide +kernel))
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p858433 : Nat.Prime 858433 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (17, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p263 .nil)))) (by decide +kernel)
private theorem p70391507 : Nat.Prime 70391507 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (858433, 1)]) (.cons p2 (.cons p41 (.cons p858433 .nil))) (by decide +kernel)
private theorem p4399543 : Nat.Prime 4399543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (103, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p113 .nil))))) (by decide +kernel)
private theorem p70392689 : Nat.Prime 70392689 :=
  certified_prime (a:=3) (f:=[(2, 4), (4399543, 1)]) (.cons p2 (.cons p4399543 .nil)) (by decide +kernel)
private theorem row2096 : Covered 2096 2097 :=
  one (certified_pair (j:=2096) (d:=591) p70391507 p70392689 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p30661 : Nat.Prime 30661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 .nil))))) (by decide +kernel)
private theorem p70458979 : Nat.Prime 70458979 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (383, 1), (30661, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p30661 .nil)))) (by decide +kernel)
private theorem p70459489 : Nat.Prime 70459489 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 2), (11, 1), (23, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p967 .nil))))) (by decide +kernel)
private theorem row2097 : Covered 2097 2098 :=
  one (certified_pair (j:=2097) (d:=255) p70458979 p70459489 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p70526171 : Nat.Prime 70526171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (149, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p149 (.cons p331 .nil)))))) (by decide +kernel)
private theorem p42181 : Nat.Prime 42181 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p70526633 : Nat.Prime 70526633 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (42181, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p42181 .nil)))) (by decide +kernel)
private theorem row2098 : Covered 2098 2099 :=
  one (certified_pair (j:=2098) (d:=231) p70526171 p70526633 (by decide +kernel))
private theorem p44623 : Nat.Prime 44623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (37, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p67 .nil)))) (by decide +kernel)
private theorem p70593587 : Nat.Prime 70593587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (113, 1), (44623, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p44623 .nil)))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p102607 : Nat.Prime 102607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p349 .nil)))) (by decide +kernel)
private theorem p70593617 : Nat.Prime 70593617 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (102607, 1)]) (.cons p2 (.cons p43 (.cons p102607 .nil))) (by decide +kernel)
private theorem row2099 : Covered 2099 2100 :=
  one (certified_pair (j:=2099) (d:=15) p70593587 p70593617 (by decide +kernel))
private theorem p327133 : Nat.Prime 327133 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 3), (13, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p233 .nil)))) (by decide +kernel)
private theorem p70660729 : Nat.Prime 70660729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (327133, 1)]) (.cons p2 (.cons p3 (.cons p327133 .nil))) (by decide +kernel)
private theorem p5888411 : Nat.Prime 5888411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (199, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p199 (.cons p269 .nil))))) (by decide +kernel)
private theorem p11776823 : Nat.Prime 11776823 :=
  certified_prime (a:=5) (f:=[(2, 1), (5888411, 1)]) (.cons p2 (.cons p5888411 .nil)) (by decide +kernel)
private theorem p70660939 : Nat.Prime 70660939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11776823, 1)]) (.cons p2 (.cons p3 (.cons p11776823 .nil))) (by decide +kernel)
private theorem row2100 : Covered 2100 2101 :=
  one (certified_pair (j:=2100) (d:=105) p70660729 p70660939 (by decide +kernel))
private theorem p70727927 : Nat.Prime 70727927 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (31, 1), (139, 1), (283, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p139 (.cons p283 .nil))))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p7817 : Nat.Prime 7817 :=
  certified_prime (a:=3) (f:=[(2, 3), (977, 1)]) (.cons p2 (.cons p977 .nil)) (by decide +kernel)
private theorem p1360159 : Nat.Prime 1360159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (7817, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p7817 .nil)))) (by decide +kernel)
private theorem p70728269 : Nat.Prime 70728269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1360159, 1)]) (.cons p2 (.cons p13 (.cons p1360159 .nil))) (by decide +kernel)
private theorem row2101 : Covered 2101 2102 :=
  one (certified_pair (j:=2101) (d:=171) p70727927 p70728269 (by decide +kernel))
private theorem p1106177 : Nat.Prime 1106177 :=
  certified_prime (a:=3) (f:=[(2, 8), (29, 1), (149, 1)]) (.cons p2 (.cons p29 (.cons p149 .nil))) (by decide +kernel)
private theorem p8849417 : Nat.Prime 8849417 :=
  certified_prime (a:=3) (f:=[(2, 3), (1106177, 1)]) (.cons p2 (.cons p1106177 .nil)) (by decide +kernel)
private theorem p70795337 : Nat.Prime 70795337 :=
  certified_prime (a:=3) (f:=[(2, 3), (8849417, 1)]) (.cons p2 (.cons p8849417 .nil)) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p70795451 : Nat.Prime 70795451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (97, 1), (1327, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 (.cons p1327 .nil))))) (by decide +kernel)
private theorem row2102 : Covered 2102 2103 :=
  one (certified_pair (j:=2102) (d:=57) p70795337 p70795451 (by decide +kernel))
private theorem p70862653 : Nat.Prime 70862653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (31, 1), (47, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p47 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15643 : Nat.Prime 15643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p70862791 : Nat.Prime 70862791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (151, 1), (15643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p15643 .nil))))) (by decide +kernel)
private theorem row2103 : Covered 2103 2104 :=
  one (certified_pair (j:=2103) (d:=69) p70862653 p70862791 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7093003 : Nat.Prime 7093003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (281, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p281 (.cons p601 .nil))))) (by decide +kernel)
private theorem p70930031 : Nat.Prime 70930031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7093003, 1)]) (.cons p2 (.cons p5 (.cons p7093003 .nil))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p194863 : Nat.Prime 194863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p691 .nil)))) (by decide +kernel)
private theorem p70930133 : Nat.Prime 70930133 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (194863, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p194863 .nil)))) (by decide +kernel)
private theorem row2104 : Covered 2104 2105 :=
  one (certified_pair (j:=2104) (d:=51) p70930031 p70930133 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p7717 : Nat.Prime 7717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p643 .nil))) (by decide +kernel)
private theorem p77171 : Nat.Prime 77171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7717, 1)]) (.cons p2 (.cons p5 (.cons p7717 .nil))) (by decide +kernel)
private theorem p17749331 : Nat.Prime 17749331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (77171, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p77171 .nil)))) (by decide +kernel)
private theorem p35498663 : Nat.Prime 35498663 :=
  certified_prime (a:=5) (f:=[(2, 1), (17749331, 1)]) (.cons p2 (.cons p17749331 .nil)) (by decide +kernel)
private theorem p70997327 : Nat.Prime 70997327 :=
  certified_prime (a:=5) (f:=[(2, 1), (35498663, 1)]) (.cons p2 (.cons p35498663 .nil)) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p88747 : Nat.Prime 88747 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2113 .nil)))) (by decide +kernel)
private theorem p3549881 : Nat.Prime 3549881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (88747, 1)]) (.cons p2 (.cons p5 (.cons p88747 .nil))) (by decide +kernel)
private theorem p70997621 : Nat.Prime 70997621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3549881, 1)]) (.cons p2 (.cons p5 (.cons p3549881 .nil))) (by decide +kernel)
private theorem row2105 : Covered 2105 2106 :=
  one (certified_pair (j:=2105) (d:=147) p70997327 p70997621 (by decide +kernel))
private theorem p16993 : Nat.Prime 16993 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p71064727 : Nat.Prime 71064727 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (41, 1), (16993, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p16993 .nil))))) (by decide +kernel)
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p137723 : Nat.Prime 137723 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (5297, 1)]) (.cons p2 (.cons p13 (.cons p5297 .nil))) (by decide +kernel)
private theorem p71065069 : Nat.Prime 71065069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (137723, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p137723 .nil)))) (by decide +kernel)
private theorem row2106 : Covered 2106 2107 :=
  one (certified_pair (j:=2106) (d:=171) p71064727 p71065069 (by decide +kernel))
private theorem p71132051 : Nat.Prime 71132051 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (283, 1), (457, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p283 (.cons p457 .nil))))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p33427 : Nat.Prime 33427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (619, 1)]) (.cons p2 (.cons p3 (.cons p619 .nil))) (by decide +kernel)
private theorem p71132657 : Nat.Prime 71132657 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (33427, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p33427 .nil)))) (by decide +kernel)
private theorem row2107 : Covered 2107 2108 :=
  one (certified_pair (j:=2107) (d:=303) p71132051 p71132657 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p71199767 : Nat.Prime 71199767 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (37, 1), (3803, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p37 (.cons p3803 .nil))))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p21787 : Nat.Prime 21787 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p3631 .nil))) (by decide +kernel)
private theorem p71199917 : Nat.Prime 71199917 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (43, 1), (21787, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p21787 .nil)))) (by decide +kernel)
private theorem row2108 : Covered 2108 2109 :=
  one (certified_pair (j:=2108) (d:=75) p71199767 p71199917 (by decide +kernel))
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12967 : Nat.Prime 12967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p71266633 : Nat.Prime 71266633 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (229, 1), (12967, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p12967 .nil)))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p1187801 : Nat.Prime 1187801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (5939, 1)]) (.cons p2 (.cons p5 (.cons p5939 .nil))) (by decide +kernel)
private theorem p2375603 : Nat.Prime 2375603 :=
  certified_prime (a:=2) (f:=[(2, 1), (1187801, 1)]) (.cons p2 (.cons p1187801 .nil)) (by decide +kernel)
private theorem p71268091 : Nat.Prime 71268091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2375603, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2375603 .nil)))) (by decide +kernel)
private theorem row2109 : Covered 2109 2110 :=
  one (certified_pair (j:=2109) (d:=729) p71266633 p71268091 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p71334881 : Nat.Prime 71334881 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (211, 1), (2113, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p2113 .nil)))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p71334947 : Nat.Prime 71334947 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (353, 1), (1279, 1)]) (.cons p2 (.cons p79 (.cons p353 (.cons p1279 .nil)))) (by decide +kernel)
private theorem row2110 : Covered 2110 2111 :=
  one (certified_pair (j:=2110) (d:=33) p71334881 p71334947 (by decide +kernel))
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p336803 : Nat.Prime 336803 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (3583, 1)]) (.cons p2 (.cons p47 (.cons p3583 .nil))) (by decide +kernel)
private theorem p71402237 : Nat.Prime 71402237 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (336803, 1)]) (.cons p2 (.cons p53 (.cons p336803 .nil))) (by decide +kernel)
private theorem p50497 : Nat.Prime 50497 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p71402759 : Nat.Prime 71402759 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (101, 1), (50497, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p50497 .nil)))) (by decide +kernel)
private theorem row2111 : Covered 2111 2112 :=
  one (certified_pair (j:=2111) (d:=261) p71402237 p71402759 (by decide +kernel))
private theorem p71469571 : Nat.Prime 71469571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 2), (37, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p37 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p71470657 : Nat.Prime 71470657 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (167, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p743 .nil)))) (by decide +kernel)
private theorem row2112 : Covered 2112 2113 :=
  one (certified_pair (j:=2112) (d:=543) p71469571 p71470657 (by decide +kernel))
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p729977 : Nat.Prime 729977 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (7019, 1)]) (.cons p2 (.cons p13 (.cons p7019 .nil))) (by decide +kernel)
private theorem p71537747 : Nat.Prime 71537747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (729977, 1)]) (.cons p2 (.cons p7 (.cons p729977 .nil))) (by decide +kernel)
private theorem p66733 : Nat.Prime 66733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (67, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p83 .nil)))) (by decide +kernel)
private theorem p71537777 : Nat.Prime 71537777 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (66733, 1)]) (.cons p2 (.cons p67 (.cons p66733 .nil))) (by decide +kernel)
private theorem row2113 : Covered 2113 2114 :=
  one (certified_pair (j:=2113) (d:=15) p71537747 p71537777 (by decide +kernel))
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p380879 : Nat.Prime 380879 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (5147, 1)]) (.cons p2 (.cons p37 (.cons p5147 .nil))) (by decide +kernel)
private theorem p71605253 : Nat.Prime 71605253 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (380879, 1)]) (.cons p2 (.cons p47 (.cons p380879 .nil))) (by decide +kernel)
private theorem p100853 : Nat.Prime 100853 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (1327, 1)]) (.cons p2 (.cons p19 (.cons p1327 .nil))) (by decide +kernel)
private theorem p71605631 : Nat.Prime 71605631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (71, 1), (100853, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p100853 .nil)))) (by decide +kernel)
private theorem row2114 : Covered 2114 2115 :=
  one (certified_pair (j:=2114) (d:=189) p71605253 p71605631 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p71673061 : Nat.Prime 71673061 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (167, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p167 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p60331 : Nat.Prime 60331 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2011 .nil)))) (by decide +kernel)
private theorem p3981847 : Nat.Prime 3981847 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (60331, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p60331 .nil)))) (by decide +kernel)
private theorem p71673247 : Nat.Prime 71673247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (3981847, 1)]) (.cons p2 (.cons p3 (.cons p3981847 .nil))) (by decide +kernel)
private theorem row2115 : Covered 2115 2116 :=
  one (certified_pair (j:=2115) (d:=93) p71673061 p71673247 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p71740673 : Nat.Prime 71740673 :=
  certified_prime (a:=3) (f:=[(2, 8), (71, 1), (3947, 1)]) (.cons p2 (.cons p71 (.cons p3947 .nil))) (by decide +kernel)
private theorem p14653 : Nat.Prime 14653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2110033 : Nat.Prime 2110033 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (14653, 1)]) (.cons p2 (.cons p3 (.cons p14653 .nil))) (by decide +kernel)
private theorem p71741123 : Nat.Prime 71741123 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2110033, 1)]) (.cons p2 (.cons p17 (.cons p2110033 .nil))) (by decide +kernel)
private theorem row2116 : Covered 2116 2117 :=
  one (certified_pair (j:=2116) (d:=225) p71740673 p71741123 (by decide +kernel))
private theorem p36637 : Nat.Prime 36637 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p71 .nil)))) (by decide +kernel)
private theorem p71808521 : Nat.Prime 71808521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (36637, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p36637 .nil)))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p65519 : Nat.Prime 65519 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (41, 1), (47, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p47 .nil)))) (by decide +kernel)
private theorem p35904413 : Nat.Prime 35904413 :=
  certified_prime (a:=2) (f:=[(2, 2), (137, 1), (65519, 1)]) (.cons p2 (.cons p137 (.cons p65519 .nil))) (by decide +kernel)
private theorem p71808827 : Nat.Prime 71808827 :=
  certified_prime (a:=2) (f:=[(2, 1), (35904413, 1)]) (.cons p2 (.cons p35904413 .nil)) (by decide +kernel)
private theorem row2117 : Covered 2117 2118 :=
  one (certified_pair (j:=2117) (d:=153) p71808521 p71808827 (by decide +kernel))
private theorem p71876281 : Nat.Prime 71876281 :=
  certified_prime (a:=38) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (41, 1), (2087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p2087 .nil)))))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p13007 : Nat.Prime 13007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (929, 1)]) (.cons p2 (.cons p7 (.cons p929 .nil))) (by decide +kernel)
private theorem p71876683 : Nat.Prime 71876683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (307, 1), (13007, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p13007 .nil)))) (by decide +kernel)
private theorem row2118 : Covered 2118 2119 :=
  one (certified_pair (j:=2118) (d:=201) p71876281 p71876683 (by decide +kernel))
private theorem p71944133 : Nat.Prime 71944133 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (37, 1), (61, 1), (613, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p61 (.cons p613 .nil))))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p71944511 : Nat.Prime 71944511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (79, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p79 (.cons p487 .nil)))))) (by decide +kernel)
private theorem row2119 : Covered 2119 2120 :=
  one (certified_pair (j:=2119) (d:=189) p71944133 p71944511 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p72012137 : Nat.Prime 72012137 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (67, 1), (1129, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p67 (.cons p1129 .nil))))) (by decide +kernel)
private theorem p288049 : Nat.Prime 288049 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p353 .nil)))) (by decide +kernel)
private theorem p72012251 : Nat.Prime 72012251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (288049, 1)]) (.cons p2 (.cons p5 (.cons p288049 .nil))) (by decide +kernel)
private theorem row2120 : Covered 2120 2121 :=
  one (certified_pair (j:=2120) (d:=57) p72012137 p72012251 (by decide +kernel))
private theorem p924101 : Nat.Prime 924101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (9241, 1)]) (.cons p2 (.cons p5 (.cons p9241 .nil))) (by decide +kernel)
private theorem p72079879 : Nat.Prime 72079879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (924101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p924101 .nil)))) (by decide +kernel)
private theorem p13001 : Nat.Prime 13001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p26003 : Nat.Prime 26003 :=
  certified_prime (a:=2) (f:=[(2, 1), (13001, 1)]) (.cons p2 (.cons p13001 .nil)) (by decide +kernel)
private theorem p72080317 : Nat.Prime 72080317 :=
  certified_prime (a:=15) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (26003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p26003 .nil))))) (by decide +kernel)
private theorem row2121 : Covered 2121 2122 :=
  one (certified_pair (j:=2121) (d:=219) p72079879 p72080317 (by decide +kernel))
private theorem p371897 : Nat.Prime 371897 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (229, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p229 .nil)))) (by decide +kernel)
private theorem p72148019 : Nat.Prime 72148019 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (371897, 1)]) (.cons p2 (.cons p97 (.cons p371897 .nil))) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p72148049 : Nat.Prime 72148049 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (181, 1), (3559, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p3559 .nil)))) (by decide +kernel)
private theorem row2122 : Covered 2122 2123 :=
  one (certified_pair (j:=2122) (d:=15) p72148019 p72148049 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p39679 : Nat.Prime 39679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p389 .nil)))) (by decide +kernel)
private theorem p2777531 : Nat.Prime 2777531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (39679, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p39679 .nil)))) (by decide +kernel)
private theorem p72215807 : Nat.Prime 72215807 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (2777531, 1)]) (.cons p2 (.cons p13 (.cons p2777531 .nil))) (by decide +kernel)
private theorem p1388773 : Nat.Prime 1388773 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p167 .nil))))) (by decide +kernel)
private theorem p72216197 : Nat.Prime 72216197 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1388773, 1)]) (.cons p2 (.cons p13 (.cons p1388773 .nil))) (by decide +kernel)
private theorem row2123 : Covered 2123 2124 :=
  one (certified_pair (j:=2123) (d:=195) p72215807 p72216197 (by decide +kernel))
private theorem p8053 : Nat.Prime 8053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p273803 : Nat.Prime 273803 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (8053, 1)]) (.cons p2 (.cons p17 (.cons p8053 .nil))) (by decide +kernel)
private theorem p72283993 : Nat.Prime 72283993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (273803, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p273803 .nil)))) (by decide +kernel)
private theorem p2409467 : Nat.Prime 2409467 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (163, 1), (389, 1)]) (.cons p2 (.cons p19 (.cons p163 (.cons p389 .nil)))) (by decide +kernel)
private theorem p72284011 : Nat.Prime 72284011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2409467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2409467 .nil)))) (by decide +kernel)
private theorem row2124 : Covered 2124 2125 :=
  one (certified_pair (j:=2124) (d:=9) p72283993 p72284011 (by decide +kernel))
private theorem p72352001 : Nat.Prime 72352001 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 3), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p1572871 : Nat.Prime 1572871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p72352067 : Nat.Prime 72352067 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1572871, 1)]) (.cons p2 (.cons p23 (.cons p1572871 .nil))) (by decide +kernel)
private theorem row2125 : Covered 2125 2126 :=
  one (certified_pair (j:=2125) (d:=33) p72352001 p72352067 (by decide +kernel))
private theorem p72419933 : Nat.Prime 72419933 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 2), (61, 1), (79, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p61 (.cons p79 .nil))))) (by decide +kernel)
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p7027 : Nat.Prime 7027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p72420263 : Nat.Prime 72420263 :=
  certified_prime (a:=5) (f:=[(2, 1), (5153, 1), (7027, 1)]) (.cons p2 (.cons p5153 (.cons p7027 .nil))) (by decide +kernel)
private theorem row2126 : Covered 2126 2127 :=
  one (certified_pair (j:=2126) (d:=165) p72419933 p72420263 (by decide +kernel))
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p72488107 : Nat.Prime 72488107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 1), (37, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p3511 .nil))))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p604069 : Nat.Prime 604069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p709 .nil)))) (by decide +kernel)
private theorem p72488281 : Nat.Prime 72488281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (604069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p604069 .nil)))) (by decide +kernel)
private theorem row2127 : Covered 2127 2128 :=
  one (certified_pair (j:=2127) (d:=87) p72488107 p72488281 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p72556301 : Nat.Prime 72556301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (311, 1), (2333, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p2333 .nil)))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p16649 : Nat.Prime 16649 :=
  certified_prime (a:=3) (f:=[(2, 3), (2081, 1)]) (.cons p2 (.cons p2081 .nil)) (by decide +kernel)
private theorem p72556343 : Nat.Prime 72556343 :=
  certified_prime (a:=5) (f:=[(2, 1), (2179, 1), (16649, 1)]) (.cons p2 (.cons p2179 (.cons p16649 .nil))) (by decide +kernel)
private theorem row2128 : Covered 2128 2129 :=
  one (certified_pair (j:=2128) (d:=21) p72556301 p72556343 (by decide +kernel))
private theorem p412639 : Nat.Prime 412639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p709 .nil)))) (by decide +kernel)
private theorem p9078059 : Nat.Prime 9078059 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (412639, 1)]) (.cons p2 (.cons p11 (.cons p412639 .nil))) (by decide +kernel)
private theorem p72624473 : Nat.Prime 72624473 :=
  certified_prime (a:=3) (f:=[(2, 3), (9078059, 1)]) (.cons p2 (.cons p9078059 .nil)) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p72624491 : Nat.Prime 72624491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2671, 1), (2719, 1)]) (.cons p2 (.cons p5 (.cons p2671 (.cons p2719 .nil)))) (by decide +kernel)
private theorem row2129 : Covered 2129 2130 :=
  one (certified_pair (j:=2129) (d:=9) p72624473 p72624491 (by decide +kernel))
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p72692449 : Nat.Prime 72692449 :=
  certified_prime (a:=31) (f:=[(2, 5), (3, 1), (113, 1), (6701, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p6701 .nil)))) (by decide +kernel)
private theorem p637657 : Nat.Prime 637657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (163, 2)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p72692899 : Nat.Prime 72692899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (637657, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p637657 .nil)))) (by decide +kernel)
private theorem row2130 : Covered 2130 2131 :=
  one (certified_pair (j:=2130) (d:=225) p72692449 p72692899 (by decide +kernel))
private theorem p72760637 : Nat.Prime 72760637 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (179, 1), (7817, 1)]) (.cons p2 (.cons p13 (.cons p179 (.cons p7817 .nil)))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p72761159 : Nat.Prime 72761159 :=
  certified_prime (a:=7) (f:=[(2, 1), (2797, 1), (13007, 1)]) (.cons p2 (.cons p2797 (.cons p13007 .nil))) (by decide +kernel)
private theorem row2131 : Covered 2131 2132 :=
  one (certified_pair (j:=2131) (d:=261) p72760637 p72761159 (by decide +kernel))
private theorem p3310399 : Nat.Prime 3310399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p43 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p72828779 : Nat.Prime 72828779 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3310399, 1)]) (.cons p2 (.cons p11 (.cons p3310399 .nil))) (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p128221 : Nat.Prime 128221 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2137 .nil)))) (by decide +kernel)
private theorem p72829529 : Nat.Prime 72829529 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (128221, 1)]) (.cons p2 (.cons p71 (.cons p128221 .nil))) (by decide +kernel)
private theorem row2132 : Covered 2132 2133 :=
  one (certified_pair (j:=2132) (d:=375) p72828779 p72829529 (by decide +kernel))
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p72897061 : Nat.Prime 72897061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (191, 1), (6361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p6361 .nil))))) (by decide +kernel)
private theorem p72897823 : Nat.Prime 72897823 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (29, 1), (359, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p359 (.cons p389 .nil))))) (by decide +kernel)
private theorem row2133 : Covered 2133 2134 :=
  one (certified_pair (j:=2133) (d:=381) p72897061 p72897823 (by decide +kernel))
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p414577 : Nat.Prime 414577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (2879, 1)]) (.cons p2 (.cons p3 (.cons p2879 .nil))) (by decide +kernel)
private theorem p1658309 : Nat.Prime 1658309 :=
  certified_prime (a:=2) (f:=[(2, 2), (414577, 1)]) (.cons p2 (.cons p414577 .nil)) (by decide +kernel)
private theorem p72965597 : Nat.Prime 72965597 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1658309, 1)]) (.cons p2 (.cons p11 (.cons p1658309 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p72965927 : Nat.Prime 72965927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (43, 1), (137, 1), (563, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p137 (.cons p563 .nil))))) (by decide +kernel)
private theorem row2134 : Covered 2134 2135 :=
  one (certified_pair (j:=2134) (d:=165) p72965597 p72965927 (by decide +kernel))
private theorem p54503 : Nat.Prime 54503 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (229, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p229 .nil)))) (by decide +kernel)
private theorem p73034021 : Nat.Prime 73034021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (54503, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p54503 .nil)))) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p745247 : Nat.Prime 745247 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (953, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p953 .nil)))) (by decide +kernel)
private theorem p73034207 : Nat.Prime 73034207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (745247, 1)]) (.cons p2 (.cons p7 (.cons p745247 .nil))) (by decide +kernel)
private theorem row2135 : Covered 2135 2136 :=
  one (certified_pair (j:=2135) (d:=93) p73034021 p73034207 (by decide +kernel))
private theorem p73102453 : Nat.Prime 73102453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (239, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p239 (.cons p359 .nil))))) (by decide +kernel)
private theorem p78101 : Nat.Prime 78101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p71 .nil)))) (by decide +kernel)
private theorem p12183757 : Nat.Prime 12183757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (78101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p78101 .nil)))) (by decide +kernel)
private theorem p73102543 : Nat.Prime 73102543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12183757, 1)]) (.cons p2 (.cons p3 (.cons p12183757 .nil))) (by decide +kernel)
private theorem row2136 : Covered 2136 2137 :=
  one (certified_pair (j:=2136) (d:=45) p73102453 p73102543 (by decide +kernel))
private theorem p15193 : Nat.Prime 15193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (211, 1)]) (.cons p2 (.cons p3 (.cons p211 .nil))) (by decide +kernel)
private theorem p60773 : Nat.Prime 60773 :=
  certified_prime (a:=2) (f:=[(2, 2), (15193, 1)]) (.cons p2 (.cons p15193 .nil)) (by decide +kernel)
private theorem p5226479 : Nat.Prime 5226479 :=
  certified_prime (a:=11) (f:=[(2, 1), (43, 1), (60773, 1)]) (.cons p2 (.cons p43 (.cons p60773 .nil))) (by decide +kernel)
private theorem p73170707 : Nat.Prime 73170707 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (5226479, 1)]) (.cons p2 (.cons p7 (.cons p5226479 .nil))) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p7559 : Nat.Prime 7559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p73171121 : Nat.Prime 73171121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 2), (7559, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7559 .nil)))) (by decide +kernel)
private theorem row2137 : Covered 2137 2138 :=
  one (certified_pair (j:=2137) (d:=207) p73170707 p73171121 (by decide +kernel))
private theorem p3329041 : Nat.Prime 3329041 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p73238903 : Nat.Prime 73238903 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (3329041, 1)]) (.cons p2 (.cons p11 (.cons p3329041 .nil))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p73239821 : Nat.Prime 73239821 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (23, 1), (113, 1), (1409, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p113 (.cons p1409 .nil))))) (by decide +kernel)
private theorem row2138 : Covered 2138 2139 :=
  one (certified_pair (j:=2138) (d:=459) p73238903 p73239821 (by decide +kernel))
private theorem p119783 : Nat.Prime 119783 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (271, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p271 .nil)))) (by decide +kernel)
private theorem p239567 : Nat.Prime 239567 :=
  certified_prime (a:=5) (f:=[(2, 1), (119783, 1)]) (.cons p2 (.cons p119783 .nil)) (by decide +kernel)
private theorem p73307503 : Nat.Prime 73307503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (239567, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p239567 .nil)))) (by decide +kernel)
private theorem p73308181 : Nat.Prime 73308181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (31, 1), (3583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p3583 .nil)))))) (by decide +kernel)
private theorem row2139 : Covered 2139 2140 :=
  one (certified_pair (j:=2139) (d:=339) p73307503 p73308181 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p366881 : Nat.Prime 366881 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (2293, 1)]) (.cons p2 (.cons p5 (.cons p2293 .nil))) (by decide +kernel)
private theorem p73376201 : Nat.Prime 73376201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (366881, 1)]) (.cons p2 (.cons p5 (.cons p366881 .nil))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p40009 : Nat.Prime 40009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p1667 .nil))) (by decide +kernel)
private theorem p73376507 : Nat.Prime 73376507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (131, 1), (40009, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p40009 .nil)))) (by decide +kernel)
private theorem row2140 : Covered 2140 2141 :=
  one (certified_pair (j:=2140) (d:=153) p73376201 p73376507 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1669193 : Nat.Prime 1669193 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1), (727, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p727 .nil)))) (by decide +kernel)
private theorem p73444493 : Nat.Prime 73444493 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1669193, 1)]) (.cons p2 (.cons p11 (.cons p1669193 .nil))) (by decide +kernel)
private theorem p73445303 : Nat.Prime 73445303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 2), (47, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 (.cons p211 .nil))))) (by decide +kernel)
private theorem row2141 : Covered 2141 2142 :=
  one (certified_pair (j:=2141) (d:=405) p73444493 p73445303 (by decide +kernel))
private theorem p73513411 : Nat.Prime 73513411 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (59, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p59 (.cons p1013 .nil)))))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p191441 : Nat.Prime 191441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (2393, 1)]) (.cons p2 (.cons p5 (.cons p2393 .nil))) (by decide +kernel)
private theorem p382883 : Nat.Prime 382883 :=
  certified_prime (a:=2) (f:=[(2, 1), (191441, 1)]) (.cons p2 (.cons p191441 .nil)) (by decide +kernel)
private theorem p73513537 : Nat.Prime 73513537 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (382883, 1)]) (.cons p2 (.cons p3 (.cons p382883 .nil))) (by decide +kernel)
private theorem row2142 : Covered 2142 2143 :=
  one (certified_pair (j:=2142) (d:=63) p73513411 p73513537 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p73582031 : Nat.Prime 73582031 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (43, 1), (211, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p211 (.cons p811 .nil))))) (by decide +kernel)
private theorem p9013 : Nat.Prime 9013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p73582133 : Nat.Prime 73582133 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (157, 1), (9013, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p9013 .nil)))) (by decide +kernel)
private theorem row2143 : Covered 2143 2144 :=
  one (certified_pair (j:=2143) (d:=51) p73582031 p73582133 (by decide +kernel))
private theorem p5521 : Nat.Prime 5521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p320219 : Nat.Prime 320219 :=
  certified_prime (a:=6) (f:=[(2, 1), (29, 1), (5521, 1)]) (.cons p2 (.cons p29 (.cons p5521 .nil))) (by decide +kernel)
private theorem p73650371 : Nat.Prime 73650371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (320219, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p320219 .nil)))) (by decide +kernel)
private theorem p73651073 : Nat.Prime 73651073 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (17, 2), (181, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p181 .nil)))) (by decide +kernel)
private theorem row2144 : Covered 2144 2145 :=
  one (certified_pair (j:=2144) (d:=351) p73650371 p73651073 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p73719277 : Nat.Prime 73719277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2), (29, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p733 .nil))))) (by decide +kernel)
private theorem p4517 : Nat.Prime 4517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1129, 1)]) (.cons p2 (.cons p1129 .nil)) (by decide +kernel)
private theorem p36137 : Nat.Prime 36137 :=
  certified_prime (a:=3) (f:=[(2, 3), (4517, 1)]) (.cons p2 (.cons p4517 .nil)) (by decide +kernel)
private theorem p2457317 : Nat.Prime 2457317 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (36137, 1)]) (.cons p2 (.cons p17 (.cons p36137 .nil))) (by decide +kernel)
private theorem p73719511 : Nat.Prime 73719511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2457317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2457317 .nil)))) (by decide +kernel)
private theorem row2145 : Covered 2145 2146 :=
  one (certified_pair (j:=2145) (d:=117) p73719277 p73719511 (by decide +kernel))
private theorem p36313 : Nat.Prime 36313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p73788017 : Nat.Prime 73788017 :=
  certified_prime (a:=3) (f:=[(2, 4), (127, 1), (36313, 1)]) (.cons p2 (.cons p127 (.cons p36313 .nil))) (by decide +kernel)
private theorem p12583 : Nat.Prime 12583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p50333 : Nat.Prime 50333 :=
  certified_prime (a:=2) (f:=[(2, 2), (12583, 1)]) (.cons p2 (.cons p12583 .nil)) (by decide +kernel)
private theorem p73788179 : Nat.Prime 73788179 :=
  certified_prime (a:=2) (f:=[(2, 1), (733, 1), (50333, 1)]) (.cons p2 (.cons p733 (.cons p50333 .nil))) (by decide +kernel)
private theorem row2146 : Covered 2146 2147 :=
  one (certified_pair (j:=2146) (d:=81) p73788017 p73788179 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p9091 : Nat.Prime 9091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p54547 : Nat.Prime 54547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9091, 1)]) (.cons p2 (.cons p3 (.cons p9091 .nil))) (by decide +kernel)
private theorem p73856639 : Nat.Prime 73856639 :=
  certified_prime (a:=17) (f:=[(2, 1), (677, 1), (54547, 1)]) (.cons p2 (.cons p677 (.cons p54547 .nil))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p138829 : Nat.Prime 138829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p503 .nil)))) (by decide +kernel)
private theorem p73857029 : Nat.Prime 73857029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (138829, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p138829 .nil)))) (by decide +kernel)
private theorem row2147 : Covered 2147 2148 :=
  one (certified_pair (j:=2147) (d:=195) p73856639 p73857029 (by decide +kernel))
private theorem p2464177 : Nat.Prime 2464177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (13, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p359 .nil))))) (by decide +kernel)
private theorem p73925311 : Nat.Prime 73925311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2464177, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2464177 .nil)))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p73925893 : Nat.Prime 73925893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (89, 1), (7691, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p7691 .nil)))) (by decide +kernel)
private theorem row2148 : Covered 2148 2149 :=
  one (certified_pair (j:=2148) (d:=291) p73925311 p73925893 (by decide +kernel))
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p73994363 : Nat.Prime 73994363 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1049, 1), (2713, 1)]) (.cons p2 (.cons p13 (.cons p1049 (.cons p2713 .nil)))) (by decide +kernel)
private theorem p142297 : Nat.Prime 142297 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p73994441 : Nat.Prime 73994441 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (13, 1), (142297, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p142297 .nil)))) (by decide +kernel)
private theorem row2149 : Covered 2149 2150 :=
  one (certified_pair (j:=2149) (d:=39) p73994363 p73994441 (by decide +kernel))
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p74063201 : Nat.Prime 74063201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (43, 1), (2153, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p2153 .nil)))) (by decide +kernel)
private theorem p74063267 : Nat.Prime 74063267 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (389, 1), (4139, 1)]) (.cons p2 (.cons p23 (.cons p389 (.cons p4139 .nil)))) (by decide +kernel)
private theorem row2150 : Covered 2150 2151 :=
  one (certified_pair (j:=2150) (d:=33) p74063201 p74063267 (by decide +kernel))
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p74131693 : Nat.Prime 74131693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (347, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p347 (.cons p937 .nil))))) (by decide +kernel)
private theorem p12355417 : Nat.Prime 12355417 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 4), (23, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p829 .nil)))) (by decide +kernel)
private theorem p74132503 : Nat.Prime 74132503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (12355417, 1)]) (.cons p2 (.cons p3 (.cons p12355417 .nil))) (by decide +kernel)
private theorem row2151 : Covered 2151 2152 :=
  one (certified_pair (j:=2151) (d:=405) p74131693 p74132503 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p74200649 : Nat.Prime 74200649 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (107, 1), (5099, 1)]) (.cons p2 (.cons p17 (.cons p107 (.cons p5099 .nil)))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p10159 : Nat.Prime 10159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p1693 .nil))) (by decide +kernel)
private theorem p37100669 : Nat.Prime 37100669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (83, 1), (10159, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p10159 .nil)))) (by decide +kernel)
private theorem p74201339 : Nat.Prime 74201339 :=
  certified_prime (a:=2) (f:=[(2, 1), (37100669, 1)]) (.cons p2 (.cons p37100669 .nil)) (by decide +kernel)
private theorem row2152 : Covered 2152 2153 :=
  one (certified_pair (j:=2152) (d:=345) p74200649 p74201339 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p9283739 : Nat.Prime 9283739 :=
  certified_prime (a:=2) (f:=[(2, 1), (919, 1), (5051, 1)]) (.cons p2 (.cons p919 (.cons p5051 .nil))) (by decide +kernel)
private theorem p74269913 : Nat.Prime 74269913 :=
  certified_prime (a:=3) (f:=[(2, 3), (9283739, 1)]) (.cons p2 (.cons p9283739 .nil)) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p74269931 : Nat.Prime 74269931 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (317, 1), (3347, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p317 (.cons p3347 .nil))))) (by decide +kernel)
private theorem row2153 : Covered 2153 2154 :=
  one (certified_pair (j:=2153) (d:=9) p74269913 p74269931 (by decide +kernel))
private theorem p344161 : Nat.Prime 344161 :=
  certified_prime (a:=28) (f:=[(2, 5), (3, 2), (5, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p239 .nil)))) (by decide +kernel)
private theorem p74338777 : Nat.Prime 74338777 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (344161, 1)]) (.cons p2 (.cons p3 (.cons p344161 .nil))) (by decide +kernel)
private theorem p302191 : Nat.Prime 302191 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1439 .nil))))) (by decide +kernel)
private theorem p74338987 : Nat.Prime 74338987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (302191, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p302191 .nil)))) (by decide +kernel)
private theorem row2154 : Covered 2154 2155 :=
  one (certified_pair (j:=2154) (d:=105) p74338777 p74338987 (by decide +kernel))
private theorem p74407871 : Nat.Prime 74407871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (163, 1), (191, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p191 (.cons p239 .nil))))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p74407877 : Nat.Prime 74407877 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (227, 2)]) (.cons p2 (.cons p19 (.cons p227 .nil))) (by decide +kernel)
private theorem row2155 : Covered 2155 2156 :=
  one (certified_pair (j:=2155) (d:=3) p74407871 p74407877 (by decide +kernel))
private theorem p44017 : Nat.Prime 44017 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p792307 : Nat.Prime 792307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (44017, 1)]) (.cons p2 (.cons p3 (.cons p44017 .nil))) (by decide +kernel)
private theorem p74476859 : Nat.Prime 74476859 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (792307, 1)]) (.cons p2 (.cons p47 (.cons p792307 .nil))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p127529 : Nat.Prime 127529 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (839, 1)]) (.cons p2 (.cons p19 (.cons p839 .nil))) (by decide +kernel)
private theorem p74476937 : Nat.Prime 74476937 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (127529, 1)]) (.cons p2 (.cons p73 (.cons p127529 .nil))) (by decide +kernel)
private theorem row2156 : Covered 2156 2157 :=
  one (certified_pair (j:=2156) (d:=39) p74476859 p74476937 (by decide +kernel))
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p74545951 : Nat.Prime 74545951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (17137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p17137 .nil))))) (by decide +kernel)
private theorem p74545957 : Nat.Prime 74545957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1439, 2)]) (.cons p2 (.cons p3 (.cons p1439 .nil))) (by decide +kernel)
private theorem row2157 : Covered 2157 2158 :=
  one (certified_pair (j:=2157) (d:=3) p74545951 p74545957 (by decide +kernel))
private theorem p74614901 : Nat.Prime 74614901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1), (173, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p173 (.cons p227 .nil))))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p3730759 : Nat.Prime 3730759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (709, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p709 (.cons p877 .nil)))) (by decide +kernel)
private theorem p37307591 : Nat.Prime 37307591 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (3730759, 1)]) (.cons p2 (.cons p5 (.cons p3730759 .nil))) (by decide +kernel)
private theorem p74615183 : Nat.Prime 74615183 :=
  certified_prime (a:=5) (f:=[(2, 1), (37307591, 1)]) (.cons p2 (.cons p37307591 .nil)) (by decide +kernel)
private theorem row2158 : Covered 2158 2159 :=
  one (certified_pair (j:=2158) (d:=141) p74614901 p74615183 (by decide +kernel))
private theorem p33581 : Nat.Prime 33581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p9335519 : Nat.Prime 9335519 :=
  certified_prime (a:=7) (f:=[(2, 1), (139, 1), (33581, 1)]) (.cons p2 (.cons p139 (.cons p33581 .nil))) (by decide +kernel)
private theorem p74684153 : Nat.Prime 74684153 :=
  certified_prime (a:=3) (f:=[(2, 3), (9335519, 1)]) (.cons p2 (.cons p9335519 .nil)) (by decide +kernel)
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p74684171 : Nat.Prime 74684171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (179, 1), (3793, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p179 (.cons p3793 .nil))))) (by decide +kernel)
private theorem row2159 : Covered 2159 2160 :=
  one (certified_pair (j:=2159) (d:=9) p74684153 p74684171 (by decide +kernel))
private theorem p519119 : Nat.Prime 519119 :=
  certified_prime (a:=17) (f:=[(2, 1), (19, 2), (719, 1)]) (.cons p2 (.cons p19 (.cons p719 .nil))) (by decide +kernel)
private theorem p74753137 : Nat.Prime 74753137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (519119, 1)]) (.cons p2 (.cons p3 (.cons p519119 .nil))) (by decide +kernel)
private theorem p355969 : Nat.Prime 355969 :=
  certified_prime (a:=14) (f:=[(2, 7), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p74753491 : Nat.Prime 74753491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (355969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p355969 .nil))))) (by decide +kernel)
private theorem row2160 : Covered 2160 2161 :=
  one (certified_pair (j:=2160) (d:=177) p74753137 p74753491 (by decide +kernel))
private theorem p37411193 : Nat.Prime 37411193 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (13, 2), (59, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p59 (.cons p67 .nil))))) (by decide +kernel)
private theorem p74822387 : Nat.Prime 74822387 :=
  certified_prime (a:=2) (f:=[(2, 1), (37411193, 1)]) (.cons p2 (.cons p37411193 .nil)) (by decide +kernel)
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p74822609 : Nat.Prime 74822609 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (19, 1), (5023, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p5023 .nil)))) (by decide +kernel)
private theorem row2161 : Covered 2161 2162 :=
  one (certified_pair (j:=2161) (d:=111) p74822387 p74822609 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p18722827 : Nat.Prime 18722827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (47, 1), (2459, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2459 .nil)))) (by decide +kernel)
private theorem p74891309 : Nat.Prime 74891309 :=
  certified_prime (a:=2) (f:=[(2, 2), (18722827, 1)]) (.cons p2 (.cons p18722827 .nil)) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p1337359 : Nat.Prime 1337359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p881 .nil))))) (by decide +kernel)
private theorem p5349437 : Nat.Prime 5349437 :=
  certified_prime (a:=2) (f:=[(2, 2), (1337359, 1)]) (.cons p2 (.cons p1337359 .nil)) (by decide +kernel)
private theorem p74892119 : Nat.Prime 74892119 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (5349437, 1)]) (.cons p2 (.cons p7 (.cons p5349437 .nil))) (by decide +kernel)
private theorem row2162 : Covered 2162 2163 :=
  one (certified_pair (j:=2162) (d:=405) p74891309 p74892119 (by decide +kernel))
private theorem p18787 : Nat.Prime 18787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p74960131 : Nat.Prime 74960131 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (18787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p18787 .nil)))))) (by decide +kernel)
private theorem p65071 : Nat.Prime 65071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p74961793 : Nat.Prime 74961793 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (65071, 1)]) (.cons p2 (.cons p3 (.cons p65071 .nil))) (by decide +kernel)
private theorem row2163 : Covered 2163 2164 :=
  one (certified_pair (j:=2163) (d:=831) p74960131 p74961793 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p75030077 : Nat.Prime 75030077 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (127, 1), (463, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p127 (.cons p463 .nil))))) (by decide +kernel)
private theorem p310043 : Nat.Prime 310043 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (41, 1), (199, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p199 .nil)))) (by decide +kernel)
private theorem p75030407 : Nat.Prime 75030407 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (310043, 1)]) (.cons p2 (.cons p11 (.cons p310043 .nil))) (by decide +kernel)
private theorem row2164 : Covered 2164 2165 :=
  one (certified_pair (j:=2164) (d:=165) p75030077 p75030407 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p75099197 : Nat.Prime 75099197 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (557, 1), (911, 1)]) (.cons p2 (.cons p37 (.cons p557 (.cons p911 .nil)))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11483 : Nat.Prime 11483 :=
  certified_prime (a:=2) (f:=[(2, 1), (5741, 1)]) (.cons p2 (.cons p5741 .nil)) (by decide +kernel)
private theorem p68899 : Nat.Prime 68899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11483, 1)]) (.cons p2 (.cons p3 (.cons p11483 .nil))) (by decide +kernel)
private theorem p75099911 : Nat.Prime 75099911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (109, 1), (68899, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p68899 .nil)))) (by decide +kernel)
private theorem row2165 : Covered 2165 2166 :=
  one (certified_pair (j:=2165) (d:=357) p75099197 p75099911 (by decide +kernel))
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p75168739 : Nat.Prime 75168739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (31, 1), (5857, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p5857 .nil))))) (by decide +kernel)
private theorem p78301 : Nat.Prime 78301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p783011 : Nat.Prime 783011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (78301, 1)]) (.cons p2 (.cons p5 (.cons p78301 .nil))) (by decide +kernel)
private theorem p75169057 : Nat.Prime 75169057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (783011, 1)]) (.cons p2 (.cons p3 (.cons p783011 .nil))) (by decide +kernel)
private theorem row2166 : Covered 2166 2167 :=
  one (certified_pair (j:=2166) (d:=159) p75168739 p75169057 (by decide +kernel))
private theorem p75238199 : Nat.Prime 75238199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (41, 2), (139, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p41 (.cons p139 .nil))))) (by decide +kernel)
private theorem p97459 : Nat.Prime 97459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p439 .nil)))) (by decide +kernel)
private theorem p75238349 : Nat.Prime 75238349 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1), (97459, 1)]) (.cons p2 (.cons p193 (.cons p97459 .nil))) (by decide +kernel)
private theorem row2167 : Covered 2167 2168 :=
  one (certified_pair (j:=2167) (d:=75) p75238199 p75238349 (by decide +kernel))
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p75307601 : Nat.Prime 75307601 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (59, 1), (3191, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p3191 .nil)))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p10103 : Nat.Prime 10103 :=
  certified_prime (a:=5) (f:=[(2, 1), (5051, 1)]) (.cons p2 (.cons p5051 .nil)) (by decide +kernel)
private theorem p75307763 : Nat.Prime 75307763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3727, 1), (10103, 1)]) (.cons p2 (.cons p3727 (.cons p10103 .nil))) (by decide +kernel)
private theorem row2168 : Covered 2168 2169 :=
  one (certified_pair (j:=2168) (d:=81) p75307601 p75307763 (by decide +kernel))
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2093807 : Nat.Prime 2093807 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (7321, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p7321 .nil)))) (by decide +kernel)
private theorem p75377053 : Nat.Prime 75377053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2093807, 1)]) (.cons p2 (.cons p3 (.cons p2093807 .nil))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p75377191 : Nat.Prime 75377191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (47, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p1091 .nil)))))) (by decide +kernel)
private theorem row2169 : Covered 2169 2170 :=
  one (certified_pair (j:=2169) (d:=69) p75377053 p75377191 (by decide +kernel))
private theorem p11321 : Nat.Prime 11321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p283 .nil))) (by decide +kernel)
private theorem p22643 : Nat.Prime 22643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11321, 1)]) (.cons p2 (.cons p11321 .nil)) (by decide +kernel)
private theorem p75446477 : Nat.Prime 75446477 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (17, 1), (22643, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p22643 .nil)))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p75446711 : Nat.Prime 75446711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (113, 1), (179, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p179 (.cons p373 .nil))))) (by decide +kernel)
private theorem row2170 : Covered 2170 2171 :=
  one (certified_pair (j:=2170) (d:=117) p75446477 p75446711 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p75515903 : Nat.Prime 75515903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (439, 1), (1117, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p439 (.cons p1117 .nil))))) (by decide +kernel)
private theorem p8597 : Nat.Prime 8597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p307 .nil))) (by decide +kernel)
private theorem p309493 : Nat.Prime 309493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (8597, 1)]) (.cons p2 (.cons p3 (.cons p8597 .nil))) (by decide +kernel)
private theorem p75516293 : Nat.Prime 75516293 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (309493, 1)]) (.cons p2 (.cons p61 (.cons p309493 .nil))) (by decide +kernel)
private theorem row2171 : Covered 2171 2172 :=
  one (certified_pair (j:=2171) (d:=195) p75515903 p75516293 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p75585577 : Nat.Prime 75585577 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (191, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p191 (.cons p1499 .nil))))) (by decide +kernel)
private theorem p75585691 : Nat.Prime 75585691 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (131, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p2137 .nil))))) (by decide +kernel)
private theorem row2172 : Covered 2172 2173 :=
  one (certified_pair (j:=2172) (d:=57) p75585577 p75585691 (by decide +kernel))
private theorem p2701969 : Nat.Prime 2701969 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (181, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p311 .nil)))) (by decide +kernel)
private theorem p75655133 : Nat.Prime 75655133 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (2701969, 1)]) (.cons p2 (.cons p7 (.cons p2701969 .nil))) (by decide +kernel)
private theorem p445031 : Nat.Prime 445031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (191, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p233 .nil)))) (by decide +kernel)
private theorem p75655271 : Nat.Prime 75655271 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (17, 1), (445031, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p445031 .nil)))) (by decide +kernel)
private theorem row2173 : Covered 2173 2174 :=
  one (certified_pair (j:=2173) (d:=69) p75655133 p75655271 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p75724223 : Nat.Prime 75724223 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (373, 1), (853, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p373 (.cons p853 .nil))))) (by decide +kernel)
private theorem p75725381 : Nat.Prime 75725381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (137, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p137 (.cons p953 .nil))))) (by decide +kernel)
private theorem row2174 : Covered 2174 2175 :=
  one (certified_pair (j:=2174) (d:=579) p75724223 p75725381 (by decide +kernel))
private theorem p109847 : Nat.Prime 109847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4993, 1)]) (.cons p2 (.cons p11 (.cons p4993 .nil))) (by decide +kernel)
private theorem p75794431 : Nat.Prime 75794431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (109847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p109847 .nil))))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p75794437 : Nat.Prime 75794437 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1451, 2)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem row2175 : Covered 2175 2176 :=
  one (certified_pair (j:=2175) (d:=3) p75794431 p75794437 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p75864059 : Nat.Prime 75864059 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (839, 1), (1559, 1)]) (.cons p2 (.cons p29 (.cons p839 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p1185377 : Nat.Prime 1185377 :=
  certified_prime (a:=5) (f:=[(2, 5), (17, 1), (2179, 1)]) (.cons p2 (.cons p17 (.cons p2179 .nil))) (by decide +kernel)
private theorem p9483017 : Nat.Prime 9483017 :=
  certified_prime (a:=3) (f:=[(2, 3), (1185377, 1)]) (.cons p2 (.cons p1185377 .nil)) (by decide +kernel)
private theorem p75864137 : Nat.Prime 75864137 :=
  certified_prime (a:=3) (f:=[(2, 3), (9483017, 1)]) (.cons p2 (.cons p9483017 .nil)) (by decide +kernel)
private theorem row2176 : Covered 2176 2177 :=
  one (certified_pair (j:=2176) (d:=39) p75864059 p75864137 (by decide +kernel))
private theorem p75933581 : Nat.Prime 75933581 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (23, 1), (383, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p383 (.cons p431 .nil))))) (by decide +kernel)
private theorem p1309207 : Nat.Prime 1309207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (53, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 (.cons p179 .nil))))) (by decide +kernel)
private theorem p75934007 : Nat.Prime 75934007 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1309207, 1)]) (.cons p2 (.cons p29 (.cons p1309207 .nil))) (by decide +kernel)
private theorem row2177 : Covered 2177 2178 :=
  one (certified_pair (j:=2177) (d:=213) p75933581 p75934007 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p14281 : Nat.Prime 14281 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p76003483 : Nat.Prime 76003483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (887, 1), (14281, 1)]) (.cons p2 (.cons p3 (.cons p887 (.cons p14281 .nil)))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p76003561 : Nat.Prime 76003561 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (61, 1), (3461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p3461 .nil))))) (by decide +kernel)
private theorem row2178 : Covered 2178 2179 :=
  one (certified_pair (j:=2178) (d:=39) p76003483 p76003561 (by decide +kernel))
private theorem p46273 : Nat.Prime 46273 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p277639 : Nat.Prime 277639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (46273, 1)]) (.cons p2 (.cons p3 (.cons p46273 .nil))) (by decide +kernel)
private theorem p76073087 : Nat.Prime 76073087 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (277639, 1)]) (.cons p2 (.cons p137 (.cons p277639 .nil))) (by decide +kernel)
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p19018369 : Nat.Prime 19018369 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3), (5503, 1)]) (.cons p2 (.cons p3 (.cons p5503 .nil))) (by decide +kernel)
private theorem p76073477 : Nat.Prime 76073477 :=
  certified_prime (a:=2) (f:=[(2, 2), (19018369, 1)]) (.cons p2 (.cons p19018369 .nil)) (by decide +kernel)
private theorem row2179 : Covered 2179 2180 :=
  one (certified_pair (j:=2179) (d:=195) p76073087 p76073477 (by decide +kernel))
private theorem p5438777 : Nat.Prime 5438777 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (17, 1), (29, 1), (197, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p29 (.cons p197 .nil))))) (by decide +kernel)
private theorem p76142879 : Nat.Prime 76142879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (5438777, 1)]) (.cons p2 (.cons p7 (.cons p5438777 .nil))) (by decide +kernel)
private theorem p793159 : Nat.Prime 793159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (163, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p811 .nil)))) (by decide +kernel)
private theorem p19035817 : Nat.Prime 19035817 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (793159, 1)]) (.cons p2 (.cons p3 (.cons p793159 .nil))) (by decide +kernel)
private theorem p76143269 : Nat.Prime 76143269 :=
  certified_prime (a:=2) (f:=[(2, 2), (19035817, 1)]) (.cons p2 (.cons p19035817 .nil)) (by decide +kernel)
private theorem row2180 : Covered 2180 2181 :=
  one (certified_pair (j:=2180) (d:=195) p76142879 p76143269 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p76212889 : Nat.Prime 76212889 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (1103, 1), (2879, 1)]) (.cons p2 (.cons p3 (.cons p1103 (.cons p2879 .nil)))) (by decide +kernel)
private theorem p11783 : Nat.Prime 11783 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p164963 : Nat.Prime 164963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11783, 1)]) (.cons p2 (.cons p7 (.cons p11783 .nil))) (by decide +kernel)
private theorem p76212907 : Nat.Prime 76212907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (164963, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p164963 .nil))))) (by decide +kernel)
private theorem row2181 : Covered 2181 2182 :=
  one (certified_pair (j:=2181) (d:=9) p76212889 p76212907 (by decide +kernel))
private theorem p529741 : Nat.Prime 529741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 5), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p19070677 : Nat.Prime 19070677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (529741, 1)]) (.cons p2 (.cons p3 (.cons p529741 .nil))) (by decide +kernel)
private theorem p76282709 : Nat.Prime 76282709 :=
  certified_prime (a:=2) (f:=[(2, 2), (19070677, 1)]) (.cons p2 (.cons p19070677 .nil)) (by decide +kernel)
private theorem p24481 : Nat.Prime 24481 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p38141399 : Nat.Prime 38141399 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (41, 1), (24481, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p24481 .nil)))) (by decide +kernel)
private theorem p76282799 : Nat.Prime 76282799 :=
  certified_prime (a:=13) (f:=[(2, 1), (38141399, 1)]) (.cons p2 (.cons p38141399 .nil)) (by decide +kernel)
private theorem row2182 : Covered 2182 2183 :=
  one (certified_pair (j:=2182) (d:=45) p76282709 p76282799 (by decide +kernel))
private theorem p32939 : Nat.Prime 32939 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (383, 1)]) (.cons p2 (.cons p43 (.cons p383 .nil))) (by decide +kernel)
private theorem p76352603 : Nat.Prime 76352603 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (61, 1), (32939, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p32939 .nil)))) (by decide +kernel)
private theorem p1908817 : Nat.Prime 1908817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p76352681 : Nat.Prime 76352681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (1908817, 1)]) (.cons p2 (.cons p5 (.cons p1908817 .nil))) (by decide +kernel)
private theorem row2183 : Covered 2183 2184 :=
  one (certified_pair (j:=2183) (d:=39) p76352603 p76352681 (by decide +kernel))
private theorem p909791 : Nat.Prime 909791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p317 .nil))))) (by decide +kernel)
private theorem p1819583 : Nat.Prime 1819583 :=
  certified_prime (a:=5) (f:=[(2, 1), (909791, 1)]) (.cons p2 (.cons p909791 .nil)) (by decide +kernel)
private theorem p76422487 : Nat.Prime 76422487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1819583, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1819583 .nil)))) (by decide +kernel)
private theorem p37243 : Nat.Prime 37243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2069, 1)]) (.cons p2 (.cons p3 (.cons p2069 .nil))) (by decide +kernel)
private theorem p76422637 : Nat.Prime 76422637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1), (37243, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37243 .nil)))) (by decide +kernel)
private theorem row2184 : Covered 2184 2185 :=
  one (certified_pair (j:=2184) (d:=75) p76422487 p76422637 (by decide +kernel))
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p26783 : Nat.Prime 26783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1913, 1)]) (.cons p2 (.cons p7 (.cons p1913 .nil))) (by decide +kernel)
private theorem p321397 : Nat.Prime 321397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (26783, 1)]) (.cons p2 (.cons p3 (.cons p26783 .nil))) (by decide +kernel)
private theorem p76492487 : Nat.Prime 76492487 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (321397, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p321397 .nil)))) (by decide +kernel)
private theorem p48413 : Nat.Prime 48413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p76492541 : Nat.Prime 76492541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (48413, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p48413 .nil)))) (by decide +kernel)
private theorem row2185 : Covered 2185 2186 :=
  one (certified_pair (j:=2185) (d:=27) p76492487 p76492541 (by decide +kernel))
private theorem p76561997 : Nat.Prime 76561997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (719, 1), (3803, 1)]) (.cons p2 (.cons p7 (.cons p719 (.cons p3803 .nil)))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12149 : Nat.Prime 12149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3037, 1)]) (.cons p2 (.cons p3037 .nil)) (by decide +kernel)
private theorem p76562999 : Nat.Prime 76562999 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (137, 1), (12149, 1)]) (.cons p2 (.cons p23 (.cons p137 (.cons p12149 .nil)))) (by decide +kernel)
private theorem row2186 : Covered 2186 2187 :=
  one (certified_pair (j:=2186) (d:=501) p76561997 p76562999 (by decide +kernel))
private theorem p8447 : Nat.Prime 8447 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p41 (.cons p103 .nil))) (by decide +kernel)
private theorem p67577 : Nat.Prime 67577 :=
  certified_prime (a:=3) (f:=[(2, 3), (8447, 1)]) (.cons p2 (.cons p8447 .nil)) (by decide +kernel)
private theorem p76632319 : Nat.Prime 76632319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (7, 1), (67577, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67577 .nil)))) (by decide +kernel)
private theorem p148513 : Nat.Prime 148513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p76632709 : Nat.Prime 76632709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (148513, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p148513 .nil)))) (by decide +kernel)
private theorem row2187 : Covered 2187 2188 :=
  one (certified_pair (j:=2187) (d:=195) p76632319 p76632709 (by decide +kernel))
private theorem p25913 : Nat.Prime 25913 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (79, 1)]) (.cons p2 (.cons p41 (.cons p79 .nil))) (by decide +kernel)
private theorem p76702481 : Nat.Prime 76702481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (25913, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p25913 .nil)))) (by decide +kernel)
private theorem p31513 : Nat.Prime 31513 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p76702643 : Nat.Prime 76702643 :=
  certified_prime (a:=2) (f:=[(2, 1), (1217, 1), (31513, 1)]) (.cons p2 (.cons p1217 (.cons p31513 .nil))) (by decide +kernel)
private theorem row2188 : Covered 2188 2189 :=
  one (certified_pair (j:=2188) (d:=81) p76702481 p76702643 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p498523 : Nat.Prime 498523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4373 .nil)))) (by decide +kernel)
private theorem p76772543 : Nat.Prime 76772543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (498523, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p498523 .nil)))) (by decide +kernel)
private theorem p11257 : Nat.Prime 11257 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p76772741 : Nat.Prime 76772741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (31, 1), (11257, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p11257 .nil))))) (by decide +kernel)
private theorem row2189 : Covered 2189 2190 :=
  one (certified_pair (j:=2189) (d:=99) p76772543 p76772741 (by decide +kernel))
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2561411 : Nat.Prime 2561411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (3823, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p3823 .nil)))) (by decide +kernel)
private theorem p76842331 : Nat.Prime 76842331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2561411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2561411 .nil)))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p533633 : Nat.Prime 533633 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (379, 1)]) (.cons p2 (.cons p11 (.cons p379 .nil))) (by decide +kernel)
private theorem p3201799 : Nat.Prime 3201799 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (533633, 1)]) (.cons p2 (.cons p3 (.cons p533633 .nil))) (by decide +kernel)
private theorem p76843177 : Nat.Prime 76843177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3201799, 1)]) (.cons p2 (.cons p3 (.cons p3201799 .nil))) (by decide +kernel)
private theorem row2190 : Covered 2190 2191 :=
  one (certified_pair (j:=2190) (d:=423) p76842331 p76843177 (by decide +kernel))
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p91129 : Nat.Prime 91129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p3797 .nil))) (by decide +kernel)
private theorem p76912877 : Nat.Prime 76912877 :=
  certified_prime (a:=2) (f:=[(2, 2), (211, 1), (91129, 1)]) (.cons p2 (.cons p211 (.cons p91129 .nil))) (by decide +kernel)
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p573977 : Nat.Prime 573977 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (5519, 1)]) (.cons p2 (.cons p13 (.cons p5519 .nil))) (by decide +kernel)
private theorem p76912919 : Nat.Prime 76912919 :=
  certified_prime (a:=13) (f:=[(2, 1), (67, 1), (573977, 1)]) (.cons p2 (.cons p67 (.cons p573977 .nil))) (by decide +kernel)
private theorem row2191 : Covered 2191 2192 :=
  one (certified_pair (j:=2191) (d:=21) p76912877 p76912919 (by decide +kernel))
private theorem p463753 : Nat.Prime 463753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (19, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p113 .nil)))) (by decide +kernel)
private theorem p76982999 : Nat.Prime 76982999 :=
  certified_prime (a:=7) (f:=[(2, 1), (83, 1), (463753, 1)]) (.cons p2 (.cons p83 (.cons p463753 .nil))) (by decide +kernel)
private theorem p9941 : Nat.Prime 9941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1749617 : Nat.Prime 1749617 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (9941, 1)]) (.cons p2 (.cons p11 (.cons p9941 .nil))) (by decide +kernel)
private theorem p76983149 : Nat.Prime 76983149 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1749617, 1)]) (.cons p2 (.cons p11 (.cons p1749617 .nil))) (by decide +kernel)
private theorem row2192 : Covered 2192 2193 :=
  one (certified_pair (j:=2192) (d:=75) p76982999 p76983149 (by decide +kernel))
private theorem p15073 : Nat.Prime 15073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p77053177 : Nat.Prime 77053177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (71, 1), (15073, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p15073 .nil)))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p27737 : Nat.Prime 27737 :=
  certified_prime (a:=3) (f:=[(2, 3), (3467, 1)]) (.cons p2 (.cons p3467 .nil)) (by decide +kernel)
private theorem p77053387 : Nat.Prime 77053387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (463, 1), (27737, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p27737 .nil)))) (by decide +kernel)
private theorem row2193 : Covered 2193 2194 :=
  one (certified_pair (j:=2193) (d:=105) p77053177 p77053387 (by decide +kernel))
private theorem p57727 : Nat.Prime 57727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1069, 1)]) (.cons p2 (.cons p3 (.cons p1069 .nil))) (by decide +kernel)
private theorem p77123273 : Nat.Prime 77123273 :=
  certified_prime (a:=3) (f:=[(2, 3), (167, 1), (57727, 1)]) (.cons p2 (.cons p167 (.cons p57727 .nil))) (by decide +kernel)
private theorem p105649 : Nat.Prime 105649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (31, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p71 .nil)))) (by decide +kernel)
private theorem p77123771 : Nat.Prime 77123771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (105649, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p105649 .nil)))) (by decide +kernel)
private theorem row2194 : Covered 2194 2195 :=
  one (certified_pair (j:=2194) (d:=249) p77123273 p77123771 (by decide +kernel))
private theorem p30013 : Nat.Prime 30013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p61 .nil)))) (by decide +kernel)
private theorem p77193437 : Nat.Prime 77193437 :=
  certified_prime (a:=2) (f:=[(2, 2), (643, 1), (30013, 1)]) (.cons p2 (.cons p643 (.cons p30013 .nil))) (by decide +kernel)
private theorem p77194151 : Nat.Prime 77194151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (19, 1), (83, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p83 (.cons p89 .nil)))))) (by decide +kernel)
private theorem row2195 : Covered 2195 2196 :=
  one (certified_pair (j:=2195) (d:=357) p77193437 p77194151 (by decide +kernel))
private theorem p27457 : Nat.Prime 27457 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p77263999 : Nat.Prime 77263999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (27457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p27457 .nil))))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p77264197 : Nat.Prime 77264197 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (1039, 1), (6197, 1)]) (.cons p2 (.cons p3 (.cons p1039 (.cons p6197 .nil)))) (by decide +kernel)
private theorem row2196 : Covered 2196 2197 :=
  one (certified_pair (j:=2196) (d:=99) p77263999 p77264197 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p7733431 : Nat.Prime 7733431 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (29, 1), (2963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2963 .nil))))) (by decide +kernel)
private theorem p77334311 : Nat.Prime 77334311 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7733431, 1)]) (.cons p2 (.cons p5 (.cons p7733431 .nil))) (by decide +kernel)
private theorem p64661 : Nat.Prime 64661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p77334557 : Nat.Prime 77334557 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (23, 1), (64661, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p64661 .nil)))) (by decide +kernel)
private theorem row2197 : Covered 2197 2198 :=
  one (certified_pair (j:=2197) (d:=123) p77334311 p77334557 (by decide +kernel))
private theorem p15739 : Nat.Prime 15739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 .nil)))) (by decide +kernel)
private theorem p77404403 : Nat.Prime 77404403 :=
  certified_prime (a:=2) (f:=[(2, 1), (2459, 1), (15739, 1)]) (.cons p2 (.cons p2459 (.cons p15739 .nil))) (by decide +kernel)
private theorem p193513 : Nat.Prime 193513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p733 .nil)))) (by decide +kernel)
private theorem p77405201 : Nat.Prime 77405201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (193513, 1)]) (.cons p2 (.cons p5 (.cons p193513 .nil))) (by decide +kernel)
private theorem row2198 : Covered 2198 2199 :=
  one (certified_pair (j:=2198) (d:=399) p77404403 p77405201 (by decide +kernel))
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p77475091 : Nat.Prime 77475091 :=
  certified_prime (a:=41) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 2), (3049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p3049 .nil)))))) (by decide +kernel)
private theorem p9439 : Nat.Prime 9439 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p77475313 : Nat.Prime 77475313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (19, 1), (9439, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p9439 .nil)))) (by decide +kernel)
private theorem row2199 : Covered 2199 2200 :=
  one (certified_pair (j:=2199) (d:=111) p77475091 p77475313 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p160883 : Nat.Prime 160883 :=
  certified_prime (a:=2) (f:=[(2, 1), (257, 1), (313, 1)]) (.cons p2 (.cons p257 (.cons p313 .nil))) (by decide +kernel)
private theorem p77545607 : Nat.Prime 77545607 :=
  certified_prime (a:=5) (f:=[(2, 1), (241, 1), (160883, 1)]) (.cons p2 (.cons p241 (.cons p160883 .nil))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3877283 : Nat.Prime 3877283 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 2), (521, 1)]) (.cons p2 (.cons p61 (.cons p521 .nil))) (by decide +kernel)
private theorem p77545661 : Nat.Prime 77545661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3877283, 1)]) (.cons p2 (.cons p5 (.cons p3877283 .nil))) (by decide +kernel)
private theorem row2200 : Covered 2200 2201 :=
  one (certified_pair (j:=2200) (d:=27) p77545607 p77545661 (by decide +kernel))
private theorem p3528001 : Nat.Prime 3528001 :=
  certified_prime (a:=31) (f:=[(2, 6), (3, 2), (5, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p77616023 : Nat.Prime 77616023 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (3528001, 1)]) (.cons p2 (.cons p11 (.cons p3528001 .nil))) (by decide +kernel)
private theorem p19404043 : Nat.Prime 19404043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (53, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p53 (.cons p379 .nil)))))) (by decide +kernel)
private theorem p77616173 : Nat.Prime 77616173 :=
  certified_prime (a:=2) (f:=[(2, 2), (19404043, 1)]) (.cons p2 (.cons p19404043 .nil)) (by decide +kernel)
private theorem row2201 : Covered 2201 2202 :=
  one (certified_pair (j:=2201) (d:=75) p77616023 p77616173 (by decide +kernel))
private theorem p77686417 : Nat.Prime 77686417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (199, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p2711 .nil)))) (by decide +kernel)
private theorem p77686771 : Nat.Prime 77686771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (47, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p47 (.cons p463 .nil))))))) (by decide +kernel)
private theorem row2202 : Covered 2202 2203 :=
  one (certified_pair (j:=2202) (d:=177) p77686417 p77686771 (by decide +kernel))
private theorem p3887831 : Nat.Prime 3887831 :=
  certified_prime (a:=31) (f:=[(2, 1), (5, 1), (139, 1), (2797, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p2797 .nil)))) (by decide +kernel)
private theorem p77756621 : Nat.Prime 77756621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3887831, 1)]) (.cons p2 (.cons p5 (.cons p3887831 .nil))) (by decide +kernel)
private theorem p3887881 : Nat.Prime 3887881 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (179, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p181 .nil))))) (by decide +kernel)
private theorem p38878811 : Nat.Prime 38878811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3887881, 1)]) (.cons p2 (.cons p5 (.cons p3887881 .nil))) (by decide +kernel)
private theorem p77757623 : Nat.Prime 77757623 :=
  certified_prime (a:=5) (f:=[(2, 1), (38878811, 1)]) (.cons p2 (.cons p38878811 .nil)) (by decide +kernel)
private theorem row2203 : Covered 2203 2204 :=
  one (certified_pair (j:=2203) (d:=501) p77756621 p77757623 (by decide +kernel))
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p3891383 : Nat.Prime 3891383 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (79, 1), (2239, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p2239 .nil)))) (by decide +kernel)
private theorem p77827661 : Nat.Prime 77827661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3891383, 1)]) (.cons p2 (.cons p5 (.cons p3891383 .nil))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p77827703 : Nat.Prime 77827703 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1), (9241, 1)]) (.cons p2 (.cons p4211 (.cons p9241 .nil))) (by decide +kernel)
private theorem row2204 : Covered 2204 2205 :=
  one (certified_pair (j:=2204) (d:=21) p77827661 p77827703 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p77897557 : Nat.Prime 77897557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (229, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p229 (.cons p859 .nil))))) (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p199741 : Nat.Prime 199741 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (3329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3329 .nil)))) (by decide +kernel)
private theorem p77898991 : Nat.Prime 77898991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (199741, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p199741 .nil))))) (by decide +kernel)
private theorem row2205 : Covered 2205 2206 :=
  one (certified_pair (j:=2205) (d:=717) p77897557 p77898991 (by decide +kernel))
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p77968763 : Nat.Prime 77968763 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (431, 1), (3119, 1)]) (.cons p2 (.cons p29 (.cons p431 (.cons p3119 .nil)))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p77969033 : Nat.Prime 77969033 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1), (7561, 1)]) (.cons p2 (.cons p1289 (.cons p7561 .nil))) (by decide +kernel)
private theorem row2206 : Covered 2206 2207 :=
  one (certified_pair (j:=2206) (d:=135) p77968763 p77969033 (by decide +kernel))
private theorem p907433 : Nat.Prime 907433 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (3659, 1)]) (.cons p2 (.cons p31 (.cons p3659 .nil))) (by decide +kernel)
private theorem p78039239 : Nat.Prime 78039239 :=
  certified_prime (a:=11) (f:=[(2, 1), (43, 1), (907433, 1)]) (.cons p2 (.cons p43 (.cons p907433 .nil))) (by decide +kernel)
private theorem p154841 : Nat.Prime 154841 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p19509967 : Nat.Prime 19509967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (154841, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p154841 .nil)))) (by decide +kernel)
private theorem p78039869 : Nat.Prime 78039869 :=
  certified_prime (a:=2) (f:=[(2, 2), (19509967, 1)]) (.cons p2 (.cons p19509967 .nil)) (by decide +kernel)
private theorem row2207 : Covered 2207 2208 :=
  one (certified_pair (j:=2207) (d:=315) p78039239 p78039869 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p78109813 : Nat.Prime 78109813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (37, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p1777 .nil))))) (by decide +kernel)
private theorem p236699 : Nat.Prime 236699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p53 .nil))))) (by decide +kernel)
private theorem p78110671 : Nat.Prime 78110671 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (236699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p236699 .nil))))) (by decide +kernel)
private theorem row2208 : Covered 2208 2209 :=
  one (certified_pair (j:=2208) (d:=429) p78109813 p78110671 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p9497 : Nat.Prime 9497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p56983 : Nat.Prime 56983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9497, 1)]) (.cons p2 (.cons p3 (.cons p9497 .nil))) (by decide +kernel)
private theorem p78180677 : Nat.Prime 78180677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (56983, 1)]) (.cons p2 (.cons p7 (.cons p56983 .nil))) (by decide +kernel)
private theorem p24851 : Nat.Prime 24851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p78181247 : Nat.Prime 78181247 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (13, 1), (24851, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p24851 .nil)))) (by decide +kernel)
private theorem row2209 : Covered 2209 2210 :=
  one (certified_pair (j:=2209) (d:=285) p78180677 p78181247 (by decide +kernel))
private theorem p27947 : Nat.Prime 27947 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (157, 1)]) (.cons p2 (.cons p89 (.cons p157 .nil))) (by decide +kernel)
private theorem p1565033 : Nat.Prime 1565033 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (27947, 1)]) (.cons p2 (.cons p7 (.cons p27947 .nil))) (by decide +kernel)
private theorem p78251651 : Nat.Prime 78251651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1565033, 1)]) (.cons p2 (.cons p5 (.cons p1565033 .nil))) (by decide +kernel)
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p78251777 : Nat.Prime 78251777 :=
  certified_prime (a:=3) (f:=[(2, 8), (61, 1), (5011, 1)]) (.cons p2 (.cons p61 (.cons p5011 .nil))) (by decide +kernel)
private theorem row2210 : Covered 2210 2211 :=
  one (certified_pair (j:=2210) (d:=63) p78251651 p78251777 (by decide +kernel))
private theorem p88801 : Nat.Prime 88801 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p78322483 : Nat.Prime 78322483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (88801, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p88801 .nil)))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p78322513 : Nat.Prime 78322513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1123, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p1123 (.cons p1453 .nil)))) (by decide +kernel)
private theorem row2211 : Covered 2211 2212 :=
  one (certified_pair (j:=2211) (d:=15) p78322483 p78322513 (by decide +kernel))
private theorem p27799 : Nat.Prime 27799 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (41, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p113 .nil)))) (by decide +kernel)
private theorem p7839319 : Nat.Prime 7839319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (27799, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p27799 .nil)))) (by decide +kernel)
private theorem p78393191 : Nat.Prime 78393191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7839319, 1)]) (.cons p2 (.cons p5 (.cons p7839319 .nil))) (by decide +kernel)
private theorem p1781669 : Nat.Prime 1781669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p197 .nil))))) (by decide +kernel)
private theorem p78393437 : Nat.Prime 78393437 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1781669, 1)]) (.cons p2 (.cons p11 (.cons p1781669 .nil))) (by decide +kernel)
private theorem row2212 : Covered 2212 2213 :=
  one (certified_pair (j:=2212) (d:=123) p78393191 p78393437 (by decide +kernel))
private theorem p78464051 : Nat.Prime 78464051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (37, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p73 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p132541 : Nat.Prime 132541 :=
  certified_prime (a:=23) (f:=[(2, 2), (3, 1), (5, 1), (47, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p78464273 : Nat.Prime 78464273 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (132541, 1)]) (.cons p2 (.cons p37 (.cons p132541 .nil))) (by decide +kernel)
private theorem row2213 : Covered 2213 2214 :=
  one (certified_pair (j:=2213) (d:=111) p78464051 p78464273 (by decide +kernel))
private theorem p46747 : Nat.Prime 46747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1308917 : Nat.Prime 1308917 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (46747, 1)]) (.cons p2 (.cons p7 (.cons p46747 .nil))) (by decide +kernel)
private theorem p78535021 : Nat.Prime 78535021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1308917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1308917 .nil)))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p78535063 : Nat.Prime 78535063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (673, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p673 (.cons p2161 .nil)))) (by decide +kernel)
private theorem row2214 : Covered 2214 2215 :=
  one (certified_pair (j:=2214) (d:=21) p78535021 p78535063 (by decide +kernel))
private theorem p4243 : Nat.Prime 4243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p78605819 : Nat.Prime 78605819 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (157, 1), (4243, 1)]) (.cons p2 (.cons p59 (.cons p157 (.cons p4243 .nil)))) (by decide +kernel)
private theorem p78606089 : Nat.Prime 78606089 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (71, 1), (547, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p71 (.cons p547 .nil))))) (by decide +kernel)
private theorem row2215 : Covered 2215 2216 :=
  one (certified_pair (j:=2215) (d:=135) p78605819 p78606089 (by decide +kernel))
private theorem p90641 : Nat.Prime 90641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p181283 : Nat.Prime 181283 :=
  certified_prime (a:=2) (f:=[(2, 1), (90641, 1)]) (.cons p2 (.cons p90641 .nil)) (by decide +kernel)
private theorem p78676823 : Nat.Prime 78676823 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (181283, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p181283 .nil)))) (by decide +kernel)
private theorem p30307 : Nat.Prime 30307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5051, 1)]) (.cons p2 (.cons p3 (.cons p5051 .nil))) (by decide +kernel)
private theorem p78676973 : Nat.Prime 78676973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (59, 1), (30307, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p30307 .nil)))) (by decide +kernel)
private theorem row2216 : Covered 2216 2217 :=
  one (certified_pair (j:=2216) (d:=75) p78676823 p78676973 (by decide +kernel))
private theorem p8971 : Nat.Prime 8971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p78747439 : Nat.Prime 78747439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1), (8971, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p8971 .nil)))))) (by decide +kernel)
private theorem p78748309 : Nat.Prime 78748309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (31, 1), (43, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p43 (.cons p547 .nil))))) (by decide +kernel)
private theorem row2217 : Covered 2217 2218 :=
  one (certified_pair (j:=2217) (d:=435) p78747439 p78748309 (by decide +kernel))
private theorem p78818801 : Nat.Prime 78818801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (17, 1), (67, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p67 (.cons p173 .nil))))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p59621 : Nat.Prime 59621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p271 .nil)))) (by decide +kernel)
private theorem p78818963 : Nat.Prime 78818963 :=
  certified_prime (a:=2) (f:=[(2, 1), (661, 1), (59621, 1)]) (.cons p2 (.cons p661 (.cons p59621 .nil))) (by decide +kernel)
private theorem row2218 : Covered 2218 2219 :=
  one (certified_pair (j:=2218) (d:=81) p78818801 p78818963 (by decide +kernel))
private theorem p10513 : Nat.Prime 10513 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p78889553 : Nat.Prime 78889553 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (67, 1), (10513, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p10513 .nil)))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p213217 : Nat.Prime 213217 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p78890291 : Nat.Prime 78890291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (213217, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p213217 .nil)))) (by decide +kernel)
private theorem row2219 : Covered 2219 2220 :=
  one (certified_pair (j:=2219) (d:=369) p78889553 p78890291 (by decide +kernel))
private theorem p78960571 : Nat.Prime 78960571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (293, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p293 (.cons p691 .nil)))))) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p78961417 : Nat.Prime 78961417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (43, 1), (4027, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p4027 .nil))))) (by decide +kernel)
private theorem row2220 : Covered 2220 2221 :=
  one (certified_pair (j:=2220) (d:=423) p78960571 p78961417 (by decide +kernel))
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1718083 : Nat.Prime 1718083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 1), (3079, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3079 .nil)))) (by decide +kernel)
private theorem p79031819 : Nat.Prime 79031819 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1718083, 1)]) (.cons p2 (.cons p23 (.cons p1718083 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p4939523 : Nat.Prime 4939523 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (389, 1), (907, 1)]) (.cons p2 (.cons p7 (.cons p389 (.cons p907 .nil)))) (by decide +kernel)
private theorem p9879047 : Nat.Prime 9879047 :=
  certified_prime (a:=5) (f:=[(2, 1), (4939523, 1)]) (.cons p2 (.cons p4939523 .nil)) (by decide +kernel)
private theorem p79032377 : Nat.Prime 79032377 :=
  certified_prime (a:=3) (f:=[(2, 3), (9879047, 1)]) (.cons p2 (.cons p9879047 .nil)) (by decide +kernel)
private theorem row2221 : Covered 2221 2222 :=
  one (certified_pair (j:=2221) (d:=279) p79031819 p79032377 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p79103231 : Nat.Prime 79103231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (43, 1), (71, 1), (2591, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p71 (.cons p2591 .nil))))) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p79103237 : Nat.Prime 79103237 :=
  certified_prime (a:=2) (f:=[(2, 2), (4447, 2)]) (.cons p2 (.cons p4447 .nil)) (by decide +kernel)
private theorem row2222 : Covered 2222 2223 :=
  one (certified_pair (j:=2222) (d:=3) p79103231 p79103237 (by decide +kernel))
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p79174351 : Nat.Prime 79174351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (29, 1), (6067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p6067 .nil))))) (by decide +kernel)
private theorem p9151 : Nat.Prime 9151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p79174453 : Nat.Prime 79174453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (103, 1), (9151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p9151 .nil))))) (by decide +kernel)
private theorem row2223 : Covered 2223 2224 :=
  one (certified_pair (j:=2223) (d:=51) p79174351 p79174453 (by decide +kernel))
private theorem p46451 : Nat.Prime 46451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (929, 1)]) (.cons p2 (.cons p5 (.cons p929 .nil))) (by decide +kernel)
private theorem p79245407 : Nat.Prime 79245407 :=
  certified_prime (a:=5) (f:=[(2, 1), (853, 1), (46451, 1)]) (.cons p2 (.cons p853 (.cons p46451 .nil))) (by decide +kernel)
private theorem p91297 : Nat.Prime 91297 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p79245797 : Nat.Prime 79245797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (91297, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p91297 .nil)))) (by decide +kernel)
private theorem row2224 : Covered 2224 2225 :=
  one (certified_pair (j:=2224) (d:=195) p79245407 p79245797 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p445597 : Nat.Prime 445597 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (71, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p523 .nil)))) (by decide +kernel)
private theorem p79316267 : Nat.Prime 79316267 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (445597, 1)]) (.cons p2 (.cons p89 (.cons p445597 .nil))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p20873 : Nat.Prime 20873 :=
  certified_prime (a:=3) (f:=[(2, 3), (2609, 1)]) (.cons p2 (.cons p2609 .nil)) (by decide +kernel)
private theorem p79317401 : Nat.Prime 79317401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (20873, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p20873 .nil)))) (by decide +kernel)
private theorem row2225 : Covered 2225 2226 :=
  one (certified_pair (j:=2225) (d:=567) p79316267 p79317401 (by decide +kernel))
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p100237 : Nat.Prime 100237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (8353, 1)]) (.cons p2 (.cons p3 (.cons p8353 .nil))) (by decide +kernel)
private theorem p601423 : Nat.Prime 601423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (100237, 1)]) (.cons p2 (.cons p3 (.cons p100237 .nil))) (by decide +kernel)
private theorem p79387837 : Nat.Prime 79387837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (601423, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p601423 .nil)))) (by decide +kernel)
private theorem p79388359 : Nat.Prime 79388359 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (7, 1), (47, 1), (131, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p131 (.cons p307 .nil)))))) (by decide +kernel)
private theorem row2226 : Covered 2226 2227 :=
  one (certified_pair (j:=2226) (d:=261) p79387837 p79388359 (by decide +kernel))
private theorem p794593 : Nat.Prime 794593 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (31, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p89 .nil)))) (by decide +kernel)
private theorem p79459301 : Nat.Prime 79459301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (794593, 1)]) (.cons p2 (.cons p5 (.cons p794593 .nil))) (by decide +kernel)
private theorem p39729743 : Nat.Prime 39729743 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (107, 1), (14281, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p14281 .nil)))) (by decide +kernel)
private theorem p79459487 : Nat.Prime 79459487 :=
  certified_prime (a:=5) (f:=[(2, 1), (39729743, 1)]) (.cons p2 (.cons p39729743 .nil)) (by decide +kernel)
private theorem row2227 : Covered 2227 2228 :=
  one (certified_pair (j:=2227) (d:=93) p79459301 p79459487 (by decide +kernel))
private theorem p109849 : Nat.Prime 109849 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p199 .nil)))) (by decide +kernel)
private theorem p79530677 : Nat.Prime 79530677 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (109849, 1)]) (.cons p2 (.cons p181 (.cons p109849 .nil))) (by decide +kernel)
private theorem p68443 : Nat.Prime 68443 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p61 .nil))))) (by decide +kernel)
private theorem p79530767 : Nat.Prime 79530767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1), (68443, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p68443 .nil)))) (by decide +kernel)
private theorem row2228 : Covered 2228 2229 :=
  one (certified_pair (j:=2228) (d:=45) p79530677 p79530767 (by decide +kernel))
private theorem p32839 : Nat.Prime 32839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p421 .nil)))) (by decide +kernel)
private theorem p79601737 : Nat.Prime 79601737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (101, 1), (32839, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p32839 .nil)))) (by decide +kernel)
private theorem p18199 : Nat.Prime 18199 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p79602427 : Nat.Prime 79602427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 7), (18199, 1)]) (.cons p2 (.cons p3 (.cons p18199 .nil))) (by decide +kernel)
private theorem row2229 : Covered 2229 2230 :=
  one (certified_pair (j:=2229) (d:=345) p79601737 p79602427 (by decide +kernel))
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p79673129 : Nat.Prime 79673129 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 2), (2861, 1)]) (.cons p2 (.cons p59 (.cons p2861 .nil))) (by decide +kernel)
private theorem p12703 : Nat.Prime 12703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p203249 : Nat.Prime 203249 :=
  certified_prime (a:=3) (f:=[(2, 4), (12703, 1)]) (.cons p2 (.cons p12703 .nil)) (by decide +kernel)
private theorem p406499 : Nat.Prime 406499 :=
  certified_prime (a:=2) (f:=[(2, 1), (203249, 1)]) (.cons p2 (.cons p203249 .nil)) (by decide +kernel)
private theorem p5690987 : Nat.Prime 5690987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (406499, 1)]) (.cons p2 (.cons p7 (.cons p406499 .nil))) (by decide +kernel)
private theorem p79673819 : Nat.Prime 79673819 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (5690987, 1)]) (.cons p2 (.cons p7 (.cons p5690987 .nil))) (by decide +kernel)
private theorem row2230 : Covered 2230 2231 :=
  one (certified_pair (j:=2230) (d:=345) p79673129 p79673819 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p13103 : Nat.Prime 13103 :=
  certified_prime (a:=5) (f:=[(2, 1), (6551, 1)]) (.cons p2 (.cons p6551 .nil)) (by decide +kernel)
private theorem p79744859 : Nat.Prime 79744859 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (179, 1), (13103, 1)]) (.cons p2 (.cons p17 (.cons p179 (.cons p13103 .nil)))) (by decide +kernel)
private theorem p35099 : Nat.Prime 35099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p109 .nil)))) (by decide +kernel)
private theorem p9968117 : Nat.Prime 9968117 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (35099, 1)]) (.cons p2 (.cons p71 (.cons p35099 .nil))) (by decide +kernel)
private theorem p79744937 : Nat.Prime 79744937 :=
  certified_prime (a:=3) (f:=[(2, 3), (9968117, 1)]) (.cons p2 (.cons p9968117 .nil)) (by decide +kernel)
private theorem row2231 : Covered 2231 2232 :=
  one (certified_pair (j:=2231) (d:=39) p79744859 p79744937 (by decide +kernel))
private theorem p6651319 : Nat.Prime 6651319 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (17, 1), (61, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p79815829 : Nat.Prime 79815829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6651319, 1)]) (.cons p2 (.cons p3 (.cons p6651319 .nil))) (by decide +kernel)
private theorem p79816879 : Nat.Prime 79816879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (313, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p313 (.cons p457 .nil))))) (by decide +kernel)
private theorem row2232 : Covered 2232 2233 :=
  one (certified_pair (j:=2232) (d:=525) p79815829 p79816879 (by decide +kernel))
private theorem p11959 : Nat.Prime 11959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p1993 .nil))) (by decide +kernel)
private theorem p47837 : Nat.Prime 47837 :=
  certified_prime (a:=2) (f:=[(2, 2), (11959, 1)]) (.cons p2 (.cons p11959 .nil)) (by decide +kernel)
private theorem p79887791 : Nat.Prime 79887791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (167, 1), (47837, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p47837 .nil)))) (by decide +kernel)
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p79887893 : Nat.Prime 79887893 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (691, 1), (4129, 1)]) (.cons p2 (.cons p7 (.cons p691 (.cons p4129 .nil)))) (by decide +kernel)
private theorem row2233 : Covered 2233 2234 :=
  one (certified_pair (j:=2233) (d:=51) p79887791 p79887893 (by decide +kernel))
private theorem p3634513 : Nat.Prime 3634513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (29, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p373 .nil))))) (by decide +kernel)
private theorem p79959287 : Nat.Prime 79959287 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (3634513, 1)]) (.cons p2 (.cons p11 (.cons p3634513 .nil))) (by decide +kernel)
private theorem p27997 : Nat.Prime 27997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p2333 .nil))) (by decide +kernel)
private theorem p19989859 : Nat.Prime 19989859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (27997, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p27997 .nil))))) (by decide +kernel)
private theorem p79959437 : Nat.Prime 79959437 :=
  certified_prime (a:=2) (f:=[(2, 2), (19989859, 1)]) (.cons p2 (.cons p19989859 .nil)) (by decide +kernel)
private theorem row2234 : Covered 2234 2235 :=
  one (certified_pair (j:=2234) (d:=75) p79959287 p79959437 (by decide +kernel))
private theorem p1026037 : Nat.Prime 1026037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (2591, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2591 .nil)))) (by decide +kernel)
private theorem p80030887 : Nat.Prime 80030887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1026037, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1026037 .nil)))) (by decide +kernel)
private theorem p121259 : Nat.Prime 121259 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (3191, 1)]) (.cons p2 (.cons p19 (.cons p3191 .nil))) (by decide +kernel)
private theorem p80030941 : Nat.Prime 80030941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (121259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p121259 .nil))))) (by decide +kernel)
private theorem row2235 : Covered 2235 2236 :=
  one (certified_pair (j:=2235) (d:=27) p80030887 p80030941 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p80102483 : Nat.Prime 80102483 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (601, 1), (647, 1)]) (.cons p2 (.cons p103 (.cons p601 (.cons p647 .nil)))) (by decide +kernel)
private theorem p23071 : Nat.Prime 23071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p769 .nil)))) (by decide +kernel)
private theorem p80102513 : Nat.Prime 80102513 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (31, 1), (23071, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p23071 .nil)))) (by decide +kernel)
private theorem row2236 : Covered 2236 2237 :=
  one (certified_pair (j:=2236) (d:=15) p80102483 p80102513 (by decide +kernel))
private theorem p9613 : Nat.Prime 9613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p57679 : Nat.Prime 57679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9613, 1)]) (.cons p2 (.cons p3 (.cons p9613 .nil))) (by decide +kernel)
private theorem p80173811 : Nat.Prime 80173811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (139, 1), (57679, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p57679 .nil)))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p39769 : Nat.Prime 39769 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p1657 .nil))) (by decide +kernel)
private theorem p715843 : Nat.Prime 715843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (39769, 1)]) (.cons p2 (.cons p3 (.cons p39769 .nil))) (by decide +kernel)
private theorem p80174417 : Nat.Prime 80174417 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (715843, 1)]) (.cons p2 (.cons p7 (.cons p715843 .nil))) (by decide +kernel)
private theorem row2237 : Covered 2237 2238 :=
  one (certified_pair (j:=2237) (d:=303) p80173811 p80174417 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p80245681 : Nat.Prime 80245681 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (257, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p257 (.cons p1301 .nil))))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p461183 : Nat.Prime 461183 :=
  certified_prime (a:=5) (f:=[(2, 1), (293, 1), (787, 1)]) (.cons p2 (.cons p293 (.cons p787 .nil))) (by decide +kernel)
private theorem p80245843 : Nat.Prime 80245843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (461183, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p461183 .nil)))) (by decide +kernel)
private theorem row2238 : Covered 2238 2239 :=
  one (certified_pair (j:=2238) (d:=81) p80245681 p80245843 (by decide +kernel))
private theorem p28603 : Nat.Prime 28603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 .nil)))) (by decide +kernel)
private theorem p1544563 : Nat.Prime 1544563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (28603, 1)]) (.cons p2 (.cons p3 (.cons p28603 .nil))) (by decide +kernel)
private theorem p80317277 : Nat.Prime 80317277 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1544563, 1)]) (.cons p2 (.cons p13 (.cons p1544563 .nil))) (by decide +kernel)
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p80317607 : Nat.Prime 80317607 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (83, 1), (11801, 1)]) (.cons p2 (.cons p41 (.cons p83 (.cons p11801 .nil)))) (by decide +kernel)
private theorem row2239 : Covered 2239 2240 :=
  one (certified_pair (j:=2239) (d:=165) p80317277 p80317607 (by decide +kernel))
private theorem p80388821 : Nat.Prime 80388821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (83, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p83 (.cons p613 .nil))))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p34591 : Nat.Prime 34591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p40194743 : Nat.Prime 40194743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1), (34591, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p34591 .nil)))) (by decide +kernel)
private theorem p80389487 : Nat.Prime 80389487 :=
  certified_prime (a:=5) (f:=[(2, 1), (40194743, 1)]) (.cons p2 (.cons p40194743 .nil)) (by decide +kernel)
private theorem row2240 : Covered 2240 2241 :=
  one (certified_pair (j:=2240) (d:=333) p80388821 p80389487 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1031549 : Nat.Prime 1031549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (19, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p277 .nil)))) (by decide +kernel)
private theorem p80460823 : Nat.Prime 80460823 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (1031549, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1031549 .nil)))) (by decide +kernel)
private theorem p80460973 : Nat.Prime 80460973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (19, 1), (113, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p113 (.cons p347 .nil))))) (by decide +kernel)
private theorem row2241 : Covered 2241 2242 :=
  one (certified_pair (j:=2241) (d:=75) p80460823 p80460973 (by decide +kernel))
private theorem p8053267 : Nat.Prime 8053267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (67, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p67 .nil))))) (by decide +kernel)
private theorem p80532671 : Nat.Prime 80532671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (8053267, 1)]) (.cons p2 (.cons p5 (.cons p8053267 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p80532677 : Nat.Prime 80532677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (641, 2)]) (.cons p2 (.cons p7 (.cons p641 .nil))) (by decide +kernel)
private theorem row2242 : Covered 2242 2243 :=
  one (certified_pair (j:=2242) (d:=3) p80532671 p80532677 (by decide +kernel))
private theorem p20011 : Nat.Prime 20011 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p2121167 : Nat.Prime 2121167 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (20011, 1)]) (.cons p2 (.cons p53 (.cons p20011 .nil))) (by decide +kernel)
private theorem p80604347 : Nat.Prime 80604347 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2121167, 1)]) (.cons p2 (.cons p19 (.cons p2121167 .nil))) (by decide +kernel)
private theorem p592681 : Nat.Prime 592681 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p449 .nil))))) (by decide +kernel)
private theorem p80604617 : Nat.Prime 80604617 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (592681, 1)]) (.cons p2 (.cons p17 (.cons p592681 .nil))) (by decide +kernel)
private theorem row2243 : Covered 2243 2244 :=
  one (certified_pair (j:=2243) (d:=135) p80604347 p80604617 (by decide +kernel))
private theorem p16007 : Nat.Prime 16007 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (151, 1)]) (.cons p2 (.cons p53 (.cons p151 .nil))) (by decide +kernel)
private theorem p96043 : Nat.Prime 96043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (16007, 1)]) (.cons p2 (.cons p3 (.cons p16007 .nil))) (by decide +kernel)
private theorem p80676121 : Nat.Prime 80676121 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (96043, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p96043 .nil))))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p80676523 : Nat.Prime 80676523 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1409, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p1409 (.cons p3181 .nil)))) (by decide +kernel)
private theorem row2244 : Covered 2244 2245 :=
  one (certified_pair (j:=2244) (d:=201) p80676121 p80676523 (by decide +kernel))
private theorem p80748131 : Nat.Prime 80748131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (349, 1), (1361, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p349 (.cons p1361 .nil))))) (by decide +kernel)
private theorem p80748257 : Nat.Prime 80748257 :=
  certified_prime (a:=3) (f:=[(2, 5), (47, 1), (53, 1), (1013, 1)]) (.cons p2 (.cons p47 (.cons p53 (.cons p1013 .nil)))) (by decide +kernel)
private theorem row2245 : Covered 2245 2246 :=
  one (certified_pair (j:=2245) (d:=63) p80748131 p80748257 (by decide +kernel))
private theorem p77711 : Nat.Prime 77711 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (19, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p409 .nil)))) (by decide +kernel)
private theorem p155423 : Nat.Prime 155423 :=
  certified_prime (a:=5) (f:=[(2, 1), (77711, 1)]) (.cons p2 (.cons p77711 .nil)) (by decide +kernel)
private theorem p3108461 : Nat.Prime 3108461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (155423, 1)]) (.cons p2 (.cons p5 (.cons p155423 .nil))) (by decide +kernel)
private theorem p80819987 : Nat.Prime 80819987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (3108461, 1)]) (.cons p2 (.cons p13 (.cons p3108461 .nil))) (by decide +kernel)
private theorem p103087 : Nat.Prime 103087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (23, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p83 .nil)))) (by decide +kernel)
private theorem p80820209 : Nat.Prime 80820209 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 2), (103087, 1)]) (.cons p2 (.cons p7 (.cons p103087 .nil))) (by decide +kernel)
private theorem row2246 : Covered 2246 2247 :=
  one (certified_pair (j:=2246) (d:=111) p80819987 p80820209 (by decide +kernel))
private theorem p80891947 : Nat.Prime 80891947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (347, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p80892121 : Nat.Prime 80892121 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (19, 1), (2087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p2087 .nil)))))) (by decide +kernel)
private theorem row2247 : Covered 2247 2248 :=
  one (certified_pair (j:=2247) (d:=87) p80891947 p80892121 (by decide +kernel))
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p80963963 : Nat.Prime 80963963 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (619, 1), (3847, 1)]) (.cons p2 (.cons p17 (.cons p619 (.cons p3847 .nil)))) (by decide +kernel)
private theorem p2024101 : Nat.Prime 2024101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (13, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p173 .nil))))) (by decide +kernel)
private theorem p80964041 : Nat.Prime 80964041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2024101, 1)]) (.cons p2 (.cons p5 (.cons p2024101 .nil))) (by decide +kernel)
private theorem row2248 : Covered 2248 2249 :=
  one (certified_pair (j:=2248) (d:=39) p80963963 p80964041 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p81035777 : Nat.Prime 81035777 :=
  certified_prime (a:=3) (f:=[(2, 9), (163, 1), (971, 1)]) (.cons p2 (.cons p163 (.cons p971 .nil))) (by decide +kernel)
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p13721 : Nat.Prime 13721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 3)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p81036227 : Nat.Prime 81036227 :=
  certified_prime (a:=2) (f:=[(2, 1), (2953, 1), (13721, 1)]) (.cons p2 (.cons p2953 (.cons p13721 .nil))) (by decide +kernel)
private theorem row2249 : Covered 2249 2250 :=
  one (certified_pair (j:=2249) (d:=225) p81035777 p81036227 (by decide +kernel))
private theorem p81107797 : Nat.Prime 81107797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (61, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p61 (.cons p1439 .nil)))))) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p81108271 : Nat.Prime 81108271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (71, 1), (4231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p4231 .nil))))) (by decide +kernel)
private theorem row2250 : Covered 2250 2251 :=
  one (certified_pair (j:=2250) (d:=237) p81107797 p81108271 (by decide +kernel))
private theorem p12637 : Nat.Prime 12637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p81180089 : Nat.Prime 81180089 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (73, 1), (12637, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p12637 .nil)))) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p81180107 : Nat.Prime 81180107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (59, 1), (3389, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p59 (.cons p3389 .nil))))) (by decide +kernel)
private theorem row2251 : Covered 2251 2252 :=
  one (certified_pair (j:=2251) (d:=9) p81180089 p81180107 (by decide +kernel))
private theorem p142049 : Nat.Prime 142049 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (193, 1)]) (.cons p2 (.cons p23 (.cons p193 .nil))) (by decide +kernel)
private theorem p81252029 : Nat.Prime 81252029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (142049, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p142049 .nil)))) (by decide +kernel)
private theorem p50593 : Nat.Prime 50593 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p81252359 : Nat.Prime 81252359 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (73, 1), (50593, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p50593 .nil)))) (by decide +kernel)
private theorem row2252 : Covered 2252 2253 :=
  one (certified_pair (j:=2252) (d:=165) p81252029 p81252359 (by decide +kernel))
private theorem p4721 : Nat.Prime 4721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p81323947 : Nat.Prime 81323947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (29, 1), (4721, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p4721 .nil))))) (by decide +kernel)
private theorem p78803 : Nat.Prime 78803 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 2), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p81324697 : Nat.Prime 81324697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1), (78803, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p78803 .nil)))) (by decide +kernel)
private theorem row2253 : Covered 2253 2254 :=
  one (certified_pair (j:=2253) (d:=375) p81323947 p81324697 (by decide +kernel))
private theorem p81396461 : Nat.Prime 81396461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (197, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p197 (.cons p283 .nil))))) (by decide +kernel)
private theorem p3699841 : Nat.Prime 3699841 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (5, 1), (41, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p47 .nil))))) (by decide +kernel)
private theorem p81396503 : Nat.Prime 81396503 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (3699841, 1)]) (.cons p2 (.cons p11 (.cons p3699841 .nil))) (by decide +kernel)
private theorem row2254 : Covered 2254 2255 :=
  one (certified_pair (j:=2254) (d:=21) p81396461 p81396503 (by decide +kernel))
private theorem p26711 : Nat.Prime 26711 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p2671 .nil))) (by decide +kernel)
private theorem p81468551 : Nat.Prime 81468551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (61, 1), (26711, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p26711 .nil)))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p20367199 : Nat.Prime 20367199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (599, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p1889 .nil)))) (by decide +kernel)
private theorem p81468797 : Nat.Prime 81468797 :=
  certified_prime (a:=2) (f:=[(2, 2), (20367199, 1)]) (.cons p2 (.cons p20367199 .nil)) (by decide +kernel)
private theorem row2255 : Covered 2255 2256 :=
  one (certified_pair (j:=2255) (d:=123) p81468551 p81468797 (by decide +kernel))
private theorem p411821 : Nat.Prime 411821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p349 .nil)))) (by decide +kernel)
private theorem p81540559 : Nat.Prime 81540559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (411821, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p411821 .nil)))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p81541237 : Nat.Prime 81541237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 2), (2689, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p2689 .nil))))) (by decide +kernel)
private theorem row2256 : Covered 2256 2257 :=
  one (certified_pair (j:=2256) (d:=339) p81540559 p81541237 (by decide +kernel))
private theorem p16193 : Nat.Prime 16193 :=
  certified_prime (a:=5) (f:=[(2, 6), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2914741 : Nat.Prime 2914741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (16193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16193 .nil)))) (by decide +kernel)
private theorem p81612749 : Nat.Prime 81612749 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2914741, 1)]) (.cons p2 (.cons p7 (.cons p2914741 .nil))) (by decide +kernel)
private theorem p21067 : Nat.Prime 21067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p3511 .nil))) (by decide +kernel)
private theorem p81613559 : Nat.Prime 81613559 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (149, 1), (21067, 1)]) (.cons p2 (.cons p13 (.cons p149 (.cons p21067 .nil)))) (by decide +kernel)
private theorem row2257 : Covered 2257 2258 :=
  one (certified_pair (j:=2257) (d:=405) p81612749 p81613559 (by decide +kernel))
private theorem p81685421 : Nat.Prime 81685421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (239, 1), (743, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p239 (.cons p743 .nil))))) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p609593 : Nat.Prime 609593 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (3313, 1)]) (.cons p2 (.cons p23 (.cons p3313 .nil))) (by decide +kernel)
private theorem p81685463 : Nat.Prime 81685463 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (609593, 1)]) (.cons p2 (.cons p67 (.cons p609593 .nil))) (by decide +kernel)
private theorem row2258 : Covered 2258 2259 :=
  one (certified_pair (j:=2258) (d:=21) p81685421 p81685463 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p81757717 : Nat.Prime 81757717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (59, 1), (3121, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 (.cons p3121 .nil))))) (by decide +kernel)
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 :=
  certified_prime (a:=11) (f:=[(2, 1), (3359, 1)]) (.cons p2 (.cons p3359 .nil)) (by decide +kernel)
private theorem p80629 : Nat.Prime 80629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6719, 1)]) (.cons p2 (.cons p3 (.cons p6719 .nil))) (by decide +kernel)
private theorem p81757807 : Nat.Prime 81757807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (80629, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p80629 .nil)))) (by decide +kernel)
private theorem row2259 : Covered 2259 2260 :=
  one (certified_pair (j:=2259) (d:=45) p81757717 p81757807 (by decide +kernel))
private theorem p81829901 : Nat.Prime 81829901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (811, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p811 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p17359 : Nat.Prime 17359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p263 .nil)))) (by decide +kernel)
private theorem p81830327 : Nat.Prime 81830327 :=
  certified_prime (a:=5) (f:=[(2, 1), (2357, 1), (17359, 1)]) (.cons p2 (.cons p2357 (.cons p17359 .nil))) (by decide +kernel)
private theorem row2260 : Covered 2260 2261 :=
  one (certified_pair (j:=2260) (d:=213) p81829901 p81830327 (by decide +kernel))
private theorem p81901793 : Nat.Prime 81901793 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (127, 1), (2879, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p2879 .nil)))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p40951601 : Nat.Prime 40951601 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (37, 1), (2767, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p2767 .nil)))) (by decide +kernel)
private theorem p81903203 : Nat.Prime 81903203 :=
  certified_prime (a:=2) (f:=[(2, 1), (40951601, 1)]) (.cons p2 (.cons p40951601 .nil)) (by decide +kernel)
private theorem row2261 : Covered 2261 2262 :=
  one (certified_pair (j:=2261) (d:=705) p81901793 p81903203 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p81974821 : Nat.Prime 81974821 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (193, 1), (7079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p7079 .nil))))) (by decide +kernel)
private theorem p81975007 : Nat.Prime 81975007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (281, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p281 (.cons p853 .nil))))) (by decide +kernel)
private theorem row2262 : Covered 2262 2263 :=
  one (certified_pair (j:=2262) (d:=93) p81974821 p81975007 (by decide +kernel))
private theorem p7877 : Nat.Prime 7877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p179 .nil))) (by decide +kernel)
private theorem p20511709 : Nat.Prime 20511709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (7877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p7877 .nil))))) (by decide +kernel)
private theorem p82046837 : Nat.Prime 82046837 :=
  certified_prime (a:=2) (f:=[(2, 2), (20511709, 1)]) (.cons p2 (.cons p20511709 .nil)) (by decide +kernel)
private theorem p8429 : Nat.Prime 8429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p82047887 : Nat.Prime 82047887 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (157, 1), (8429, 1)]) (.cons p2 (.cons p31 (.cons p157 (.cons p8429 .nil)))) (by decide +kernel)
private theorem row2263 : Covered 2263 2264 :=
  one (certified_pair (j:=2263) (d:=525) p82046837 p82047887 (by decide +kernel))
private theorem p11867 : Nat.Prime 11867 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (349, 1)]) (.cons p2 (.cons p17 (.cons p349 .nil))) (by decide +kernel)
private theorem p82119641 : Nat.Prime 82119641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (173, 1), (11867, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p11867 .nil)))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p2053001 : Nat.Prime 2053001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (2053, 1)]) (.cons p2 (.cons p5 (.cons p2053 .nil))) (by decide +kernel)
private theorem p41060021 : Nat.Prime 41060021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2053001, 1)]) (.cons p2 (.cons p5 (.cons p2053001 .nil))) (by decide +kernel)
private theorem p82120043 : Nat.Prime 82120043 :=
  certified_prime (a:=2) (f:=[(2, 1), (41060021, 1)]) (.cons p2 (.cons p41060021 .nil)) (by decide +kernel)
private theorem row2264 : Covered 2264 2265 :=
  one (certified_pair (j:=2264) (d:=201) p82119641 p82120043 (by decide +kernel))
private theorem p82192267 : Nat.Prime 82192267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (191, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p191 (.cons p613 .nil))))) (by decide +kernel)
private theorem p82192441 : Nat.Prime 82192441 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (71, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 (.cons p877 .nil)))))) (by decide +kernel)
private theorem row2265 : Covered 2265 2266 :=
  one (certified_pair (j:=2265) (d:=87) p82192267 p82192441 (by decide +kernel))
private theorem p82264757 : Nat.Prime 82264757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (239, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p239 (.cons p647 .nil))))) (by decide +kernel)
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2938037 : Nat.Prime 2938037 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1), (3691, 1)]) (.cons p2 (.cons p199 (.cons p3691 .nil))) (by decide +kernel)
private theorem p41132519 : Nat.Prime 41132519 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2938037, 1)]) (.cons p2 (.cons p7 (.cons p2938037 .nil))) (by decide +kernel)
private theorem p82265039 : Nat.Prime 82265039 :=
  certified_prime (a:=19) (f:=[(2, 1), (41132519, 1)]) (.cons p2 (.cons p41132519 .nil)) (by decide +kernel)
private theorem row2266 : Covered 2266 2267 :=
  one (certified_pair (j:=2266) (d:=141) p82264757 p82265039 (by decide +kernel))
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p82337261 : Nat.Prime 82337261 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (19, 1), (43, 1), (5039, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p5039 .nil))))) (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p82337687 : Nat.Prime 82337687 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (211, 1), (3307, 1)]) (.cons p2 (.cons p59 (.cons p211 (.cons p3307 .nil)))) (by decide +kernel)
private theorem row2267 : Covered 2267 2268 :=
  one (certified_pair (j:=2267) (d:=213) p82337261 p82337687 (by decide +kernel))
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p327023 : Nat.Prime 327023 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (1447, 1)]) (.cons p2 (.cons p113 (.cons p1447 .nil))) (by decide +kernel)
private theorem p654047 : Nat.Prime 654047 :=
  certified_prime (a:=5) (f:=[(2, 1), (327023, 1)]) (.cons p2 (.cons p327023 .nil)) (by decide +kernel)
private theorem p82409923 : Nat.Prime 82409923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (654047, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p654047 .nil)))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p82410241 : Nat.Prime 82410241 :=
  certified_prime (a:=19) (f:=[(2, 8), (3, 1), (5, 1), (11, 1), (1951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1951 .nil))))) (by decide +kernel)
private theorem row2268 : Covered 2268 2269 :=
  one (certified_pair (j:=2268) (d:=159) p82409923 p82410241 (by decide +kernel))
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p70019 : Nat.Prime 70019 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (2693, 1)]) (.cons p2 (.cons p13 (.cons p2693 .nil))) (by decide +kernel)
private theorem p82482383 : Nat.Prime 82482383 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (31, 1), (70019, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p70019 .nil)))) (by decide +kernel)
private theorem p16301 : Nat.Prime 16301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p82483061 : Nat.Prime 82483061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (23, 1), (16301, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p16301 .nil))))) (by decide +kernel)
private theorem row2269 : Covered 2269 2270 :=
  one (certified_pair (j:=2269) (d:=339) p82482383 p82483061 (by decide +kernel))
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p82555229 : Nat.Prime 82555229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (29, 1), (5351, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p5351 .nil))))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p82721 : Nat.Prime 82721 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p82555559 : Nat.Prime 82555559 :=
  certified_prime (a:=7) (f:=[(2, 1), (499, 1), (82721, 1)]) (.cons p2 (.cons p499 (.cons p82721 .nil))) (by decide +kernel)
private theorem row2270 : Covered 2270 2271 :=
  one (certified_pair (j:=2270) (d:=165) p82555229 p82555559 (by decide +kernel))
private theorem p82627957 : Nat.Prime 82627957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (37, 1), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p41 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p82628239 : Nat.Prime 82628239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (71, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p71 (.cons p229 .nil)))))) (by decide +kernel)
private theorem row2271 : Covered 2271 2272 :=
  one (certified_pair (j:=2271) (d:=141) p82627957 p82628239 (by decide +kernel))
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p82700537 : Nat.Prime 82700537 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (83, 1), (2111, 1)]) (.cons p2 (.cons p59 (.cons p83 (.cons p2111 .nil)))) (by decide +kernel)
private theorem p10853 : Nat.Prime 10853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1)]) (.cons p2 (.cons p2713 .nil)) (by decide +kernel)
private theorem p65119 : Nat.Prime 65119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10853, 1)]) (.cons p2 (.cons p3 (.cons p10853 .nil))) (by decide +kernel)
private theorem p82701131 : Nat.Prime 82701131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (65119, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p65119 .nil)))) (by decide +kernel)
private theorem row2272 : Covered 2272 2273 :=
  one (certified_pair (j:=2272) (d:=297) p82700537 p82701131 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p136139 : Nat.Prime 136139 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (1583, 1)]) (.cons p2 (.cons p43 (.cons p1583 .nil))) (by decide +kernel)
private theorem p82772513 : Nat.Prime 82772513 :=
  certified_prime (a:=5) (f:=[(2, 5), (19, 1), (136139, 1)]) (.cons p2 (.cons p19 (.cons p136139 .nil))) (by decide +kernel)
private theorem p689789 : Nat.Prime 689789 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (61, 1), (257, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p257 .nil)))) (by decide +kernel)
private theorem p8277469 : Nat.Prime 8277469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (689789, 1)]) (.cons p2 (.cons p3 (.cons p689789 .nil))) (by decide +kernel)
private theorem p82774691 : Nat.Prime 82774691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (8277469, 1)]) (.cons p2 (.cons p5 (.cons p8277469 .nil))) (by decide +kernel)
private theorem row2273 : Covered 2273 2274 :=
  one (certified_pair (j:=2273) (d:=1089) p82772513 p82774691 (by decide +kernel))
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p179321 : Nat.Prime 179321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (4483, 1)]) (.cons p2 (.cons p5 (.cons p4483 .nil))) (by decide +kernel)
private theorem p82846303 : Nat.Prime 82846303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (179321, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p179321 .nil))))) (by decide +kernel)
private theorem p5021 : Nat.Prime 5021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p251 .nil))) (by decide +kernel)
private theorem p82846501 : Nat.Prime 82846501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (11, 1), (5021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5021 .nil))))) (by decide +kernel)
private theorem row2274 : Covered 2274 2275 :=
  one (certified_pair (j:=2274) (d:=99) p82846303 p82846501 (by decide +kernel))
private theorem p9397 : Nat.Prime 9397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p82919129 : Nat.Prime 82919129 :=
  certified_prime (a:=3) (f:=[(2, 3), (1103, 1), (9397, 1)]) (.cons p2 (.cons p1103 (.cons p9397 .nil))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p82919339 : Nat.Prime 82919339 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (139, 1), (4201, 1)]) (.cons p2 (.cons p71 (.cons p139 (.cons p4201 .nil)))) (by decide +kernel)
private theorem row2275 : Covered 2275 2276 :=
  one (certified_pair (j:=2275) (d:=105) p82919129 p82919339 (by decide +kernel))
private theorem p89431 : Nat.Prime 89431 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p271 .nil))))) (by decide +kernel)
private theorem p82991969 : Nat.Prime 82991969 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (89431, 1)]) (.cons p2 (.cons p29 (.cons p89431 .nil))) (by decide +kernel)
private theorem p147673 : Nat.Prime 147673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p293 .nil)))) (by decide +kernel)
private theorem p82992227 : Nat.Prime 82992227 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1), (147673, 1)]) (.cons p2 (.cons p281 (.cons p147673 .nil))) (by decide +kernel)
private theorem row2276 : Covered 2276 2277 :=
  one (certified_pair (j:=2276) (d:=129) p82991969 p82992227 (by decide +kernel))
private theorem p89897 : Nat.Prime 89897 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (661, 1)]) (.cons p2 (.cons p17 (.cons p661 .nil))) (by decide +kernel)
private theorem p83064829 : Nat.Prime 83064829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (89897, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p89897 .nil))))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p83065159 : Nat.Prime 83065159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (443, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p443 (.cons p947 .nil))))) (by decide +kernel)
private theorem row2277 : Covered 2277 2278 :=
  one (certified_pair (j:=2277) (d:=165) p83064829 p83065159 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p72673 : Nat.Prime 72673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p83137913 : Nat.Prime 83137913 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (72673, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p72673 .nil)))) (by decide +kernel)
private theorem p77699 : Nat.Prime 77699 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (733, 1)]) (.cons p2 (.cons p53 (.cons p733 .nil))) (by decide +kernel)
private theorem p83137931 : Nat.Prime 83137931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (107, 1), (77699, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p77699 .nil)))) (by decide +kernel)
private theorem row2278 : Covered 2278 2279 :=
  one (certified_pair (j:=2278) (d:=9) p83137913 p83137931 (by decide +kernel))
private theorem p320041 : Nat.Prime 320041 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p127 .nil))))) (by decide +kernel)
private theorem p41605331 : Nat.Prime 41605331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (320041, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p320041 .nil)))) (by decide +kernel)
private theorem p83210663 : Nat.Prime 83210663 :=
  certified_prime (a:=5) (f:=[(2, 1), (41605331, 1)]) (.cons p2 (.cons p41605331 .nil)) (by decide +kernel)
private theorem p118873 : Nat.Prime 118873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p83211101 : Nat.Prime 83211101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (118873, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p118873 .nil)))) (by decide +kernel)
private theorem row2279 : Covered 2279 2280 :=
  one (certified_pair (j:=2279) (d:=219) p83210663 p83211101 (by decide +kernel))
private theorem p83283271 : Nat.Prime 83283271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (20873, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p20873 .nil)))))) (by decide +kernel)
private theorem p20353 : Nat.Prime 20353 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p83284477 : Nat.Prime 83284477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1), (20353, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p20353 .nil))))) (by decide +kernel)
private theorem row2280 : Covered 2280 2281 :=
  one (certified_pair (j:=2280) (d:=603) p83283271 p83284477 (by decide +kernel))
private theorem p21517 : Nat.Prime 21517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163 .nil)))) (by decide +kernel)
private theorem p83356859 : Nat.Prime 83356859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (149, 1), (21517, 1)]) (.cons p2 (.cons p13 (.cons p149 (.cons p21517 .nil)))) (by decide +kernel)
private theorem p83356937 : Nat.Prime 83356937 :=
  certified_prime (a:=5) (f:=[(2, 3), (13, 1), (41, 1), (113, 1), (173, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p113 (.cons p173 .nil))))) (by decide +kernel)
private theorem row2281 : Covered 2281 2282 :=
  one (certified_pair (j:=2281) (d:=39) p83356859 p83356937 (by decide +kernel))
private theorem p83429921 : Nat.Prime 83429921 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (163, 1), (457, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p163 (.cons p457 .nil))))) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p304489 : Nat.Prime 304489 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (4229, 1)]) (.cons p2 (.cons p3 (.cons p4229 .nil))) (by decide +kernel)
private theorem p83429987 : Nat.Prime 83429987 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (304489, 1)]) (.cons p2 (.cons p137 (.cons p304489 .nil))) (by decide +kernel)
private theorem row2282 : Covered 2282 2283 :=
  one (certified_pair (j:=2282) (d:=33) p83429921 p83429987 (by decide +kernel))
private theorem p15797 : Nat.Prime 15797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (359, 1)]) (.cons p2 (.cons p11 (.cons p359 .nil))) (by decide +kernel)
private theorem p83502943 : Nat.Prime 83502943 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (881, 1), (15797, 1)]) (.cons p2 (.cons p3 (.cons p881 (.cons p15797 .nil)))) (by decide +kernel)
private theorem p198817 : Nat.Prime 198817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p109 .nil)))) (by decide +kernel)
private theorem p83503141 : Nat.Prime 83503141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (198817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p198817 .nil))))) (by decide +kernel)
private theorem row2283 : Covered 2283 2284 :=
  one (certified_pair (j:=2283) (d:=99) p83502943 p83503141 (by decide +kernel))
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p145603 : Nat.Prime 145603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (8089, 1)]) (.cons p2 (.cons p3 (.cons p8089 .nil))) (by decide +kernel)
private theorem p83576123 : Nat.Prime 83576123 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (145603, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p145603 .nil)))) (by decide +kernel)
private theorem p417881 : Nat.Prime 417881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p337 .nil)))) (by decide +kernel)
private theorem p83576201 : Nat.Prime 83576201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (417881, 1)]) (.cons p2 (.cons p5 (.cons p417881 .nil))) (by decide +kernel)
private theorem row2284 : Covered 2284 2285 :=
  one (certified_pair (j:=2284) (d:=39) p83576123 p83576201 (by decide +kernel))
private theorem p23339 : Nat.Prime 23339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1667, 1)]) (.cons p2 (.cons p7 (.cons p1667 .nil))) (by decide +kernel)
private theorem p46679 : Nat.Prime 46679 :=
  certified_prime (a:=17) (f:=[(2, 1), (23339, 1)]) (.cons p2 (.cons p23339 .nil)) (by decide +kernel)
private theorem p10456097 : Nat.Prime 10456097 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (46679, 1)]) (.cons p2 (.cons p7 (.cons p46679 .nil))) (by decide +kernel)
private theorem p83648777 : Nat.Prime 83648777 :=
  certified_prime (a:=3) (f:=[(2, 3), (10456097, 1)]) (.cons p2 (.cons p10456097 .nil)) (by decide +kernel)
private theorem p72739 : Nat.Prime 72739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (449, 1)]) (.cons p2 (.cons p3 (.cons p449 .nil))) (by decide +kernel)
private theorem p83649851 : Nat.Prime 83649851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (23, 1), (72739, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p72739 .nil)))) (by decide +kernel)
private theorem row2285 : Covered 2285 2286 :=
  one (certified_pair (j:=2285) (d:=537) p83648777 p83649851 (by decide +kernel))
private theorem p6976873 : Nat.Prime 6976873 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (109, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p127 .nil))))) (by decide +kernel)
private theorem p83722477 : Nat.Prime 83722477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6976873, 1)]) (.cons p2 (.cons p3 (.cons p6976873 .nil))) (by decide +kernel)
private theorem p8291 : Nat.Prime 8291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p83722519 : Nat.Prime 83722519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (17, 1), (8291, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p8291 .nil))))) (by decide +kernel)
private theorem row2286 : Covered 2286 2287 :=
  one (certified_pair (j:=2286) (d:=21) p83722477 p83722519 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p189583 : Nat.Prime 189583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p83795687 : Nat.Prime 83795687 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (189583, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p189583 .nil)))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p29927 : Nat.Prime 29927 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1151, 1)]) (.cons p2 (.cons p13 (.cons p1151 .nil))) (by decide +kernel)
private theorem p598541 : Nat.Prime 598541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (29927, 1)]) (.cons p2 (.cons p5 (.cons p29927 .nil))) (by decide +kernel)
private theorem p83795741 : Nat.Prime 83795741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (598541, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p598541 .nil)))) (by decide +kernel)
private theorem row2287 : Covered 2287 2288 :=
  one (certified_pair (j:=2287) (d:=27) p83795687 p83795741 (by decide +kernel))
private theorem p10273 : Nat.Prime 10273 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p83868773 : Nat.Prime 83868773 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (157, 1), (10273, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p10273 .nil)))) (by decide +kernel)
private theorem p83869151 : Nat.Prime 83869151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (47, 1), (89, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p89 (.cons p401 .nil))))) (by decide +kernel)
private theorem row2288 : Covered 2288 2289 :=
  one (certified_pair (j:=2288) (d:=189) p83868773 p83869151 (by decide +kernel))
private theorem p388621 : Nat.Prime 388621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p127 .nil))))) (by decide +kernel)
private theorem p83942137 : Nat.Prime 83942137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (388621, 1)]) (.cons p2 (.cons p3 (.cons p388621 .nil))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p31159 : Nat.Prime 31159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p83942347 : Nat.Prime 83942347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (449, 1), (31159, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p31159 .nil)))) (by decide +kernel)
private theorem row2289 : Covered 2289 2290 :=
  one (certified_pair (j:=2289) (d:=105) p83942137 p83942347 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p105019 : Nat.Prime 105019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p761 .nil)))) (by decide +kernel)
private theorem p1050191 : Nat.Prime 1050191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (105019, 1)]) (.cons p2 (.cons p5 (.cons p105019 .nil))) (by decide +kernel)
private theorem p21003821 : Nat.Prime 21003821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (1050191, 1)]) (.cons p2 (.cons p5 (.cons p1050191 .nil))) (by decide +kernel)
private theorem p42007643 : Nat.Prime 42007643 :=
  certified_prime (a:=2) (f:=[(2, 1), (21003821, 1)]) (.cons p2 (.cons p21003821 .nil)) (by decide +kernel)
private theorem p84015287 : Nat.Prime 84015287 :=
  certified_prime (a:=5) (f:=[(2, 1), (42007643, 1)]) (.cons p2 (.cons p42007643 .nil)) (by decide +kernel)
private theorem p84015821 : Nat.Prime 84015821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (439, 1), (1367, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p439 (.cons p1367 .nil))))) (by decide +kernel)
private theorem row2290 : Covered 2290 2291 :=
  one (certified_pair (j:=2290) (d:=267) p84015287 p84015821 (by decide +kernel))
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p42044441 : Nat.Prime 42044441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (151, 1), (6961, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p6961 .nil)))) (by decide +kernel)
private theorem p84088883 : Nat.Prime 84088883 :=
  certified_prime (a:=2) (f:=[(2, 1), (42044441, 1)]) (.cons p2 (.cons p42044441 .nil)) (by decide +kernel)
private theorem p54181 : Nat.Prime 54181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p84088913 : Nat.Prime 84088913 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1), (54181, 1)]) (.cons p2 (.cons p97 (.cons p54181 .nil))) (by decide +kernel)
private theorem row2291 : Covered 2291 2292 :=
  one (certified_pair (j:=2291) (d:=15) p84088883 p84088913 (by decide +kernel))
private theorem p84162139 : Nat.Prime 84162139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (73, 1), (89, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p89 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p84162409 : Nat.Prime 84162409 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (11, 1), (29, 1), (10993, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p10993 .nil))))) (by decide +kernel)
private theorem row2292 : Covered 2292 2293 :=
  one (certified_pair (j:=2292) (d:=135) p84162139 p84162409 (by decide +kernel))
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p84235397 : Nat.Prime 84235397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (743, 1), (4049, 1)]) (.cons p2 (.cons p7 (.cons p743 (.cons p4049 .nil)))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p220513 : Nat.Prime 220513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (2297, 1)]) (.cons p2 (.cons p3 (.cons p2297 .nil))) (by decide +kernel)
private theorem p84235967 : Nat.Prime 84235967 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1), (220513, 1)]) (.cons p2 (.cons p191 (.cons p220513 .nil))) (by decide +kernel)
private theorem row2293 : Covered 2293 2294 :=
  one (certified_pair (j:=2293) (d:=285) p84235397 p84235967 (by decide +kernel))
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p514079 : Nat.Prime 514079 :=
  certified_prime (a:=11) (f:=[(2, 1), (37, 1), (6947, 1)]) (.cons p2 (.cons p37 (.cons p6947 .nil))) (by decide +kernel)
private theorem p84308957 : Nat.Prime 84308957 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (514079, 1)]) (.cons p2 (.cons p41 (.cons p514079 .nil))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p26833 : Nat.Prime 26833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p84309287 : Nat.Prime 84309287 :=
  certified_prime (a:=5) (f:=[(2, 1), (1571, 1), (26833, 1)]) (.cons p2 (.cons p1571 (.cons p26833 .nil))) (by decide +kernel)
private theorem row2294 : Covered 2294 2295 :=
  one (certified_pair (j:=2294) (d:=165) p84308957 p84309287 (by decide +kernel))
private theorem p1171969 : Nat.Prime 1171969 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p84381769 : Nat.Prime 84381769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (1171969, 1)]) (.cons p2 (.cons p3 (.cons p1171969 .nil))) (by decide +kernel)
private theorem p84383419 : Nat.Prime 84383419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (157, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p157 (.cons p191 .nil)))))) (by decide +kernel)
private theorem row2295 : Covered 2295 2296 :=
  one (certified_pair (j:=2295) (d:=825) p84381769 p84383419 (by decide +kernel))
private theorem p84455909 : Nat.Prime 84455909 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 2), (167, 1), (239, 1)]) (.cons p2 (.cons p23 (.cons p167 (.cons p239 .nil)))) (by decide +kernel)
private theorem p31991 : Nat.Prime 31991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (457, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p457 .nil)))) (by decide +kernel)
private theorem p1919461 : Nat.Prime 1919461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31991 .nil)))) (by decide +kernel)
private theorem p42228143 : Nat.Prime 42228143 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1919461, 1)]) (.cons p2 (.cons p11 (.cons p1919461 .nil))) (by decide +kernel)
private theorem p84456287 : Nat.Prime 84456287 :=
  certified_prime (a:=5) (f:=[(2, 1), (42228143, 1)]) (.cons p2 (.cons p42228143 .nil)) (by decide +kernel)
private theorem row2296 : Covered 2296 2297 :=
  one (certified_pair (j:=2296) (d:=189) p84455909 p84456287 (by decide +kernel))
private theorem p315407 : Nat.Prime 315407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (1733, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1733 .nil)))) (by decide +kernel)
private theorem p42264539 : Nat.Prime 42264539 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (315407, 1)]) (.cons p2 (.cons p67 (.cons p315407 .nil))) (by decide +kernel)
private theorem p84529079 : Nat.Prime 84529079 :=
  certified_prime (a:=13) (f:=[(2, 1), (42264539, 1)]) (.cons p2 (.cons p42264539 .nil)) (by decide +kernel)
private theorem p84530189 : Nat.Prime 84530189 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (83, 1), (881, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p881 .nil)))) (by decide +kernel)
private theorem row2297 : Covered 2297 2298 :=
  one (certified_pair (j:=2297) (d:=555) p84529079 p84530189 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p84603187 : Nat.Prime 84603187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (151, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p151 (.cons p1831 .nil))))) (by decide +kernel)
private theorem p56857 : Nat.Prime 56857 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p103 .nil)))) (by decide +kernel)
private theorem p84603217 : Nat.Prime 84603217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (31, 1), (56857, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p56857 .nil)))) (by decide +kernel)
private theorem row2298 : Covered 2298 2299 :=
  one (certified_pair (j:=2298) (d:=15) p84603187 p84603217 (by decide +kernel))
private theorem p1032643 : Nat.Prime 1032643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p84676727 : Nat.Prime 84676727 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (1032643, 1)]) (.cons p2 (.cons p41 (.cons p1032643 .nil))) (by decide +kernel)
private theorem p21169219 : Nat.Prime 21169219 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (71, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p71 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p84676877 : Nat.Prime 84676877 :=
  certified_prime (a:=2) (f:=[(2, 2), (21169219, 1)]) (.cons p2 (.cons p21169219 .nil)) (by decide +kernel)
private theorem row2299 : Covered 2299 2300 :=
  one (certified_pair (j:=2299) (d:=75) p84676727 p84676877 (by decide +kernel))
private theorem p84750359 : Nat.Prime 84750359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (353, 1), (1559, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p353 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p124633 : Nat.Prime 124633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p1246331 : Nat.Prime 1246331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (124633, 1)]) (.cons p2 (.cons p5 (.cons p124633 .nil))) (by decide +kernel)
private theorem p84750509 : Nat.Prime 84750509 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (1246331, 1)]) (.cons p2 (.cons p17 (.cons p1246331 .nil))) (by decide +kernel)
private theorem row2300 : Covered 2300 2301 :=
  one (certified_pair (j:=2300) (d:=75) p84750359 p84750509 (by decide +kernel))
private theorem p117811 : Nat.Prime 117811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p7068661 : Nat.Prime 7068661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (117811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p117811 .nil)))) (by decide +kernel)
private theorem p84823933 : Nat.Prime 84823933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7068661, 1)]) (.cons p2 (.cons p3 (.cons p7068661 .nil))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p84824263 : Nat.Prime 84824263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1283, 1), (3673, 1)]) (.cons p2 (.cons p3 (.cons p1283 (.cons p3673 .nil)))) (by decide +kernel)
private theorem row2301 : Covered 2301 2302 :=
  one (certified_pair (j:=2301) (d:=165) p84823933 p84824263 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p56149 : Nat.Prime 56149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (4679, 1)]) (.cons p2 (.cons p3 (.cons p4679 .nil))) (by decide +kernel)
private theorem p3032047 : Nat.Prime 3032047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (56149, 1)]) (.cons p2 (.cons p3 (.cons p56149 .nil))) (by decide +kernel)
private theorem p84897317 : Nat.Prime 84897317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3032047, 1)]) (.cons p2 (.cons p7 (.cons p3032047 .nil))) (by decide +kernel)
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p84898271 : Nat.Prime 84898271 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (73, 1), (6121, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p73 (.cons p6121 .nil))))) (by decide +kernel)
private theorem row2302 : Covered 2302 2303 :=
  one (certified_pair (j:=2302) (d:=477) p84897317 p84898271 (by decide +kernel))
private theorem p86353 : Nat.Prime 86353 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 .nil)))) (by decide +kernel)
private theorem p21242839 : Nat.Prime 21242839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (86353, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p86353 .nil)))) (by decide +kernel)
private theorem p84971357 : Nat.Prime 84971357 :=
  certified_prime (a:=2) (f:=[(2, 2), (21242839, 1)]) (.cons p2 (.cons p21242839 .nil)) (by decide +kernel)
private theorem p34939 : Nat.Prime 34939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p2236097 : Nat.Prime 2236097 :=
  certified_prime (a:=3) (f:=[(2, 6), (34939, 1)]) (.cons p2 (.cons p34939 .nil)) (by decide +kernel)
private theorem p84971687 : Nat.Prime 84971687 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (2236097, 1)]) (.cons p2 (.cons p19 (.cons p2236097 .nil))) (by decide +kernel)
private theorem row2303 : Covered 2303 2304 :=
  one (certified_pair (j:=2303) (d:=165) p84971357 p84971687 (by decide +kernel))
private theorem p85044571 : Nat.Prime 85044571 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1), (23, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p23 (.cons p499 .nil))))))) (by decide +kernel)
private theorem p3543583 : Nat.Prime 3543583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (17, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p709 .nil))))) (by decide +kernel)
private theorem p85045993 : Nat.Prime 85045993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3543583, 1)]) (.cons p2 (.cons p3 (.cons p3543583 .nil))) (by decide +kernel)
private theorem row2304 : Covered 2304 2305 :=
  one (certified_pair (j:=2304) (d:=711) p85044571 p85045993 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p16703 : Nat.Prime 16703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1193, 1)]) (.cons p2 (.cons p7 (.cons p1193 .nil))) (by decide +kernel)
private theorem p85118489 : Nat.Prime 85118489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (13, 1), (16703, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p16703 .nil)))) (by decide +kernel)
private theorem p172307 : Nat.Prime 172307 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (853, 1)]) (.cons p2 (.cons p101 (.cons p853 .nil))) (by decide +kernel)
private theorem p85119659 : Nat.Prime 85119659 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (172307, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p172307 .nil)))) (by decide +kernel)
private theorem row2305 : Covered 2305 2306 :=
  one (certified_pair (j:=2305) (d:=585) p85118489 p85119659 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p85192859 : Nat.Prime 85192859 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (487, 1), (1861, 1)]) (.cons p2 (.cons p47 (.cons p487 (.cons p1861 .nil)))) (by decide +kernel)
private theorem p119653 : Nat.Prime 119653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p85192937 : Nat.Prime 85192937 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (119653, 1)]) (.cons p2 (.cons p89 (.cons p119653 .nil))) (by decide +kernel)
private theorem row2306 : Covered 2306 2307 :=
  one (certified_pair (j:=2306) (d:=39) p85192859 p85192937 (by decide +kernel))
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p142111 : Nat.Prime 142111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p14211101 : Nat.Prime 14211101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (142111, 1)]) (.cons p2 (.cons p5 (.cons p142111 .nil))) (by decide +kernel)
private theorem p85266607 : Nat.Prime 85266607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14211101, 1)]) (.cons p2 (.cons p3 (.cons p14211101 .nil))) (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p85266901 : Nat.Prime 85266901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (17, 1), (5573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p5573 .nil))))) (by decide +kernel)
private theorem row2307 : Covered 2307 2308 :=
  one (certified_pair (j:=2307) (d:=147) p85266607 p85266901 (by decide +kernel))
private theorem p80207 : Nat.Prime 80207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p337 .nil)))) (by decide +kernel)
private theorem p1122899 : Nat.Prime 1122899 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (80207, 1)]) (.cons p2 (.cons p7 (.cons p80207 .nil))) (by decide +kernel)
private theorem p2245799 : Nat.Prime 2245799 :=
  certified_prime (a:=17) (f:=[(2, 1), (1122899, 1)]) (.cons p2 (.cons p1122899 .nil)) (by decide +kernel)
private theorem p85340363 : Nat.Prime 85340363 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2245799, 1)]) (.cons p2 (.cons p19 (.cons p2245799 .nil))) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p304789 : Nat.Prime 304789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (2309, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2309 .nil)))) (by decide +kernel)
private theorem p85340921 : Nat.Prime 85340921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (304789, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p304789 .nil)))) (by decide +kernel)
private theorem row2308 : Covered 2308 2309 :=
  one (certified_pair (j:=2308) (d:=279) p85340363 p85340921 (by decide +kernel))
private theorem p262007 : Nat.Prime 262007 :=
  certified_prime (a:=5) (f:=[(2, 1), (269, 1), (487, 1)]) (.cons p2 (.cons p269 (.cons p487 .nil))) (by decide +kernel)
private theorem p85414283 : Nat.Prime 85414283 :=
  certified_prime (a:=2) (f:=[(2, 1), (163, 1), (262007, 1)]) (.cons p2 (.cons p163 (.cons p262007 .nil))) (by decide +kernel)
private theorem p43579 : Nat.Prime 43579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p85414841 : Nat.Prime 85414841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (43579, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43579 .nil)))) (by decide +kernel)
private theorem row2309 : Covered 2309 2310 :=
  one (certified_pair (j:=2309) (d:=279) p85414283 p85414841 (by decide +kernel))
private theorem p9343 : Nat.Prime 9343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p85488451 : Nat.Prime 85488451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (61, 1), (9343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p9343 .nil))))) (by decide +kernel)
private theorem p85488577 : Nat.Prime 85488577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (31, 1), (53, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 (.cons p271 .nil))))) (by decide +kernel)
private theorem row2310 : Covered 2310 2311 :=
  one (certified_pair (j:=2310) (d:=63) p85488451 p85488577 (by decide +kernel))
private theorem p85561907 : Nat.Prime 85561907 :=
  certified_prime (a:=2) (f:=[(2, 1), (269, 1), (359, 1), (443, 1)]) (.cons p2 (.cons p269 (.cons p359 (.cons p443 .nil)))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p411361 : Nat.Prime 411361 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p857 .nil)))) (by decide +kernel)
private theorem p85563089 : Nat.Prime 85563089 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (411361, 1)]) (.cons p2 (.cons p13 (.cons p411361 .nil))) (by decide +kernel)
private theorem row2311 : Covered 2311 2312 :=
  one (certified_pair (j:=2311) (d:=591) p85561907 p85563089 (by decide +kernel))
private theorem p85636319 : Nat.Prime 85636319 :=
  certified_prime (a:=13) (f:=[(2, 1), (67, 1), (641, 1), (997, 1)]) (.cons p2 (.cons p67 (.cons p641 (.cons p997 .nil)))) (by decide +kernel)
private theorem p892049 : Nat.Prime 892049 :=
  certified_prime (a:=3) (f:=[(2, 4), (127, 1), (439, 1)]) (.cons p2 (.cons p127 (.cons p439 .nil))) (by decide +kernel)
private theorem p21409177 : Nat.Prime 21409177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (892049, 1)]) (.cons p2 (.cons p3 (.cons p892049 .nil))) (by decide +kernel)
private theorem p85636709 : Nat.Prime 85636709 :=
  certified_prime (a:=2) (f:=[(2, 2), (21409177, 1)]) (.cons p2 (.cons p21409177 .nil)) (by decide +kernel)
private theorem row2312 : Covered 2312 2313 :=
  one (certified_pair (j:=2312) (d:=195) p85636319 p85636709 (by decide +kernel))
private theorem p151969 : Nat.Prime 151969 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p1583 .nil))) (by decide +kernel)
private theorem p85710517 : Nat.Prime 85710517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (47, 1), (151969, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p151969 .nil)))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p14285101 : Nat.Prime 14285101 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (17, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p2801 .nil))))) (by decide +kernel)
private theorem p85710607 : Nat.Prime 85710607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14285101, 1)]) (.cons p2 (.cons p3 (.cons p14285101 .nil))) (by decide +kernel)
private theorem row2313 : Covered 2313 2314 :=
  one (certified_pair (j:=2313) (d:=45) p85710517 p85710607 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p38993 : Nat.Prime 38993 :=
  certified_prime (a:=3) (f:=[(2, 4), (2437, 1)]) (.cons p2 (.cons p2437 .nil)) (by decide +kernel)
private theorem p42892301 : Nat.Prime 42892301 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (38993, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p38993 .nil)))) (by decide +kernel)
private theorem p85784603 : Nat.Prime 85784603 :=
  certified_prime (a:=2) (f:=[(2, 1), (42892301, 1)]) (.cons p2 (.cons p42892301 .nil)) (by decide +kernel)
private theorem p2144617 : Nat.Prime 2144617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (193, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p463 .nil)))) (by decide +kernel)
private theorem p85784681 : Nat.Prime 85784681 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (2144617, 1)]) (.cons p2 (.cons p5 (.cons p2144617 .nil))) (by decide +kernel)
private theorem row2314 : Covered 2314 2315 :=
  one (certified_pair (j:=2314) (d:=39) p85784603 p85784681 (by decide +kernel))
private theorem p12671 : Nat.Prime 12671 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p85858697 : Nat.Prime 85858697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 2), (12671, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p12671 .nil)))) (by decide +kernel)
private theorem p71549 : Nat.Prime 71549 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (577, 1)]) (.cons p2 (.cons p31 (.cons p577 .nil))) (by decide +kernel)
private theorem p8585881 : Nat.Prime 8585881 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (71549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71549 .nil)))) (by decide +kernel)
private theorem p85858811 : Nat.Prime 85858811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (8585881, 1)]) (.cons p2 (.cons p5 (.cons p8585881 .nil))) (by decide +kernel)
private theorem row2315 : Covered 2315 2316 :=
  one (certified_pair (j:=2315) (d:=57) p85858697 p85858811 (by decide +kernel))
private theorem p20431 : Nat.Prime 20431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p85932787 : Nat.Prime 85932787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (701, 1), (20431, 1)]) (.cons p2 (.cons p3 (.cons p701 (.cons p20431 .nil)))) (by decide +kernel)
private theorem p85933009 : Nat.Prime 85933009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (7, 1), (157, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p157 (.cons p181 .nil))))) (by decide +kernel)
private theorem row2316 : Covered 2316 2317 :=
  one (certified_pair (j:=2316) (d:=111) p85932787 p85933009 (by decide +kernel))
private theorem p86007041 : Nat.Prime 86007041 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (7, 1), (29, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p331 .nil))))) (by decide +kernel)
private theorem p167329 : Nat.Prime 167329 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p86007107 : Nat.Prime 86007107 :=
  certified_prime (a:=2) (f:=[(2, 1), (257, 1), (167329, 1)]) (.cons p2 (.cons p257 (.cons p167329 .nil))) (by decide +kernel)
private theorem row2317 : Covered 2317 2318 :=
  one (certified_pair (j:=2317) (d:=33) p86007041 p86007107 (by decide +kernel))
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p12659 : Nat.Prime 12659 :=
  certified_prime (a:=2) (f:=[(2, 1), (6329, 1)]) (.cons p2 (.cons p6329 .nil)) (by decide +kernel)
private theorem p86081201 : Nat.Prime 86081201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (17, 1), (12659, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p12659 .nil)))) (by decide +kernel)
private theorem p17837 : Nat.Prime 17837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p86081363 : Nat.Prime 86081363 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (127, 1), (17837, 1)]) (.cons p2 (.cons p19 (.cons p127 (.cons p17837 .nil)))) (by decide +kernel)
private theorem row2318 : Covered 2318 2319 :=
  one (certified_pair (j:=2318) (d:=81) p86081201 p86081363 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p86155207 : Nat.Prime 86155207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (97, 1), (179, 1), (827, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p179 (.cons p827 .nil))))) (by decide +kernel)
private theorem p8243 : Nat.Prime 8243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p86155837 : Nat.Prime 86155837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (67, 1), (8243, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p8243 .nil))))) (by decide +kernel)
private theorem row2319 : Covered 2319 2320 :=
  one (certified_pair (j:=2319) (d:=315) p86155207 p86155837 (by decide +kernel))
private theorem p489941 : Nat.Prime 489941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p131 .nil))))) (by decide +kernel)
private theorem p86229617 : Nat.Prime 86229617 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (489941, 1)]) (.cons p2 (.cons p11 (.cons p489941 .nil))) (by decide +kernel)
private theorem p52579 : Nat.Prime 52579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p127 .nil)))) (by decide +kernel)
private theorem p210317 : Nat.Prime 210317 :=
  certified_prime (a:=2) (f:=[(2, 2), (52579, 1)]) (.cons p2 (.cons p52579 .nil)) (by decide +kernel)
private theorem p86229971 : Nat.Prime 86229971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (210317, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p210317 .nil)))) (by decide +kernel)
private theorem row2320 : Covered 2320 2321 :=
  one (certified_pair (j:=2320) (d:=177) p86229617 p86229971 (by decide +kernel))
private theorem p86477 : Nat.Prime 86477 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1663, 1)]) (.cons p2 (.cons p13 (.cons p1663 .nil))) (by decide +kernel)
private theorem p86304047 : Nat.Prime 86304047 :=
  certified_prime (a:=5) (f:=[(2, 1), (499, 1), (86477, 1)]) (.cons p2 (.cons p499 (.cons p86477 .nil))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p3082291 : Nat.Prime 3082291 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (127, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p809 .nil))))) (by decide +kernel)
private theorem p86304149 : Nat.Prime 86304149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3082291, 1)]) (.cons p2 (.cons p7 (.cons p3082291 .nil))) (by decide +kernel)
private theorem row2321 : Covered 2321 2322 :=
  one (certified_pair (j:=2321) (d:=51) p86304047 p86304149 (by decide +kernel))
private theorem p86378029 : Nat.Prime 86378029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (19, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p31 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p86378839 : Nat.Prime 86378839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (281, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p281 (.cons p563 .nil)))))) (by decide +kernel)
private theorem row2322 : Covered 2322 2323 :=
  one (certified_pair (j:=2322) (d:=405) p86378029 p86378839 (by decide +kernel))
private theorem p78167 : Nat.Prime 78167 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (17, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p86452703 : Nat.Prime 86452703 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (79, 1), (78167, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p78167 .nil)))) (by decide +kernel)
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p86452901 : Nat.Prime 86452901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (677, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p677 (.cons p1277 .nil)))) (by decide +kernel)
private theorem row2323 : Covered 2323 2324 :=
  one (certified_pair (j:=2323) (d:=99) p86452703 p86452901 (by decide +kernel))
private theorem p6779 : Nat.Prime 6779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3389, 1)]) (.cons p2 (.cons p3389 .nil)) (by decide +kernel)
private theorem p86527157 : Nat.Prime 86527157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3191, 1), (6779, 1)]) (.cons p2 (.cons p3191 (.cons p6779 .nil))) (by decide +kernel)
private theorem p86527247 : Nat.Prime 86527247 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (163, 1), (1201, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p163 (.cons p1201 .nil))))) (by decide +kernel)
private theorem row2324 : Covered 2324 2325 :=
  one (certified_pair (j:=2324) (d:=45) p86527157 p86527247 (by decide +kernel))
private theorem p158611 : Nat.Prime 158611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p311 .nil))))) (by decide +kernel)
private theorem p86601607 : Nat.Prime 86601607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (158611, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p158611 .nil))))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p86601661 : Nat.Prime 86601661 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (409, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p409 (.cons p3529 .nil))))) (by decide +kernel)
private theorem row2325 : Covered 2325 2326 :=
  one (certified_pair (j:=2325) (d:=27) p86601607 p86601661 (by decide +kernel))
private theorem p10321 : Nat.Prime 10321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p86675759 : Nat.Prime 86675759 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (17, 1), (19, 1), (10321, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p19 (.cons p10321 .nil))))) (by decide +kernel)
private theorem p86676437 : Nat.Prime 86676437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (347, 1), (811, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p347 (.cons p811 .nil))))) (by decide +kernel)
private theorem row2326 : Covered 2326 2327 :=
  one (certified_pair (j:=2326) (d:=339) p86675759 p86676437 (by decide +kernel))
private theorem p86750291 : Nat.Prime 86750291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (191, 1), (4129, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p191 (.cons p4129 .nil))))) (by decide +kernel)
private theorem p174901 : Nat.Prime 174901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p86750897 : Nat.Prime 86750897 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (174901, 1)]) (.cons p2 (.cons p31 (.cons p174901 .nil))) (by decide +kernel)
private theorem row2327 : Covered 2327 2328 :=
  one (certified_pair (j:=2327) (d:=303) p86750291 p86750897 (by decide +kernel))
private theorem p249497 : Nat.Prime 249497 :=
  certified_prime (a:=5) (f:=[(2, 3), (13, 1), (2399, 1)]) (.cons p2 (.cons p13 (.cons p2399 .nil))) (by decide +kernel)
private theorem p86824957 : Nat.Prime 86824957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (249497, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p249497 .nil)))) (by decide +kernel)
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p4823627 : Nat.Prime 4823627 :=
  certified_prime (a:=2) (f:=[(2, 1), (601, 1), (4013, 1)]) (.cons p2 (.cons p601 (.cons p4013 .nil))) (by decide +kernel)
private theorem p86825287 : Nat.Prime 86825287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4823627, 1)]) (.cons p2 (.cons p3 (.cons p4823627 .nil))) (by decide +kernel)
private theorem row2328 : Covered 2328 2329 :=
  one (certified_pair (j:=2328) (d:=165) p86824957 p86825287 (by decide +kernel))
private theorem p13763 : Nat.Prime 13763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (983, 1)]) (.cons p2 (.cons p7 (.cons p983 .nil))) (by decide +kernel)
private theorem p86899583 : Nat.Prime 86899583 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (41, 1), (13763, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 (.cons p13763 .nil))))) (by decide +kernel)
private theorem p86899781 : Nat.Prime 86899781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (149, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p149 (.cons p241 .nil))))) (by decide +kernel)
private theorem row2329 : Covered 2329 2330 :=
  one (certified_pair (j:=2329) (d:=99) p86899583 p86899781 (by decide +kernel))
private theorem p10871771 : Nat.Prime 10871771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 2), (919, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p919 .nil))))) (by decide +kernel)
private theorem p86974169 : Nat.Prime 86974169 :=
  certified_prime (a:=3) (f:=[(2, 3), (10871771, 1)]) (.cons p2 (.cons p10871771 .nil)) (by decide +kernel)
private theorem p13907 : Nat.Prime 13907 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (409, 1)]) (.cons p2 (.cons p17 (.cons p409 .nil))) (by decide +kernel)
private theorem p86974379 : Nat.Prime 86974379 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (59, 1), (13907, 1)]) (.cons p2 (.cons p53 (.cons p59 (.cons p13907 .nil)))) (by decide +kernel)
private theorem row2330 : Covered 2330 2331 :=
  one (certified_pair (j:=2330) (d:=105) p86974169 p86974379 (by decide +kernel))
private theorem p7254073 : Nat.Prime 7254073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (37, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p389 .nil))))) (by decide +kernel)
private theorem p87048877 : Nat.Prime 87048877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7254073, 1)]) (.cons p2 (.cons p3 (.cons p7254073 .nil))) (by decide +kernel)
private theorem p87048919 : Nat.Prime 87048919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1), (19, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p857 .nil))))) (by decide +kernel)
private theorem row2331 : Covered 2331 2332 :=
  one (certified_pair (j:=2331) (d:=21) p87048877 p87048919 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p87123479 : Nat.Prime 87123479 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (929, 1), (3607, 1)]) (.cons p2 (.cons p13 (.cons p929 (.cons p3607 .nil)))) (by decide +kernel)
private theorem p21780907 : Nat.Prime 21780907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (503, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p503 (.cons p1031 .nil))))) (by decide +kernel)
private theorem p87123629 : Nat.Prime 87123629 :=
  certified_prime (a:=2) (f:=[(2, 2), (21780907, 1)]) (.cons p2 (.cons p21780907 .nil)) (by decide +kernel)
private theorem row2332 : Covered 2332 2333 :=
  one (certified_pair (j:=2332) (d:=75) p87123479 p87123629 (by decide +kernel))
private theorem p112951 : Nat.Prime 112951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 .nil)))) (by decide +kernel)
private theorem p87198173 : Nat.Prime 87198173 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1), (112951, 1)]) (.cons p2 (.cons p193 (.cons p112951 .nil))) (by decide +kernel)
private theorem p13841 : Nat.Prime 13841 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p8719831 : Nat.Prime 8719831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13841 .nil))))) (by decide +kernel)
private theorem p87198311 : Nat.Prime 87198311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (8719831, 1)]) (.cons p2 (.cons p5 (.cons p8719831 .nil))) (by decide +kernel)
private theorem row2333 : Covered 2333 2334 :=
  one (certified_pair (j:=2333) (d:=69) p87198173 p87198311 (by decide +kernel))
private theorem p692641 : Nat.Prime 692641 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 2), (5, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p87272767 : Nat.Prime 87272767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (692641, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p692641 .nil)))) (by decide +kernel)
private theorem p382777 : Nat.Prime 382777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (41, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p389 .nil)))) (by decide +kernel)
private theorem p87273157 : Nat.Prime 87273157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (382777, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p382777 .nil)))) (by decide +kernel)
private theorem row2334 : Covered 2334 2335 :=
  one (certified_pair (j:=2334) (d:=195) p87272767 p87273157 (by decide +kernel))
private theorem p130369 : Nat.Prime 130369 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p87347231 : Nat.Prime 87347231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (67, 1), (130369, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p130369 .nil)))) (by decide +kernel)
private theorem p139981 : Nat.Prime 139981 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (2333, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2333 .nil)))) (by decide +kernel)
private theorem p1679773 : Nat.Prime 1679773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (139981, 1)]) (.cons p2 (.cons p3 (.cons p139981 .nil))) (by decide +kernel)
private theorem p87348197 : Nat.Prime 87348197 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (1679773, 1)]) (.cons p2 (.cons p13 (.cons p1679773 .nil))) (by decide +kernel)
private theorem row2335 : Covered 2335 2336 :=
  one (certified_pair (j:=2335) (d:=483) p87347231 p87348197 (by decide +kernel))
private theorem p21855607 : Nat.Prime 21855607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (107, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p107 (.cons p577 .nil))))) (by decide +kernel)
private theorem p87422429 : Nat.Prime 87422429 :=
  certified_prime (a:=2) (f:=[(2, 2), (21855607, 1)]) (.cons p2 (.cons p21855607 .nil)) (by decide +kernel)
private theorem p81097 : Nat.Prime 81097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p109 .nil)))) (by decide +kernel)
private theorem p87422567 : Nat.Prime 87422567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (11, 1), (81097, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p81097 .nil)))) (by decide +kernel)
private theorem row2336 : Covered 2336 2337 :=
  one (certified_pair (j:=2336) (d:=69) p87422429 p87422567 (by decide +kernel))
private theorem p1620319 : Nat.Prime 1620319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (173, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 (.cons p223 .nil))))) (by decide +kernel)
private theorem p87497227 : Nat.Prime 87497227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (1620319, 1)]) (.cons p2 (.cons p3 (.cons p1620319 .nil))) (by decide +kernel)
private theorem p36457 : Nat.Prime 36457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p145829 : Nat.Prime 145829 :=
  certified_prime (a:=2) (f:=[(2, 2), (36457, 1)]) (.cons p2 (.cons p36457 .nil)) (by decide +kernel)
private theorem p87497401 : Nat.Prime 87497401 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 2), (145829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p145829 .nil)))) (by decide +kernel)
private theorem row2337 : Covered 2337 2338 :=
  one (certified_pair (j:=2337) (d:=87) p87497227 p87497401 (by decide +kernel))
private theorem p87572087 : Nat.Prime 87572087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (31, 2), (283, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p31 (.cons p283 .nil))))) (by decide +kernel)
private theorem p87572237 : Nat.Prime 87572237 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (257, 1), (5011, 1)]) (.cons p2 (.cons p17 (.cons p257 (.cons p5011 .nil)))) (by decide +kernel)
private theorem row2338 : Covered 2338 2339 :=
  one (certified_pair (j:=2338) (d:=75) p87572087 p87572237 (by decide +kernel))
private theorem p995989 : Nat.Prime 995989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (71, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p167 .nil))))) (by decide +kernel)
private theorem p87647033 : Nat.Prime 87647033 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (995989, 1)]) (.cons p2 (.cons p11 (.cons p995989 .nil))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1752941 : Nat.Prime 1752941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (659, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p659 .nil))))) (by decide +kernel)
private theorem p87647051 : Nat.Prime 87647051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1752941, 1)]) (.cons p2 (.cons p5 (.cons p1752941 .nil))) (by decide +kernel)
private theorem row2339 : Covered 2339 2340 :=
  one (certified_pair (j:=2339) (d:=9) p87647033 p87647051 (by decide +kernel))
private theorem p12143 : Nat.Prime 12143 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (467, 1)]) (.cons p2 (.cons p13 (.cons p467 .nil))) (by decide +kernel)
private theorem p170003 : Nat.Prime 170003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (12143, 1)]) (.cons p2 (.cons p7 (.cons p12143 .nil))) (by decide +kernel)
private theorem p340007 : Nat.Prime 340007 :=
  certified_prime (a:=5) (f:=[(2, 1), (170003, 1)]) (.cons p2 (.cons p170003 .nil)) (by decide +kernel)
private theorem p87721807 : Nat.Prime 87721807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (340007, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p340007 .nil)))) (by decide +kernel)
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p87722101 : Nat.Prime 87722101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (29, 1), (3361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p3361 .nil))))) (by decide +kernel)
private theorem row2340 : Covered 2340 2341 :=
  one (certified_pair (j:=2340) (d:=147) p87721807 p87722101 (by decide +kernel))
private theorem p14731 : Nat.Prime 14731 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491 .nil)))) (by decide +kernel)
private theorem p43898381 : Nat.Prime 43898381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (149, 1), (14731, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p14731 .nil)))) (by decide +kernel)
private theorem p87796763 : Nat.Prime 87796763 :=
  certified_prime (a:=2) (f:=[(2, 1), (43898381, 1)]) (.cons p2 (.cons p43898381 .nil)) (by decide +kernel)
private theorem p10974629 : Nat.Prime 10974629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (19, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p421 .nil)))) (by decide +kernel)
private theorem p87797033 : Nat.Prime 87797033 :=
  certified_prime (a:=3) (f:=[(2, 3), (10974629, 1)]) (.cons p2 (.cons p10974629 .nil)) (by decide +kernel)
private theorem row2341 : Covered 2341 2342 :=
  one (certified_pair (j:=2341) (d:=135) p87796763 p87797033 (by decide +kernel))
private theorem p8787187 : Nat.Prime 8787187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (521, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p521 (.cons p937 .nil)))) (by decide +kernel)
private theorem p87871871 : Nat.Prime 87871871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (8787187, 1)]) (.cons p2 (.cons p5 (.cons p8787187 .nil))) (by decide +kernel)
private theorem p87871877 : Nat.Prime 87871877 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 2), (109, 2)]) (.cons p2 (.cons p43 (.cons p109 .nil))) (by decide +kernel)
private theorem row2342 : Covered 2342 2343 :=
  one (certified_pair (j:=2342) (d:=3) p87871871 p87871877 (by decide +kernel))
private theorem p99713 : Nat.Prime 99713 :=
  certified_prime (a:=3) (f:=[(2, 7), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p87946867 : Nat.Prime 87946867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (99713, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p99713 .nil)))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p87946897 : Nat.Prime 87946897 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (73, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p1321 .nil))))) (by decide +kernel)
private theorem row2343 : Covered 2343 2344 :=
  one (certified_pair (j:=2343) (d:=15) p87946867 p87946897 (by decide +kernel))
private theorem p196477 : Nat.Prime 196477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (2339, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2339 .nil)))) (by decide +kernel)
private theorem p88021697 : Nat.Prime 88021697 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (196477, 1)]) (.cons p2 (.cons p7 (.cons p196477 .nil))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p88022147 : Nat.Prime 88022147 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (547, 1), (1319, 1)]) (.cons p2 (.cons p61 (.cons p547 (.cons p1319 .nil)))) (by decide +kernel)
private theorem row2344 : Covered 2344 2345 :=
  one (certified_pair (j:=2344) (d:=225) p88021697 p88022147 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p88096991 : Nat.Prime 88096991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1723, 1), (5113, 1)]) (.cons p2 (.cons p5 (.cons p1723 (.cons p5113 .nil)))) (by decide +kernel)
private theorem p88096997 : Nat.Prime 88096997 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (19, 4)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem row2345 : Covered 2345 2346 :=
  one (certified_pair (j:=2345) (d:=3) p88096991 p88096997 (by decide +kernel))
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p88172053 : Nat.Prime 88172053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1907, 1), (3853, 1)]) (.cons p2 (.cons p3 (.cons p1907 (.cons p3853 .nil)))) (by decide +kernel)
private theorem p93601 : Nat.Prime 93601 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p88172143 : Nat.Prime 88172143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (157, 1), (93601, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p93601 .nil)))) (by decide +kernel)
private theorem row2346 : Covered 2346 2347 :=
  one (certified_pair (j:=2346) (d:=45) p88172053 p88172143 (by decide +kernel))
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p40039 : Nat.Prime 40039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (6673, 1)]) (.cons p2 (.cons p3 (.cons p6673 .nil))) (by decide +kernel)
private theorem p44122979 : Nat.Prime 44122979 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (40039, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p40039 .nil)))) (by decide +kernel)
private theorem p88245959 : Nat.Prime 88245959 :=
  certified_prime (a:=7) (f:=[(2, 1), (44122979, 1)]) (.cons p2 (.cons p44122979 .nil)) (by decide +kernel)
private theorem p88248509 : Nat.Prime 88248509 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (751, 1), (1013, 1)]) (.cons p2 (.cons p29 (.cons p751 (.cons p1013 .nil)))) (by decide +kernel)
private theorem row2347 : Covered 2347 2348 :=
  one (certified_pair (j:=2347) (d:=1275) p88245959 p88248509 (by decide +kernel))
private theorem p2597713 : Nat.Prime 2597713 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p181 .nil))))) (by decide +kernel)
private theorem p88322243 : Nat.Prime 88322243 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2597713, 1)]) (.cons p2 (.cons p17 (.cons p2597713 .nil))) (by decide +kernel)
private theorem p34501 : Nat.Prime 34501 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p88322561 : Nat.Prime 88322561 :=
  certified_prime (a:=7) (f:=[(2, 9), (5, 1), (34501, 1)]) (.cons p2 (.cons p5 (.cons p34501 .nil))) (by decide +kernel)
private theorem row2348 : Covered 2348 2349 :=
  one (certified_pair (j:=2348) (d:=159) p88322243 p88322561 (by decide +kernel))
private theorem p3683233 : Nat.Prime 3683233 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 4), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p88397593 : Nat.Prime 88397593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3683233, 1)]) (.cons p2 (.cons p3 (.cons p3683233 .nil))) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p420941 : Nat.Prime 420941 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1619 .nil)))) (by decide +kernel)
private theorem p88397611 : Nat.Prime 88397611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (420941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p420941 .nil))))) (by decide +kernel)
private theorem row2349 : Covered 2349 2350 :=
  one (certified_pair (j:=2349) (d:=9) p88397593 p88397611 (by decide +kernel))
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p22118167 : Nat.Prime 22118167 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (9239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p9239 .nil))))) (by decide +kernel)
private theorem p88472669 : Nat.Prime 88472669 :=
  certified_prime (a:=2) (f:=[(2, 2), (22118167, 1)]) (.cons p2 (.cons p22118167 .nil)) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p63467 : Nat.Prime 63467 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (2441, 1)]) (.cons p2 (.cons p13 (.cons p2441 .nil))) (by decide +kernel)
private theorem p88472999 : Nat.Prime 88472999 :=
  certified_prime (a:=23) (f:=[(2, 1), (17, 1), (41, 1), (63467, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p63467 .nil)))) (by decide +kernel)
private theorem row2350 : Covered 2350 2351 :=
  one (certified_pair (j:=2350) (d:=165) p88472669 p88472999 (by decide +kernel))
private theorem p17569 : Nat.Prime 17569 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p1581211 : Nat.Prime 1581211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17569 .nil)))) (by decide +kernel)
private theorem p44273909 : Nat.Prime 44273909 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1581211, 1)]) (.cons p2 (.cons p7 (.cons p1581211 .nil))) (by decide +kernel)
private theorem p88547819 : Nat.Prime 88547819 :=
  certified_prime (a:=2) (f:=[(2, 1), (44273909, 1)]) (.cons p2 (.cons p44273909 .nil)) (by decide +kernel)
private theorem p1979 : Nat.Prime 1979 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p88548377 : Nat.Prime 88548377 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (47, 1), (1979, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p47 (.cons p1979 .nil))))) (by decide +kernel)
private theorem row2351 : Covered 2351 2352 :=
  one (certified_pair (j:=2351) (d:=279) p88547819 p88548377 (by decide +kernel))
private theorem p12433 : Nat.Prime 12433 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p273527 : Nat.Prime 273527 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (12433, 1)]) (.cons p2 (.cons p11 (.cons p12433 .nil))) (by decide +kernel)
private theorem p4923487 : Nat.Prime 4923487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (273527, 1)]) (.cons p2 (.cons p3 (.cons p273527 .nil))) (by decide +kernel)
private theorem p88622767 : Nat.Prime 88622767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4923487, 1)]) (.cons p2 (.cons p3 (.cons p4923487 .nil))) (by decide +kernel)
private theorem p18013 : Nat.Prime 18013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1477067 : Nat.Prime 1477067 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (18013, 1)]) (.cons p2 (.cons p41 (.cons p18013 .nil))) (by decide +kernel)
private theorem p88624021 : Nat.Prime 88624021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1477067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1477067 .nil)))) (by decide +kernel)
private theorem row2352 : Covered 2352 2353 :=
  one (certified_pair (j:=2352) (d:=627) p88622767 p88624021 (by decide +kernel))
private theorem p233417 : Nat.Prime 233417 :=
  certified_prime (a:=3) (f:=[(2, 3), (163, 1), (179, 1)]) (.cons p2 (.cons p163 (.cons p179 .nil))) (by decide +kernel)
private theorem p88698461 : Nat.Prime 88698461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (233417, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p233417 .nil)))) (by decide +kernel)
private theorem p23831 : Nat.Prime 23831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2383, 1)]) (.cons p2 (.cons p5 (.cons p2383 .nil))) (by decide +kernel)
private theorem p88698983 : Nat.Prime 88698983 :=
  certified_prime (a:=5) (f:=[(2, 1), (1861, 1), (23831, 1)]) (.cons p2 (.cons p1861 (.cons p23831 .nil))) (by decide +kernel)
private theorem row2353 : Covered 2353 2354 :=
  one (certified_pair (j:=2353) (d:=261) p88698461 p88698983 (by decide +kernel))
private theorem p1929871 : Nat.Prime 1929871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (41, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p523 .nil))))) (by decide +kernel)
private theorem p88774067 : Nat.Prime 88774067 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1929871, 1)]) (.cons p2 (.cons p23 (.cons p1929871 .nil))) (by decide +kernel)
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p88774097 : Nat.Prime 88774097 :=
  certified_prime (a:=3) (f:=[(2, 4), (499, 1), (11119, 1)]) (.cons p2 (.cons p499 (.cons p11119 .nil))) (by decide +kernel)
private theorem row2354 : Covered 2354 2355 :=
  one (certified_pair (j:=2354) (d:=15) p88774067 p88774097 (by decide +kernel))
private theorem p22817 : Nat.Prime 22817 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p88849399 : Nat.Prime 88849399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (59, 1), (22817, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p22817 .nil))))) (by decide +kernel)
private theorem p88849549 : Nat.Prime 88849549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (17, 1), (19, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p283 .nil))))) (by decide +kernel)
private theorem row2355 : Covered 2355 2356 :=
  one (certified_pair (j:=2355) (d:=75) p88849399 p88849549 (by decide +kernel))
private theorem p1010509 : Nat.Prime 1010509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (107, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p787 .nil)))) (by decide +kernel)
private theorem p88924793 : Nat.Prime 88924793 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (1010509, 1)]) (.cons p2 (.cons p11 (.cons p1010509 .nil))) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p44462501 : Nat.Prime 44462501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 5), (3557, 1)]) (.cons p2 (.cons p5 (.cons p3557 .nil))) (by decide +kernel)
private theorem p88925003 : Nat.Prime 88925003 :=
  certified_prime (a:=2) (f:=[(2, 1), (44462501, 1)]) (.cons p2 (.cons p44462501 .nil)) (by decide +kernel)
private theorem row2356 : Covered 2356 2357 :=
  one (certified_pair (j:=2356) (d:=105) p88924793 p88925003 (by decide +kernel))
private theorem p88999727 : Nat.Prime 88999727 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (37, 1), (263, 1), (269, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p263 (.cons p269 .nil))))) (by decide +kernel)
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p26647 : Nat.Prime 26647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4441, 1)]) (.cons p2 (.cons p3 (.cons p4441 .nil))) (by decide +kernel)
private theorem p89000981 : Nat.Prime 89000981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (167, 1), (26647, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p26647 .nil)))) (by decide +kernel)
private theorem row2357 : Covered 2357 2358 :=
  one (certified_pair (j:=2357) (d:=627) p88999727 p89000981 (by decide +kernel))
private theorem p79817 : Nat.Prime 79817 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (907, 1)]) (.cons p2 (.cons p11 (.cons p907 .nil))) (by decide +kernel)
private theorem p89075773 : Nat.Prime 89075773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (79817, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p79817 .nil)))) (by decide +kernel)
private theorem p38561 : Nat.Prime 38561 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p89075911 : Nat.Prime 89075911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (38561, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p38561 .nil)))))) (by decide +kernel)
private theorem row2358 : Covered 2358 2359 :=
  one (certified_pair (j:=2358) (d:=69) p89075773 p89075911 (by decide +kernel))
private theorem p342889 : Nat.Prime 342889 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p157 .nil))))) (by decide +kernel)
private theorem p44575571 : Nat.Prime 44575571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (342889, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p342889 .nil)))) (by decide +kernel)
private theorem p89151143 : Nat.Prime 89151143 :=
  certified_prime (a:=5) (f:=[(2, 1), (44575571, 1)]) (.cons p2 (.cons p44575571 .nil)) (by decide +kernel)
private theorem p90971 : Nat.Prime 90971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p827 .nil)))) (by decide +kernel)
private theorem p89151581 : Nat.Prime 89151581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (90971, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p90971 .nil)))) (by decide +kernel)
private theorem row2359 : Covered 2359 2360 :=
  one (certified_pair (j:=2359) (d:=219) p89151143 p89151581 (by decide +kernel))
private theorem p89226827 : Nat.Prime 89226827 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (83, 1), (173, 1), (239, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p173 (.cons p239 .nil))))) (by decide +kernel)
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p89227 : Nat.Prime 89227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4957, 1)]) (.cons p2 (.cons p3 (.cons p4957 .nil))) (by decide +kernel)
private theorem p89227001 : Nat.Prime 89227001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (89227, 1)]) (.cons p2 (.cons p5 (.cons p89227 .nil))) (by decide +kernel)
private theorem row2360 : Covered 2360 2361 :=
  one (certified_pair (j:=2360) (d:=87) p89226827 p89227001 (by decide +kernel))
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p8923 : Nat.Prime 8923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p1487 .nil))) (by decide +kernel)
private theorem p107077 : Nat.Prime 107077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8923, 1)]) (.cons p2 (.cons p3 (.cons p8923 .nil))) (by decide +kernel)
private theorem p89302219 : Nat.Prime 89302219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (139, 1), (107077, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p107077 .nil)))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p89302777 : Nat.Prime 89302777 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1627, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p1627 (.cons p2287 .nil)))) (by decide +kernel)
private theorem row2361 : Covered 2361 2362 :=
  one (certified_pair (j:=2361) (d:=279) p89302219 p89302777 (by decide +kernel))
private theorem p146521 : Nat.Prime 146521 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p89377811 : Nat.Prime 89377811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (146521, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p146521 .nil)))) (by decide +kernel)
private theorem p5586151 : Nat.Prime 5586151 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 2), (167, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p223 .nil))))) (by decide +kernel)
private theorem p89378417 : Nat.Prime 89378417 :=
  certified_prime (a:=3) (f:=[(2, 4), (5586151, 1)]) (.cons p2 (.cons p5586151 .nil)) (by decide +kernel)
private theorem row2362 : Covered 2362 2363 :=
  one (certified_pair (j:=2362) (d:=303) p89377811 p89378417 (by decide +kernel))
private theorem p319477 : Nat.Prime 319477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p337 .nil)))) (by decide +kernel)
private theorem p89453561 : Nat.Prime 89453561 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (319477, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p319477 .nil)))) (by decide +kernel)
private theorem p39097 : Nat.Prime 39097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p3440537 : Nat.Prime 3440537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (39097, 1)]) (.cons p2 (.cons p11 (.cons p39097 .nil))) (by decide +kernel)
private theorem p89453963 : Nat.Prime 89453963 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (3440537, 1)]) (.cons p2 (.cons p13 (.cons p3440537 .nil))) (by decide +kernel)
private theorem row2363 : Covered 2363 2364 :=
  one (certified_pair (j:=2363) (d:=201) p89453561 p89453963 (by decide +kernel))
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p89528917 : Nat.Prime 89528917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (367, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p367 (.cons p701 .nil))))) (by decide +kernel)
private theorem p30703 : Nat.Prime 30703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p4973887 : Nat.Prime 4973887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (30703, 1)]) (.cons p2 (.cons p3 (.cons p30703 .nil))) (by decide +kernel)
private theorem p89529967 : Nat.Prime 89529967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4973887, 1)]) (.cons p2 (.cons p3 (.cons p4973887 .nil))) (by decide +kernel)
private theorem row2364 : Covered 2364 2365 :=
  one (certified_pair (j:=2364) (d:=525) p89528917 p89529967 (by decide +kernel))
private theorem p7477 : Nat.Prime 7477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p209357 : Nat.Prime 209357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (7477, 1)]) (.cons p2 (.cons p7 (.cons p7477 .nil))) (by decide +kernel)
private theorem p89604797 : Nat.Prime 89604797 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (209357, 1)]) (.cons p2 (.cons p107 (.cons p209357 .nil))) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p84533 : Nat.Prime 84533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3019, 1)]) (.cons p2 (.cons p7 (.cons p3019 .nil))) (by decide +kernel)
private theorem p169067 : Nat.Prime 169067 :=
  certified_prime (a:=2) (f:=[(2, 1), (84533, 1)]) (.cons p2 (.cons p84533 .nil)) (by decide +kernel)
private theorem p89605511 : Nat.Prime 89605511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (169067, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p169067 .nil)))) (by decide +kernel)
private theorem row2365 : Covered 2365 2366 :=
  one (certified_pair (j:=2365) (d:=357) p89604797 p89605511 (by decide +kernel))
private theorem p89680769 : Nat.Prime 89680769 :=
  certified_prime (a:=3) (f:=[(2, 7), (31, 1), (97, 1), (233, 1)]) (.cons p2 (.cons p31 (.cons p97 (.cons p233 .nil)))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p1180013 : Nat.Prime 1180013 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (1879, 1)]) (.cons p2 (.cons p157 (.cons p1879 .nil))) (by decide +kernel)
private theorem p2360027 : Nat.Prime 2360027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1180013, 1)]) (.cons p2 (.cons p1180013 .nil)) (by decide +kernel)
private theorem p89681027 : Nat.Prime 89681027 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2360027, 1)]) (.cons p2 (.cons p19 (.cons p2360027 .nil))) (by decide +kernel)
private theorem row2366 : Covered 2366 2367 :=
  one (certified_pair (j:=2366) (d:=129) p89680769 p89681027 (by decide +kernel))
private theorem p2991889 : Nat.Prime 2991889 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (79, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p263 .nil)))) (by decide +kernel)
private theorem p89756671 : Nat.Prime 89756671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (2991889, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2991889 .nil)))) (by decide +kernel)
private theorem p89756677 : Nat.Prime 89756677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1579, 2)]) (.cons p2 (.cons p3 (.cons p1579 .nil))) (by decide +kernel)
private theorem row2367 : Covered 2367 2368 :=
  one (certified_pair (j:=2367) (d:=3) p89756671 p89756677 (by decide +kernel))
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p748603 : Nat.Prime 748603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (4621, 1)]) (.cons p2 (.cons p3 (.cons p4621 .nil))) (by decide +kernel)
private theorem p8983237 : Nat.Prime 8983237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (748603, 1)]) (.cons p2 (.cons p3 (.cons p748603 .nil))) (by decide +kernel)
private theorem p89832371 : Nat.Prime 89832371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (8983237, 1)]) (.cons p2 (.cons p5 (.cons p8983237 .nil))) (by decide +kernel)
private theorem p89832593 : Nat.Prime 89832593 :=
  certified_prime (a:=3) (f:=[(2, 4), (1327, 1), (4231, 1)]) (.cons p2 (.cons p1327 (.cons p4231 .nil))) (by decide +kernel)
private theorem row2368 : Covered 2368 2369 :=
  one (certified_pair (j:=2368) (d:=111) p89832371 p89832593 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p89908211 : Nat.Prime 89908211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (401, 1), (3203, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p401 (.cons p3203 .nil))))) (by decide +kernel)
private theorem p89908433 : Nat.Prime 89908433 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (109, 1), (1663, 1)]) (.cons p2 (.cons p31 (.cons p109 (.cons p1663 .nil)))) (by decide +kernel)
private theorem row2369 : Covered 2369 2370 :=
  one (certified_pair (j:=2369) (d:=111) p89908211 p89908433 (by decide +kernel))
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10343 : Nat.Prime 10343 :=
  certified_prime (a:=5) (f:=[(2, 1), (5171, 1)]) (.cons p2 (.cons p5171 .nil)) (by decide +kernel)
private theorem p89984101 : Nat.Prime 89984101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (29, 1), (10343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p10343 .nil))))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p102023 : Nat.Prime 102023 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1759, 1)]) (.cons p2 (.cons p29 (.cons p1759 .nil))) (by decide +kernel)
private theorem p89984287 : Nat.Prime 89984287 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 2), (102023, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p102023 .nil)))) (by decide +kernel)
private theorem row2370 : Covered 2370 2371 :=
  one (certified_pair (j:=2370) (d:=93) p89984101 p89984287 (by decide +kernel))
private theorem p1407187 : Nat.Prime 1407187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p103 .nil))))) (by decide +kernel)
private theorem p90059969 : Nat.Prime 90059969 :=
  certified_prime (a:=3) (f:=[(2, 6), (1407187, 1)]) (.cons p2 (.cons p1407187 .nil)) (by decide +kernel)
private theorem p9323 : Nat.Prime 9323 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p59 (.cons p79 .nil))) (by decide +kernel)
private theorem p1957831 : Nat.Prime 1957831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (9323, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p9323 .nil))))) (by decide +kernel)
private theorem p90060227 : Nat.Prime 90060227 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1957831, 1)]) (.cons p2 (.cons p23 (.cons p1957831 .nil))) (by decide +kernel)
private theorem row2371 : Covered 2371 2372 :=
  one (certified_pair (j:=2371) (d:=129) p90059969 p90060227 (by decide +kernel))
private theorem p90135809 : Nat.Prime 90135809 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (179, 1), (281, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p281 .nil)))) (by decide +kernel)
private theorem p398833 : Nat.Prime 398833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p90136259 : Nat.Prime 90136259 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (398833, 1)]) (.cons p2 (.cons p113 (.cons p398833 .nil))) (by decide +kernel)
private theorem row2372 : Covered 2372 2373 :=
  one (certified_pair (j:=2372) (d:=225) p90135809 p90136259 (by decide +kernel))
private theorem p56737 : Nat.Prime 56737 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p90211831 : Nat.Prime 90211831 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (56737, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p56737 .nil))))) (by decide +kernel)
private theorem p93971 : Nat.Prime 93971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (9397, 1)]) (.cons p2 (.cons p5 (.cons p9397 .nil))) (by decide +kernel)
private theorem p7517681 : Nat.Prime 7517681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (93971, 1)]) (.cons p2 (.cons p5 (.cons p93971 .nil))) (by decide +kernel)
private theorem p90212173 : Nat.Prime 90212173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7517681, 1)]) (.cons p2 (.cons p3 (.cons p7517681 .nil))) (by decide +kernel)
private theorem row2373 : Covered 2373 2374 :=
  one (certified_pair (j:=2373) (d:=171) p90211831 p90212173 (by decide +kernel))
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p564299 : Nat.Prime 564299 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (17, 1), (2371, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2371 .nil)))) (by decide +kernel)
private theorem p1128599 : Nat.Prime 1128599 :=
  certified_prime (a:=17) (f:=[(2, 1), (564299, 1)]) (.cons p2 (.cons p564299 .nil)) (by decide +kernel)
private theorem p90287921 : Nat.Prime 90287921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1128599, 1)]) (.cons p2 (.cons p5 (.cons p1128599 .nil))) (by decide +kernel)
private theorem p344611 : Nat.Prime 344611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p547 .nil))))) (by decide +kernel)
private theorem p90288083 : Nat.Prime 90288083 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (344611, 1)]) (.cons p2 (.cons p131 (.cons p344611 .nil))) (by decide +kernel)
private theorem row2374 : Covered 2374 2375 :=
  one (certified_pair (j:=2374) (d:=81) p90287921 p90288083 (by decide +kernel))
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1457483 : Nat.Prime 1457483 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (1933, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p1933 .nil)))) (by decide +kernel)
private theorem p90363947 : Nat.Prime 90363947 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1457483, 1)]) (.cons p2 (.cons p31 (.cons p1457483 .nil))) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p29339 : Nat.Prime 29339 :=
  certified_prime (a:=2) (f:=[(2, 1), (14669, 1)]) (.cons p2 (.cons p14669 .nil)) (by decide +kernel)
private theorem p90364121 : Nat.Prime 90364121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (29339, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p29339 .nil))))) (by decide +kernel)
private theorem row2375 : Covered 2375 2376 :=
  one (certified_pair (j:=2375) (d:=87) p90363947 p90364121 (by decide +kernel))
private theorem p49747 : Nat.Prime 49747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8291, 1)]) (.cons p2 (.cons p3 (.cons p8291 .nil))) (by decide +kernel)
private theorem p90440047 : Nat.Prime 90440047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (101, 1), (49747, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p49747 .nil)))) (by decide +kernel)
private theorem p95401 : Nat.Prime 95401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p90440149 : Nat.Prime 90440149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (95401, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p95401 .nil)))) (by decide +kernel)
private theorem row2376 : Covered 2376 2377 :=
  one (certified_pair (j:=2376) (d:=51) p90440047 p90440149 (by decide +kernel))
private theorem p32327 : Nat.Prime 32327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2309, 1)]) (.cons p2 (.cons p7 (.cons p2309 .nil))) (by decide +kernel)
private theorem p452579 : Nat.Prime 452579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (32327, 1)]) (.cons p2 (.cons p7 (.cons p32327 .nil))) (by decide +kernel)
private theorem p22628951 : Nat.Prime 22628951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (452579, 1)]) (.cons p2 (.cons p5 (.cons p452579 .nil))) (by decide +kernel)
private theorem p45257903 : Nat.Prime 45257903 :=
  certified_prime (a:=5) (f:=[(2, 1), (22628951, 1)]) (.cons p2 (.cons p22628951 .nil)) (by decide +kernel)
private theorem p90515807 : Nat.Prime 90515807 :=
  certified_prime (a:=5) (f:=[(2, 1), (45257903, 1)]) (.cons p2 (.cons p45257903 .nil)) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p90516581 : Nat.Prime 90516581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (53, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p53 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem row2377 : Covered 2377 2378 :=
  one (certified_pair (j:=2377) (d:=387) p90515807 p90516581 (by decide +kernel))
private theorem p36529 : Nat.Prime 36529 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p45295961 : Nat.Prime 45295961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (36529, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p36529 .nil)))) (by decide +kernel)
private theorem p90591923 : Nat.Prime 90591923 :=
  certified_prime (a:=2) (f:=[(2, 1), (45295961, 1)]) (.cons p2 (.cons p45295961 .nil)) (by decide +kernel)
private theorem p141551 : Nat.Prime 141551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (19, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p149 .nil)))) (by decide +kernel)
private theorem p1132409 : Nat.Prime 1132409 :=
  certified_prime (a:=3) (f:=[(2, 3), (141551, 1)]) (.cons p2 (.cons p141551 .nil)) (by decide +kernel)
private theorem p90592721 : Nat.Prime 90592721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1132409, 1)]) (.cons p2 (.cons p5 (.cons p1132409 .nil))) (by decide +kernel)
private theorem row2378 : Covered 2378 2379 :=
  one (certified_pair (j:=2378) (d:=399) p90591923 p90592721 (by decide +kernel))
private theorem p90668341 : Nat.Prime 90668341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (227, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p227 (.cons p317 .nil)))))) (by decide +kernel)
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p59729 : Nat.Prime 59729 :=
  certified_prime (a:=3) (f:=[(2, 4), (3733, 1)]) (.cons p2 (.cons p3733 .nil)) (by decide +kernel)
private theorem p90668623 : Nat.Prime 90668623 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (59729, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p59729 .nil))))) (by decide +kernel)
private theorem row2379 : Covered 2379 2380 :=
  one (certified_pair (j:=2379) (d:=141) p90668341 p90668623 (by decide +kernel))
private theorem p270073 : Nat.Prime 270073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3240877 : Nat.Prime 3240877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (270073, 1)]) (.cons p2 (.cons p3 (.cons p270073 .nil))) (by decide +kernel)
private theorem p90744557 : Nat.Prime 90744557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3240877, 1)]) (.cons p2 (.cons p7 (.cons p3240877 .nil))) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p15727 : Nat.Prime 15727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p2621 .nil))) (by decide +kernel)
private theorem p90744791 : Nat.Prime 90744791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (577, 1), (15727, 1)]) (.cons p2 (.cons p5 (.cons p577 (.cons p15727 .nil)))) (by decide +kernel)
private theorem row2380 : Covered 2380 2381 :=
  one (certified_pair (j:=2380) (d:=117) p90744557 p90744791 (by decide +kernel))
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p90820757 : Nat.Prime 90820757 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (367, 1), (4759, 1)]) (.cons p2 (.cons p13 (.cons p367 (.cons p4759 .nil)))) (by decide +kernel)
private theorem p90821039 : Nat.Prime 90821039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (113, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p113 (.cons p307 .nil)))))) (by decide +kernel)
private theorem row2381 : Covered 2381 2382 :=
  one (certified_pair (j:=2381) (d:=141) p90820757 p90821039 (by decide +kernel))
private theorem p90896881 : Nat.Prime 90896881 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (467, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 (.cons p811 .nil))))) (by decide +kernel)
private theorem p90897427 : Nat.Prime 90897427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (29, 1), (67, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p67 (.cons p113 .nil)))))) (by decide +kernel)
private theorem row2382 : Covered 2382 2383 :=
  one (certified_pair (j:=2382) (d:=273) p90896881 p90897427 (by decide +kernel))
private theorem p375923 : Nat.Prime 375923 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (1861, 1)]) (.cons p2 (.cons p101 (.cons p1861 .nil))) (by decide +kernel)
private theorem p90973367 : Nat.Prime 90973367 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (375923, 1)]) (.cons p2 (.cons p11 (.cons p375923 .nil))) (by decide +kernel)
private theorem p385481 : Nat.Prime 385481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (23, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p419 .nil)))) (by decide +kernel)
private theorem p90973517 : Nat.Prime 90973517 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (385481, 1)]) (.cons p2 (.cons p59 (.cons p385481 .nil))) (by decide +kernel)
private theorem row2383 : Covered 2383 2384 :=
  one (certified_pair (j:=2383) (d:=75) p90973367 p90973517 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p91049507 : Nat.Prime 91049507 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (269, 1), (2039, 1)]) (.cons p2 (.cons p83 (.cons p269 (.cons p2039 .nil)))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p91050017 : Nat.Prime 91050017 :=
  certified_prime (a:=3) (f:=[(2, 5), (449, 1), (6337, 1)]) (.cons p2 (.cons p449 (.cons p6337 .nil))) (by decide +kernel)
private theorem row2384 : Covered 2384 2385 :=
  one (certified_pair (j:=2384) (d:=255) p91049507 p91050017 (by decide +kernel))
private theorem p9767 : Nat.Prime 9767 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (257, 1)]) (.cons p2 (.cons p19 (.cons p257 .nil))) (by decide +kernel)
private theorem p91126111 : Nat.Prime 91126111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (311, 1), (9767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 (.cons p9767 .nil))))) (by decide +kernel)
private theorem p91126117 : Nat.Prime 91126117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (37, 2), (43, 2)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem row2385 : Covered 2385 2386 :=
  one (certified_pair (j:=2385) (d:=3) p91126111 p91126117 (by decide +kernel))
private theorem p91202333 : Nat.Prime 91202333 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (197, 1), (307, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p197 (.cons p307 .nil))))) (by decide +kernel)
private theorem p240007 : Nat.Prime 240007 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p181 .nil))))) (by decide +kernel)
private theorem p45601331 : Nat.Prime 45601331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (240007, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p240007 .nil)))) (by decide +kernel)
private theorem p91202663 : Nat.Prime 91202663 :=
  certified_prime (a:=5) (f:=[(2, 1), (45601331, 1)]) (.cons p2 (.cons p45601331 .nil)) (by decide +kernel)
private theorem row2386 : Covered 2386 2387 :=
  one (certified_pair (j:=2386) (d:=165) p91202333 p91202663 (by decide +kernel))
private theorem p91278401 : Nat.Prime 91278401 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (89, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p641 .nil)))) (by decide +kernel)
private theorem p383527 : Nat.Prime 383527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (13, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p149 .nil))))) (by decide +kernel)
private theorem p91279427 : Nat.Prime 91279427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (383527, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p383527 .nil)))) (by decide +kernel)
private theorem row2387 : Covered 2387 2388 :=
  one (certified_pair (j:=2387) (d:=513) p91278401 p91279427 (by decide +kernel))
private theorem p30391 : Nat.Prime 30391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p91355347 : Nat.Prime 91355347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (167, 1), (30391, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p30391 .nil)))) (by decide +kernel)
private theorem p91355377 : Nat.Prime 91355377 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (97, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p2803 .nil))))) (by decide +kernel)
private theorem row2388 : Covered 2388 2389 :=
  one (certified_pair (j:=2388) (d:=15) p91355347 p91355377 (by decide +kernel))
private theorem p5861 : Nat.Prime 5861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p1758301 : Nat.Prime 1758301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (5861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5861 .nil)))) (by decide +kernel)
private theorem p91431653 : Nat.Prime 91431653 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1758301, 1)]) (.cons p2 (.cons p13 (.cons p1758301 .nil))) (by decide +kernel)
private theorem p12289 : Nat.Prime 12289 :=
  certified_prime (a:=11) (f:=[(2, 12), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p49157 : Nat.Prime 49157 :=
  certified_prime (a:=2) (f:=[(2, 2), (12289, 1)]) (.cons p2 (.cons p12289 .nil)) (by decide +kernel)
private theorem p9143203 : Nat.Prime 9143203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (49157, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p49157 .nil)))) (by decide +kernel)
private theorem p91432031 : Nat.Prime 91432031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (9143203, 1)]) (.cons p2 (.cons p5 (.cons p9143203 .nil))) (by decide +kernel)
private theorem row2389 : Covered 2389 2390 :=
  one (certified_pair (j:=2389) (d:=189) p91431653 p91432031 (by decide +kernel))
private theorem p91508327 : Nat.Prime 91508327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (37, 1), (107, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p107 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p25561 : Nat.Prime 25561 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p91508381 : Nat.Prime 91508381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1), (25561, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p25561 .nil)))) (by decide +kernel)
private theorem row2390 : Covered 2390 2391 :=
  one (certified_pair (j:=2390) (d:=27) p91508327 p91508381 (by decide +kernel))
private theorem p97847 : Nat.Prime 97847 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p241 .nil)))) (by decide +kernel)
private theorem p91584793 : Nat.Prime 91584793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (97847, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97847 .nil)))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p91585003 : Nat.Prime 91585003 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (2029, 1), (7523, 1)]) (.cons p2 (.cons p3 (.cons p2029 (.cons p7523 .nil)))) (by decide +kernel)
private theorem row2391 : Covered 2391 2392 :=
  one (certified_pair (j:=2391) (d:=105) p91584793 p91585003 (by decide +kernel))
private theorem p12577 : Nat.Prime 12577 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p91661177 : Nat.Prime 91661177 :=
  certified_prime (a:=3) (f:=[(2, 3), (911, 1), (12577, 1)]) (.cons p2 (.cons p911 (.cons p12577 .nil))) (by decide +kernel)
private theorem p21169 : Nat.Prime 21169 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p91661771 : Nat.Prime 91661771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (433, 1), (21169, 1)]) (.cons p2 (.cons p5 (.cons p433 (.cons p21169 .nil)))) (by decide +kernel)
private theorem row2392 : Covered 2392 2393 :=
  one (certified_pair (j:=2392) (d:=297) p91661177 p91661771 (by decide +kernel))
private theorem p20983 : Nat.Prime 20983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p269 .nil)))) (by decide +kernel)
private theorem p91737677 : Nat.Prime 91737677 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1), (20983, 1)]) (.cons p2 (.cons p1093 (.cons p20983 .nil))) (by decide +kernel)
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p30197 : Nat.Prime 30197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7549, 1)]) (.cons p2 (.cons p7549 .nil)) (by decide +kernel)
private theorem p91738487 : Nat.Prime 91738487 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (31, 1), (30197, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p30197 .nil)))) (by decide +kernel)
private theorem row2393 : Covered 2393 2394 :=
  one (certified_pair (j:=2393) (d:=405) p91737677 p91738487 (by decide +kernel))
private theorem p15121 : Nat.Prime 15121 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p91814713 : Nat.Prime 91814713 :=
  certified_prime (a:=20) (f:=[(2, 3), (3, 1), (11, 1), (23, 1), (15121, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p15121 .nil))))) (by decide +kernel)
private theorem p62459 : Nat.Prime 62459 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (17, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p167 .nil)))) (by decide +kernel)
private theorem p91814731 : Nat.Prime 91814731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (62459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p62459 .nil))))) (by decide +kernel)
private theorem row2394 : Covered 2394 2395 :=
  one (certified_pair (j:=2394) (d:=9) p91814713 p91814731 (by decide +kernel))
private theorem p937667 : Nat.Prime 937667 :=
  certified_prime (a:=2) (f:=[(2, 1), (631, 1), (743, 1)]) (.cons p2 (.cons p631 (.cons p743 .nil))) (by decide +kernel)
private theorem p91891367 : Nat.Prime 91891367 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (937667, 1)]) (.cons p2 (.cons p7 (.cons p937667 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p6827 : Nat.Prime 6827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3413, 1)]) (.cons p2 (.cons p3413 .nil)) (by decide +kernel)
private theorem p91891421 : Nat.Prime 91891421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (673, 1), (6827, 1)]) (.cons p2 (.cons p5 (.cons p673 (.cons p6827 .nil)))) (by decide +kernel)
private theorem row2395 : Covered 2395 2396 :=
  one (certified_pair (j:=2395) (d:=27) p91891367 p91891421 (by decide +kernel))
private theorem p505319 : Nat.Prime 505319 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (103, 1), (223, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p223 .nil)))) (by decide +kernel)
private theorem p91968059 : Nat.Prime 91968059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (505319, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p505319 .nil)))) (by decide +kernel)
private theorem p221077 : Nat.Prime 221077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (23, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p89 .nil)))) (by decide +kernel)
private theorem p884309 : Nat.Prime 884309 :=
  certified_prime (a:=2) (f:=[(2, 2), (221077, 1)]) (.cons p2 (.cons p221077 .nil)) (by decide +kernel)
private theorem p91968137 : Nat.Prime 91968137 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (884309, 1)]) (.cons p2 (.cons p13 (.cons p884309 .nil))) (by decide +kernel)
private theorem row2396 : Covered 2396 2397 :=
  one (certified_pair (j:=2396) (d:=39) p91968059 p91968137 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p255679 : Nat.Prime 255679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p991 .nil)))) (by decide +kernel)
private theorem p92044441 : Nat.Prime 92044441 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (255679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p255679 .nil)))) (by decide +kernel)
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p24083 : Nat.Prime 24083 :=
  certified_prime (a:=2) (f:=[(2, 1), (12041, 1)]) (.cons p2 (.cons p12041 .nil)) (by decide +kernel)
private theorem p92045227 : Nat.Prime 92045227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (13, 1), (24083, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p24083 .nil))))) (by decide +kernel)
private theorem row2397 : Covered 2397 2398 :=
  one (certified_pair (j:=2397) (d:=393) p92044441 p92045227 (by decide +kernel))
private theorem p60289 : Nat.Prime 60289 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p92121593 : Nat.Prime 92121593 :=
  certified_prime (a:=3) (f:=[(2, 3), (191, 1), (60289, 1)]) (.cons p2 (.cons p191 (.cons p60289 .nil))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p92121611 : Nat.Prime 92121611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (659, 1), (1997, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p659 (.cons p1997 .nil))))) (by decide +kernel)
private theorem row2398 : Covered 2398 2399 :=
  one (certified_pair (j:=2398) (d:=9) p92121593 p92121611 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p92198387 : Nat.Prime 92198387 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2473, 1), (2663, 1)]) (.cons p2 (.cons p7 (.cons p2473 (.cons p2663 .nil)))) (by decide +kernel)
private theorem p92198417 : Nat.Prime 92198417 :=
  certified_prime (a:=3) (f:=[(2, 4), (73, 1), (193, 1), (409, 1)]) (.cons p2 (.cons p73 (.cons p193 (.cons p409 .nil)))) (by decide +kernel)
private theorem row2399 : Covered 2399 2400 :=
  one (certified_pair (j:=2399) (d:=15) p92198387 p92198417 (by decide +kernel))
private theorem p41231 : Nat.Prime 41231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p92274979 : Nat.Prime 92274979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1), (41231, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p41231 .nil)))) (by decide +kernel)
private theorem p320401 : Nat.Prime 320401 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (5, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p92275489 : Nat.Prime 92275489 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (320401, 1)]) (.cons p2 (.cons p3 (.cons p320401 .nil))) (by decide +kernel)
private theorem row2400 : Covered 2400 2401 :=
  one (certified_pair (j:=2400) (d:=255) p92274979 p92275489 (by decide +kernel))
private theorem p92351993 : Nat.Prime 92351993 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (47, 1), (59, 1), (181, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p59 (.cons p181 .nil))))) (by decide +kernel)
private theorem p9781 : Nat.Prime 9781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p92352203 : Nat.Prime 92352203 :=
  certified_prime (a:=2) (f:=[(2, 1), (4721, 1), (9781, 1)]) (.cons p2 (.cons p4721 (.cons p9781 .nil))) (by decide +kernel)
private theorem row2401 : Covered 2401 2402 :=
  one (certified_pair (j:=2401) (d:=105) p92351993 p92352203 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p92428799 : Nat.Prime 92428799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (11, 1), (179, 1), (479, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p179 (.cons p479 .nil))))) (by decide +kernel)
private theorem p89563 : Nat.Prime 89563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p59 .nil))))) (by decide +kernel)
private theorem p537379 : Nat.Prime 537379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89563, 1)]) (.cons p2 (.cons p3 (.cons p89563 .nil))) (by decide +kernel)
private theorem p92429189 : Nat.Prime 92429189 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (537379, 1)]) (.cons p2 (.cons p43 (.cons p537379 .nil))) (by decide +kernel)
private theorem row2402 : Covered 2402 2403 :=
  one (certified_pair (j:=2402) (d:=195) p92428799 p92429189 (by decide +kernel))
private theorem p62929 : Nat.Prime 62929 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p92505631 : Nat.Prime 92505631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (62929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p62929 .nil))))) (by decide +kernel)
private theorem p5009 : Nat.Prime 5009 :=
  certified_prime (a:=3) (f:=[(2, 4), (313, 1)]) (.cons p2 (.cons p313 .nil)) (by decide +kernel)
private theorem p92506213 : Nat.Prime 92506213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (19, 1), (5009, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5009 .nil)))) (by decide +kernel)
private theorem row2403 : Covered 2403 2404 :=
  one (certified_pair (j:=2403) (d:=291) p92505631 p92506213 (by decide +kernel))
private theorem p2893211 : Nat.Prime 2893211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (349, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p349 (.cons p829 .nil)))) (by decide +kernel)
private theorem p92582753 : Nat.Prime 92582753 :=
  certified_prime (a:=3) (f:=[(2, 5), (2893211, 1)]) (.cons p2 (.cons p2893211 .nil)) (by decide +kernel)
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p37483 : Nat.Prime 37483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6247, 1)]) (.cons p2 (.cons p3 (.cons p6247 .nil))) (by decide +kernel)
private theorem p92583011 : Nat.Prime 92583011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (37483, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p37483 .nil))))) (by decide +kernel)
private theorem row2404 : Covered 2404 2405 :=
  one (certified_pair (j:=2404) (d:=129) p92582753 p92583011 (by decide +kernel))
private theorem p92659841 : Nat.Prime 92659841 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1), (13, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p37 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p198841 : Nat.Prime 198841 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1657 .nil)))) (by decide +kernel)
private theorem p92659907 : Nat.Prime 92659907 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1), (198841, 1)]) (.cons p2 (.cons p233 (.cons p198841 .nil))) (by decide +kernel)
private theorem row2405 : Covered 2405 2406 :=
  one (certified_pair (j:=2405) (d:=33) p92659841 p92659907 (by decide +kernel))
private theorem p92736673 : Nat.Prime 92736673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (59, 1), (2339, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p2339 .nil))))) (by decide +kernel)
private theorem p17041 : Nat.Prime 17041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p92737123 : Nat.Prime 92737123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1), (17041, 1)]) (.cons p2 (.cons p3 (.cons p907 (.cons p17041 .nil)))) (by decide +kernel)
private theorem row2406 : Covered 2406 2407 :=
  one (certified_pair (j:=2406) (d:=225) p92736673 p92737123 (by decide +kernel))
private theorem p92813867 : Nat.Prime 92813867 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (547, 1), (1973, 1)]) (.cons p2 (.cons p43 (.cons p547 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p92814041 : Nat.Prime 92814041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (71, 1), (2971, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p71 (.cons p2971 .nil))))) (by decide +kernel)
private theorem row2407 : Covered 2407 2408 :=
  one (certified_pair (j:=2407) (d:=87) p92813867 p92814041 (by decide +kernel))
private theorem p331753 : Nat.Prime 331753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p601 .nil)))) (by decide +kernel)
private theorem p92890841 : Nat.Prime 92890841 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (7, 1), (331753, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p331753 .nil)))) (by decide +kernel)
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p46445621 : Nat.Prime 46445621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (41, 1), (4357, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 (.cons p4357 .nil))))) (by decide +kernel)
private theorem p92891243 : Nat.Prime 92891243 :=
  certified_prime (a:=2) (f:=[(2, 1), (46445621, 1)]) (.cons p2 (.cons p46445621 .nil)) (by decide +kernel)
private theorem row2408 : Covered 2408 2409 :=
  one (certified_pair (j:=2408) (d:=201) p92890841 p92891243 (by decide +kernel))
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p92967757 : Nat.Prime 92967757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (557, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p557 (.cons p1987 .nil))))) (by decide +kernel)
private theorem p92968567 : Nat.Prime 92968567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (41, 1), (73, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p73 (.cons p167 .nil)))))) (by decide +kernel)
private theorem row2409 : Covered 2409 2410 :=
  one (certified_pair (j:=2409) (d:=405) p92967757 p92968567 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p239807 : Nat.Prime 239807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (2447, 1)]) (.cons p2 (.cons p7 (.cons p2447 .nil))) (by decide +kernel)
private theorem p46522559 : Nat.Prime 46522559 :=
  certified_prime (a:=13) (f:=[(2, 1), (97, 1), (239807, 1)]) (.cons p2 (.cons p97 (.cons p239807 .nil))) (by decide +kernel)
private theorem p93045119 : Nat.Prime 93045119 :=
  certified_prime (a:=13) (f:=[(2, 1), (46522559, 1)]) (.cons p2 (.cons p46522559 .nil)) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p93045509 : Nat.Prime 93045509 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (31, 1), (73, 1), (541, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p73 (.cons p541 .nil))))) (by decide +kernel)
private theorem row2410 : Covered 2410 2411 :=
  one (certified_pair (j:=2410) (d:=195) p93045119 p93045509 (by decide +kernel))
private theorem p1605547 : Nat.Prime 1605547 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (191, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p467 .nil)))) (by decide +kernel)
private theorem p93121727 : Nat.Prime 93121727 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1605547, 1)]) (.cons p2 (.cons p29 (.cons p1605547 .nil))) (by decide +kernel)
private theorem p3325831 : Nat.Prime 3325831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (59, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p1879 .nil))))) (by decide +kernel)
private theorem p93123269 : Nat.Prime 93123269 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3325831, 1)]) (.cons p2 (.cons p7 (.cons p3325831 .nil))) (by decide +kernel)
private theorem row2411 : Covered 2411 2412 :=
  one (certified_pair (j:=2411) (d:=771) p93121727 p93123269 (by decide +kernel))
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p93199471 : Nat.Prime 93199471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (13, 1), (4877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p4877 .nil)))))) (by decide +kernel)
private theorem p337681 : Nat.Prime 337681 :=
  certified_prime (a:=31) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p67 .nil))))) (by decide +kernel)
private theorem p93199957 : Nat.Prime 93199957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (337681, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p337681 .nil)))) (by decide +kernel)
private theorem row2412 : Covered 2412 2413 :=
  one (certified_pair (j:=2412) (d:=243) p93199471 p93199957 (by decide +kernel))
private theorem p24967 : Nat.Prime 24967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p93276713 : Nat.Prime 93276713 :=
  certified_prime (a:=3) (f:=[(2, 3), (467, 1), (24967, 1)]) (.cons p2 (.cons p467 (.cons p24967 .nil))) (by decide +kernel)
private theorem p9829 : Nat.Prime 9829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p93277211 : Nat.Prime 93277211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (73, 1), (9829, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73 (.cons p9829 .nil))))) (by decide +kernel)
private theorem row2413 : Covered 2413 2414 :=
  one (certified_pair (j:=2413) (d:=249) p93276713 p93277211 (by decide +kernel))
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p93353633 : Nat.Prime 93353633 :=
  certified_prime (a:=3) (f:=[(2, 5), (1069, 1), (2729, 1)]) (.cons p2 (.cons p1069 (.cons p2729 .nil))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p93354851 : Nat.Prime 93354851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1259, 1), (1483, 1)]) (.cons p2 (.cons p5 (.cons p1259 (.cons p1483 .nil)))) (by decide +kernel)
private theorem row2414 : Covered 2414 2415 :=
  one (certified_pair (j:=2414) (d:=609) p93353633 p93354851 (by decide +kernel))
private theorem p93431509 : Nat.Prime 93431509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1787, 1), (4357, 1)]) (.cons p2 (.cons p3 (.cons p1787 (.cons p4357 .nil)))) (by decide +kernel)
private theorem p16871 : Nat.Prime 16871 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p241 .nil)))) (by decide +kernel)
private theorem p93431599 : Nat.Prime 93431599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (71, 1), (16871, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p16871 .nil))))) (by decide +kernel)
private theorem row2415 : Covered 2415 2416 :=
  one (certified_pair (j:=2415) (d:=45) p93431509 p93431599 (by decide +kernel))
private theorem p436957 : Nat.Prime 436957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2801 .nil)))) (by decide +kernel)
private theorem p93508799 : Nat.Prime 93508799 :=
  certified_prime (a:=13) (f:=[(2, 1), (107, 1), (436957, 1)]) (.cons p2 (.cons p107 (.cons p436957 .nil))) (by decide +kernel)
private theorem p556601 : Nat.Prime 556601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3339607 : Nat.Prime 3339607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (556601, 1)]) (.cons p2 (.cons p3 (.cons p556601 .nil))) (by decide +kernel)
private theorem p93508997 : Nat.Prime 93508997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3339607, 1)]) (.cons p2 (.cons p7 (.cons p3339607 .nil))) (by decide +kernel)
private theorem row2416 : Covered 2416 2417 :=
  one (certified_pair (j:=2416) (d:=99) p93508799 p93508997 (by decide +kernel))
private theorem p267389 : Nat.Prime 267389 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (59, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p103 .nil)))) (by decide +kernel)
private theorem p93586151 : Nat.Prime 93586151 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 2), (7, 1), (267389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p267389 .nil)))) (by decide +kernel)
private theorem p93586397 : Nat.Prime 93586397 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (757, 1), (997, 1)]) (.cons p2 (.cons p31 (.cons p757 (.cons p997 .nil)))) (by decide +kernel)
private theorem row2417 : Covered 2417 2418 :=
  one (certified_pair (j:=2417) (d:=123) p93586151 p93586397 (by decide +kernel))
private theorem p93663091 : Nat.Prime 93663091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (59, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p59 (.cons p569 .nil)))))) (by decide +kernel)
private theorem p93664273 : Nat.Prime 93664273 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (13, 1), (367, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p367 (.cons p409 .nil))))) (by decide +kernel)
private theorem row2418 : Covered 2418 2419 :=
  one (certified_pair (j:=2418) (d:=591) p93663091 p93664273 (by decide +kernel))
private theorem p93741101 : Nat.Prime 93741101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (23, 1), (53, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p53 (.cons p769 .nil))))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p8539 : Nat.Prime 8539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p93741143 : Nat.Prime 93741143 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (499, 1), (8539, 1)]) (.cons p2 (.cons p11 (.cons p499 (.cons p8539 .nil)))) (by decide +kernel)
private theorem row2419 : Covered 2419 2420 :=
  one (certified_pair (j:=2419) (d:=21) p93741101 p93741143 (by decide +kernel))
private theorem p5413 : Nat.Prime 5413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p93818117 : Nat.Prime 93818117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (619, 1), (5413, 1)]) (.cons p2 (.cons p7 (.cons p619 (.cons p5413 .nil)))) (by decide +kernel)
private theorem p9949 : Nat.Prime 9949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p93819071 : Nat.Prime 93819071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (41, 1), (9949, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 (.cons p9949 .nil))))) (by decide +kernel)
private theorem row2420 : Covered 2420 2421 :=
  one (certified_pair (j:=2420) (d:=477) p93818117 p93819071 (by decide +kernel))
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p128273 : Nat.Prime 128273 :=
  certified_prime (a:=3) (f:=[(2, 4), (8017, 1)]) (.cons p2 (.cons p8017 .nil)) (by decide +kernel)
private theorem p15649307 : Nat.Prime 15649307 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (128273, 1)]) (.cons p2 (.cons p61 (.cons p128273 .nil))) (by decide +kernel)
private theorem p93895843 : Nat.Prime 93895843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (15649307, 1)]) (.cons p2 (.cons p3 (.cons p15649307 .nil))) (by decide +kernel)
private theorem p93896353 : Nat.Prime 93896353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (11, 1), (107, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 (.cons p277 .nil))))) (by decide +kernel)
private theorem row2421 : Covered 2421 2422 :=
  one (certified_pair (j:=2421) (d:=255) p93895843 p93896353 (by decide +kernel))
private theorem p93973049 : Nat.Prime 93973049 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (661, 1), (1367, 1)]) (.cons p2 (.cons p13 (.cons p661 (.cons p1367 .nil)))) (by decide +kernel)
private theorem p93974219 : Nat.Prime 93974219 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1019, 1), (3547, 1)]) (.cons p2 (.cons p13 (.cons p1019 (.cons p3547 .nil)))) (by decide +kernel)
private theorem row2422 : Covered 2422 2423 :=
  one (certified_pair (j:=2422) (d:=585) p93973049 p93974219 (by decide +kernel))
private theorem p199261 : Nat.Prime 199261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 5), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p94051193 : Nat.Prime 94051193 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (199261, 1)]) (.cons p2 (.cons p59 (.cons p199261 .nil))) (by decide +kernel)
private theorem p27581 : Nat.Prime 27581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p197 .nil)))) (by decide +kernel)
private theorem p94051211 : Nat.Prime 94051211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (27581, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p27581 .nil))))) (by decide +kernel)
private theorem row2423 : Covered 2423 2424 :=
  one (certified_pair (j:=2423) (d:=9) p94051193 p94051211 (by decide +kernel))
private theorem p64033 : Nat.Prime 64033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p94128511 : Nat.Prime 94128511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (64033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p64033 .nil))))) (by decide +kernel)
private theorem p46691 : Nat.Prime 46691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p2614697 : Nat.Prime 2614697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (46691, 1)]) (.cons p2 (.cons p7 (.cons p46691 .nil))) (by decide +kernel)
private theorem p94129093 : Nat.Prime 94129093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (2614697, 1)]) (.cons p2 (.cons p3 (.cons p2614697 .nil))) (by decide +kernel)
private theorem row2424 : Covered 2424 2425 :=
  one (certified_pair (j:=2424) (d:=291) p94128511 p94129093 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p278717 : Nat.Prime 278717 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (1181, 1)]) (.cons p2 (.cons p59 (.cons p1181 .nil))) (by decide +kernel)
private theorem p94206347 : Nat.Prime 94206347 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (278717, 1)]) (.cons p2 (.cons p13 (.cons p278717 .nil))) (by decide +kernel)
private theorem p94206521 : Nat.Prime 94206521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (17, 1), (31, 1), (41, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 (.cons p41 (.cons p109 .nil)))))) (by decide +kernel)
private theorem row2425 : Covered 2425 2426 :=
  one (certified_pair (j:=2425) (d:=87) p94206347 p94206521 (by decide +kernel))
private theorem p1309501 : Nat.Prime 1309501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 3), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p23571019 : Nat.Prime 23571019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1309501, 1)]) (.cons p2 (.cons p3 (.cons p1309501 .nil))) (by decide +kernel)
private theorem p94284077 : Nat.Prime 94284077 :=
  certified_prime (a:=2) (f:=[(2, 2), (23571019, 1)]) (.cons p2 (.cons p23571019 .nil)) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p94284119 : Nat.Prime 94284119 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (1297, 1), (1913, 1)]) (.cons p2 (.cons p19 (.cons p1297 (.cons p1913 .nil)))) (by decide +kernel)
private theorem row2426 : Covered 2426 2427 :=
  one (certified_pair (j:=2426) (d:=21) p94284077 p94284119 (by decide +kernel))
private theorem p8713 : Nat.Prime 8713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p94361791 : Nat.Prime 94361791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 2), (8713, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p8713 .nil))))) (by decide +kernel)
private theorem p94361797 : Nat.Prime 94361797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1619, 2)]) (.cons p2 (.cons p3 (.cons p1619 .nil))) (by decide +kernel)
private theorem row2427 : Covered 2427 2428 :=
  one (certified_pair (j:=2427) (d:=3) p94361791 p94361797 (by decide +kernel))
private theorem p30269 : Nat.Prime 30269 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1816141 : Nat.Prime 1816141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (30269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p30269 .nil)))) (by decide +kernel)
private theorem p94439333 : Nat.Prime 94439333 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1816141, 1)]) (.cons p2 (.cons p13 (.cons p1816141 .nil))) (by decide +kernel)
private theorem p104933 : Nat.Prime 104933 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (709, 1)]) (.cons p2 (.cons p37 (.cons p709 .nil))) (by decide +kernel)
private theorem p9443971 : Nat.Prime 9443971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (104933, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p104933 .nil)))) (by decide +kernel)
private theorem p94439711 : Nat.Prime 94439711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (9443971, 1)]) (.cons p2 (.cons p5 (.cons p9443971 .nil))) (by decide +kernel)
private theorem row2428 : Covered 2428 2429 :=
  one (certified_pair (j:=2428) (d:=189) p94439333 p94439711 (by decide +kernel))
private theorem p30509 : Nat.Prime 30509 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (263, 1)]) (.cons p2 (.cons p29 (.cons p263 .nil))) (by decide +kernel)
private theorem p94516883 : Nat.Prime 94516883 :=
  certified_prime (a:=2) (f:=[(2, 1), (1549, 1), (30509, 1)]) (.cons p2 (.cons p1549 (.cons p30509 .nil))) (by decide +kernel)
private theorem p118147 : Nat.Prime 118147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p97 .nil))))) (by decide +kernel)
private theorem p1181471 : Nat.Prime 1181471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (118147, 1)]) (.cons p2 (.cons p5 (.cons p118147 .nil))) (by decide +kernel)
private theorem p94517681 : Nat.Prime 94517681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1181471, 1)]) (.cons p2 (.cons p5 (.cons p1181471 .nil))) (by decide +kernel)
private theorem row2429 : Covered 2429 2430 :=
  one (certified_pair (j:=2429) (d:=399) p94516883 p94517681 (by decide +kernel))
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p94594429 : Nat.Prime 94594429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (241, 1), (10903, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p10903 .nil)))) (by decide +kernel)
private theorem p94595719 : Nat.Prime 94595719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (19, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 (.cons p367 .nil)))))) (by decide +kernel)
private theorem row2430 : Covered 2430 2431 :=
  one (certified_pair (j:=2430) (d:=645) p94594429 p94595719 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2958521 : Nat.Prime 2958521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (1999, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1999 .nil)))) (by decide +kernel)
private theorem p94672673 : Nat.Prime 94672673 :=
  certified_prime (a:=3) (f:=[(2, 5), (2958521, 1)]) (.cons p2 (.cons p2958521 .nil)) (by decide +kernel)
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p167267 : Nat.Prime 167267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (7603, 1)]) (.cons p2 (.cons p11 (.cons p7603 .nil))) (by decide +kernel)
private theorem p94673123 : Nat.Prime 94673123 :=
  certified_prime (a:=2) (f:=[(2, 1), (283, 1), (167267, 1)]) (.cons p2 (.cons p283 (.cons p167267 .nil))) (by decide +kernel)
private theorem row2431 : Covered 2431 2432 :=
  one (certified_pair (j:=2431) (d:=225) p94672673 p94673123 (by decide +kernel))
private theorem p4306849 : Nat.Prime 4306849 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (13, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p94750679 : Nat.Prime 94750679 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (4306849, 1)]) (.cons p2 (.cons p11 (.cons p4306849 .nil))) (by decide +kernel)
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p94750829 : Nat.Prime 94750829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3163, 1), (7489, 1)]) (.cons p2 (.cons p3163 (.cons p7489 .nil))) (by decide +kernel)
private theorem row2432 : Covered 2432 2433 :=
  one (certified_pair (j:=2432) (d:=75) p94750679 p94750829 (by decide +kernel))
private theorem p94828621 : Nat.Prime 94828621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (193, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p193 (.cons p431 .nil)))))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p63473 : Nat.Prime 63473 :=
  certified_prime (a:=3) (f:=[(2, 4), (3967, 1)]) (.cons p2 (.cons p3967 .nil)) (by decide +kernel)
private theorem p94828663 : Nat.Prime 94828663 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (83, 1), (63473, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p63473 .nil)))) (by decide +kernel)
private theorem row2433 : Covered 2433 2434 :=
  one (certified_pair (j:=2433) (d:=21) p94828621 p94828663 (by decide +kernel))
private theorem p94906421 : Nat.Prime 94906421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (139, 1), (4877, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p139 (.cons p4877 .nil))))) (by decide +kernel)
private theorem p116593 : Nat.Prime 116593 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p347 .nil)))) (by decide +kernel)
private theorem p94906703 : Nat.Prime 94906703 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (37, 1), (116593, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p116593 .nil)))) (by decide +kernel)
private theorem row2434 : Covered 2434 2435 :=
  one (certified_pair (j:=2434) (d:=141) p94906421 p94906703 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p778559 : Nat.Prime 778559 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (43, 1), (823, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p823 .nil)))) (by decide +kernel)
private theorem p94984199 : Nat.Prime 94984199 :=
  certified_prime (a:=7) (f:=[(2, 1), (61, 1), (778559, 1)]) (.cons p2 (.cons p61 (.cons p778559 .nil))) (by decide +kernel)
private theorem p354421 : Nat.Prime 354421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p179 .nil))))) (by decide +kernel)
private theorem p94984829 : Nat.Prime 94984829 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (354421, 1)]) (.cons p2 (.cons p67 (.cons p354421 .nil))) (by decide +kernel)
private theorem row2435 : Covered 2435 2436 :=
  one (certified_pair (j:=2435) (d:=315) p94984199 p94984829 (by decide +kernel))
private theorem p6949 : Nat.Prime 6949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p7921861 : Nat.Prime 7921861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (6949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p6949 .nil))))) (by decide +kernel)
private theorem p95062333 : Nat.Prime 95062333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7921861, 1)]) (.cons p2 (.cons p3 (.cons p7921861 .nil))) (by decide +kernel)
private theorem p277961 : Nat.Prime 277961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (6949, 1)]) (.cons p2 (.cons p5 (.cons p6949 .nil))) (by decide +kernel)
private theorem p95062663 : Nat.Prime 95062663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (277961, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p277961 .nil)))) (by decide +kernel)
private theorem row2436 : Covered 2436 2437 :=
  one (certified_pair (j:=2436) (d:=165) p95062333 p95062663 (by decide +kernel))
private theorem p94573 : Nat.Prime 94573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (37, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 .nil)))) (by decide +kernel)
private theorem p95140439 : Nat.Prime 95140439 :=
  certified_prime (a:=7) (f:=[(2, 1), (503, 1), (94573, 1)]) (.cons p2 (.cons p503 (.cons p94573 .nil))) (by decide +kernel)
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p95140589 : Nat.Prime 95140589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3643, 1), (6529, 1)]) (.cons p2 (.cons p3643 (.cons p6529 .nil))) (by decide +kernel)
private theorem row2437 : Covered 2437 2438 :=
  one (certified_pair (j:=2437) (d:=75) p95140439 p95140589 (by decide +kernel))
private theorem p95218421 : Nat.Prime 95218421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (443, 1), (977, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p443 (.cons p977 .nil))))) (by decide +kernel)
private theorem p47609351 : Nat.Prime 47609351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (17, 1), (79, 1), (709, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p79 (.cons p709 .nil))))) (by decide +kernel)
private theorem p95218703 : Nat.Prime 95218703 :=
  certified_prime (a:=5) (f:=[(2, 1), (47609351, 1)]) (.cons p2 (.cons p47609351 .nil)) (by decide +kernel)
private theorem row2438 : Covered 2438 2439 :=
  one (certified_pair (j:=2438) (d:=141) p95218421 p95218703 (by decide +kernel))
private theorem p37997 : Nat.Prime 37997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p59 .nil)))) (by decide +kernel)
private theorem p95296477 : Nat.Prime 95296477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (37997, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p37997 .nil))))) (by decide +kernel)
private theorem p481297 : Nat.Prime 481297 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (37, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p271 .nil)))) (by decide +kernel)
private theorem p95296807 : Nat.Prime 95296807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (481297, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p481297 .nil)))) (by decide +kernel)
private theorem row2439 : Covered 2439 2440 :=
  one (certified_pair (j:=2439) (d:=165) p95296477 p95296807 (by decide +kernel))
private theorem p17827 : Nat.Prime 17827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p95374451 : Nat.Prime 95374451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (107, 1), (17827, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p17827 .nil)))) (by decide +kernel)
private theorem p8779 : Nat.Prime 8779 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p95375057 : Nat.Prime 95375057 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (97, 1), (8779, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p8779 .nil)))) (by decide +kernel)
private theorem row2440 : Covered 2440 2441 :=
  one (certified_pair (j:=2440) (d:=303) p95374451 p95375057 (by decide +kernel))
private theorem p1015453 : Nat.Prime 1015453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (67, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p421 .nil)))) (by decide +kernel)
private theorem p95452583 : Nat.Prime 95452583 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (1015453, 1)]) (.cons p2 (.cons p47 (.cons p1015453 .nil))) (by decide +kernel)
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p95453213 : Nat.Prime 95453213 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (89, 1), (5059, 1)]) (.cons p2 (.cons p53 (.cons p89 (.cons p5059 .nil)))) (by decide +kernel)
private theorem row2441 : Covered 2441 2442 :=
  one (certified_pair (j:=2441) (d:=315) p95452583 p95453213 (by decide +kernel))
private theorem p95529871 : Nat.Prime 95529871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (311, 1), (3413, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 (.cons p3413 .nil))))) (by decide +kernel)
private theorem p47387 : Nat.Prime 47387 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1137289 : Nat.Prime 1137289 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (47387, 1)]) (.cons p2 (.cons p3 (.cons p47387 .nil))) (by decide +kernel)
private theorem p95532277 : Nat.Prime 95532277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1137289, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1137289 .nil)))) (by decide +kernel)
private theorem row2442 : Covered 2442 2443 :=
  one (certified_pair (j:=2442) (d:=1203) p95529871 p95532277 (by decide +kernel))
private theorem p5779 : Nat.Prime 5779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p127139 : Nat.Prime 127139 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (5779, 1)]) (.cons p2 (.cons p11 (.cons p5779 .nil))) (by decide +kernel)
private theorem p254279 : Nat.Prime 254279 :=
  certified_prime (a:=7) (f:=[(2, 1), (127139, 1)]) (.cons p2 (.cons p127139 .nil)) (by decide +kernel)
private theorem p508559 : Nat.Prime 508559 :=
  certified_prime (a:=7) (f:=[(2, 1), (254279, 1)]) (.cons p2 (.cons p254279 .nil)) (by decide +kernel)
private theorem p95609093 : Nat.Prime 95609093 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (508559, 1)]) (.cons p2 (.cons p47 (.cons p508559 .nil))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p95609471 : Nat.Prime 95609471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (827, 1), (1051, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p827 (.cons p1051 .nil))))) (by decide +kernel)
private theorem row2443 : Covered 2443 2444 :=
  one (certified_pair (j:=2443) (d:=189) p95609093 p95609471 (by decide +kernel))
private theorem p95687411 : Nat.Prime 95687411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (71, 1), (1481, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p71 (.cons p1481 .nil)))))) (by decide +kernel)
private theorem p5980477 : Nat.Prime 5980477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (8447, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p8447 .nil)))) (by decide +kernel)
private theorem p95687633 : Nat.Prime 95687633 :=
  certified_prime (a:=3) (f:=[(2, 4), (5980477, 1)]) (.cons p2 (.cons p5980477 .nil)) (by decide +kernel)
private theorem row2444 : Covered 2444 2445 :=
  one (certified_pair (j:=2444) (d:=111) p95687411 p95687633 (by decide +kernel))
private theorem p5320321 : Nat.Prime 5320321 :=
  certified_prime (a:=22) (f:=[(2, 7), (3, 1), (5, 1), (17, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p163 .nil))))) (by decide +kernel)
private theorem p95765779 : Nat.Prime 95765779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5320321, 1)]) (.cons p2 (.cons p3 (.cons p5320321 .nil))) (by decide +kernel)
private theorem p1995121 : Nat.Prime 1995121 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (17, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p163 .nil))))) (by decide +kernel)
private theorem p95765809 : Nat.Prime 95765809 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1995121, 1)]) (.cons p2 (.cons p3 (.cons p1995121 .nil))) (by decide +kernel)
private theorem row2445 : Covered 2445 2446 :=
  one (certified_pair (j:=2445) (d:=15) p95765779 p95765809 (by decide +kernel))
private theorem p5990251 : Nat.Prime 5990251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (7, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p163 .nil))))) (by decide +kernel)
private theorem p95844017 : Nat.Prime 95844017 :=
  certified_prime (a:=3) (f:=[(2, 4), (5990251, 1)]) (.cons p2 (.cons p5990251 .nil)) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p95844179 : Nat.Prime 95844179 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (103, 1), (6553, 1)]) (.cons p2 (.cons p71 (.cons p103 (.cons p6553 .nil)))) (by decide +kernel)
private theorem row2446 : Covered 2446 2447 :=
  one (certified_pair (j:=2446) (d:=81) p95844017 p95844179 (by decide +kernel))
private theorem p95922161 : Nat.Prime 95922161 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 1), (17, 1), (251, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p251 (.cons p281 .nil))))) (by decide +kernel)
private theorem p6211 : Nat.Prime 6211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4360123 : Nat.Prime 4360123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (6211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6211 .nil)))) (by decide +kernel)
private theorem p95922707 : Nat.Prime 95922707 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (4360123, 1)]) (.cons p2 (.cons p11 (.cons p4360123 .nil))) (by decide +kernel)
private theorem row2447 : Covered 2447 2448 :=
  one (certified_pair (j:=2447) (d:=273) p95922161 p95922707 (by decide +kernel))
private theorem p74419 : Nat.Prime 74419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p157 .nil)))) (by decide +kernel)
private theorem p96000511 : Nat.Prime 96000511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (74419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p74419 .nil))))) (by decide +kernel)
private theorem p80809 : Nat.Prime 80809 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p96001093 : Nat.Prime 96001093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (80809, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p80809 .nil)))) (by decide +kernel)
private theorem row2448 : Covered 2448 2449 :=
  one (certified_pair (j:=2448) (d:=291) p96000511 p96001093 (by decide +kernel))
private theorem p14461 : Nat.Prime 14461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p48039443 : Nat.Prime 48039443 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1), (14461, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p14461 .nil)))) (by decide +kernel)
private theorem p96078887 : Nat.Prime 96078887 :=
  certified_prime (a:=5) (f:=[(2, 1), (48039443, 1)]) (.cons p2 (.cons p48039443 .nil)) (by decide +kernel)
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p96079517 : Nat.Prime 96079517 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (863, 1), (2141, 1)]) (.cons p2 (.cons p13 (.cons p863 (.cons p2141 .nil)))) (by decide +kernel)
private theorem row2449 : Covered 2449 2450 :=
  one (certified_pair (j:=2449) (d:=315) p96078887 p96079517 (by decide +kernel))
private theorem p96157601 : Nat.Prime 96157601 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (7, 2), (11, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p223 .nil))))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p4370803 : Nat.Prime 4370803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (73, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p587 .nil))))) (by decide +kernel)
private theorem p96157667 : Nat.Prime 96157667 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (4370803, 1)]) (.cons p2 (.cons p11 (.cons p4370803 .nil))) (by decide +kernel)
private theorem row2450 : Covered 2450 2451 :=
  one (certified_pair (j:=2450) (d:=33) p96157601 p96157667 (by decide +kernel))
private theorem p486037 : Nat.Prime 486037 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (23, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p587 .nil)))) (by decide +kernel)
private theorem p96235327 : Nat.Prime 96235327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (486037, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p486037 .nil)))) (by decide +kernel)
private theorem p88129 : Nat.Prime 88129 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 4), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p96236869 : Nat.Prime 96236869 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (88129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p88129 .nil))))) (by decide +kernel)
private theorem row2451 : Covered 2451 2452 :=
  one (certified_pair (j:=2451) (d:=771) p96235327 p96236869 (by decide +kernel))
private theorem p96314531 : Nat.Prime 96314531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (13, 1), (179, 1), (4139, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p179 (.cons p4139 .nil))))) (by decide +kernel)
private theorem p96314657 : Nat.Prime 96314657 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (47, 1), (3767, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p3767 .nil)))) (by decide +kernel)
private theorem row2452 : Covered 2452 2453 :=
  one (certified_pair (j:=2452) (d:=63) p96314531 p96314657 (by decide +kernel))
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p678823 : Nat.Prime 678823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (4919, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p4919 .nil)))) (by decide +kernel)
private theorem p96392867 : Nat.Prime 96392867 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (678823, 1)]) (.cons p2 (.cons p71 (.cons p678823 .nil))) (by decide +kernel)
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p96393377 : Nat.Prime 96393377 :=
  certified_prime (a:=3) (f:=[(2, 5), (1103, 1), (2731, 1)]) (.cons p2 (.cons p1103 (.cons p2731 .nil))) (by decide +kernel)
private theorem row2453 : Covered 2453 2454 :=
  one (certified_pair (j:=2453) (d:=255) p96392867 p96393377 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p223313 : Nat.Prime 223313 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (821, 1)]) (.cons p2 (.cons p17 (.cons p821 .nil))) (by decide +kernel)
private theorem p96471217 : Nat.Prime 96471217 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (223313, 1)]) (.cons p2 (.cons p3 (.cons p223313 .nil))) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p62563 : Nat.Prime 62563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (10427, 1)]) (.cons p2 (.cons p3 (.cons p10427 .nil))) (by decide +kernel)
private theorem p96472147 : Nat.Prime 96472147 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1), (62563, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p62563 .nil)))) (by decide +kernel)
private theorem row2454 : Covered 2454 2455 :=
  one (certified_pair (j:=2454) (d:=465) p96471217 p96472147 (by decide +kernel))
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p96550247 : Nat.Prime 96550247 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (683, 1), (5437, 1)]) (.cons p2 (.cons p13 (.cons p683 (.cons p5437 .nil)))) (by decide +kernel)
private theorem p12539 : Nat.Prime 12539 :=
  certified_prime (a:=2) (f:=[(2, 1), (6269, 1)]) (.cons p2 (.cons p6269 .nil)) (by decide +kernel)
private theorem p96550301 : Nat.Prime 96550301 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (12539, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p12539 .nil))))) (by decide +kernel)
private theorem row2455 : Covered 2455 2456 :=
  one (certified_pair (j:=2455) (d:=27) p96550247 p96550301 (by decide +kernel))
private theorem p635711 : Nat.Prime 635711 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (151, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p421 .nil)))) (by decide +kernel)
private theorem p96628073 : Nat.Prime 96628073 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (635711, 1)]) (.cons p2 (.cons p19 (.cons p635711 .nil))) (by decide +kernel)
private theorem p8101 : Nat.Prime 8101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p97213 : Nat.Prime 97213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (8101, 1)]) (.cons p2 (.cons p3 (.cons p8101 .nil))) (by decide +kernel)
private theorem p96629723 : Nat.Prime 96629723 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (71, 1), (97213, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p97213 .nil)))) (by decide +kernel)
private theorem row2456 : Covered 2456 2457 :=
  one (certified_pair (j:=2456) (d:=825) p96628073 p96629723 (by decide +kernel))
private theorem p55579 : Nat.Prime 55579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p157 .nil)))) (by decide +kernel)
private theorem p96707461 : Nat.Prime 96707461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (55579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p55579 .nil))))) (by decide +kernel)
private theorem p767521 : Nat.Prime 767521 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p96707647 : Nat.Prime 96707647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (767521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p767521 .nil)))) (by decide +kernel)
private theorem row2457 : Covered 2457 2458 :=
  one (certified_pair (j:=2457) (d:=93) p96707461 p96707647 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p96786233 : Nat.Prime 96786233 :=
  certified_prime (a:=3) (f:=[(2, 3), (2521, 1), (4799, 1)]) (.cons p2 (.cons p2521 (.cons p4799 .nil))) (by decide +kernel)
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p96786251 : Nat.Prime 96786251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 4), (11, 1), (7039, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p7039 .nil)))) (by decide +kernel)
private theorem row2458 : Covered 2458 2459 :=
  one (certified_pair (j:=2458) (d:=9) p96786233 p96786251 (by decide +kernel))
private theorem p24216193 : Nat.Prime 24216193 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 3), (7, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p96864773 : Nat.Prime 96864773 :=
  certified_prime (a:=2) (f:=[(2, 2), (24216193, 1)]) (.cons p2 (.cons p24216193 .nil)) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p96865151 : Nat.Prime 96865151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (17, 1), (83, 1), (1373, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p83 (.cons p1373 .nil))))) (by decide +kernel)
private theorem row2459 : Covered 2459 2460 :=
  one (certified_pair (j:=2459) (d:=189) p96864773 p96865151 (by decide +kernel))
private theorem p5385761 : Nat.Prime 5385761 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (41, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p821 .nil)))) (by decide +kernel)
private theorem p96943699 : Nat.Prime 96943699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5385761, 1)]) (.cons p2 (.cons p3 (.cons p5385761 .nil))) (by decide +kernel)
private theorem p96943729 : Nat.Prime 96943729 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (109, 1), (2647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p2647 .nil))))) (by decide +kernel)
private theorem row2460 : Covered 2460 2461 :=
  one (certified_pair (j:=2460) (d:=15) p96943699 p96943729 (by decide +kernel))
private theorem p20749 : Nat.Prime 20749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p6930167 : Nat.Prime 6930167 :=
  certified_prime (a:=5) (f:=[(2, 1), (167, 1), (20749, 1)]) (.cons p2 (.cons p167 (.cons p20749 .nil))) (by decide +kernel)
private theorem p97022339 : Nat.Prime 97022339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (6930167, 1)]) (.cons p2 (.cons p7 (.cons p6930167 .nil))) (by decide +kernel)
private theorem p84221 : Nat.Prime 84221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4211, 1)]) (.cons p2 (.cons p5 (.cons p4211 .nil))) (by decide +kernel)
private theorem p1515979 : Nat.Prime 1515979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (84221, 1)]) (.cons p2 (.cons p3 (.cons p84221 .nil))) (by decide +kernel)
private theorem p97022657 : Nat.Prime 97022657 :=
  certified_prime (a:=3) (f:=[(2, 6), (1515979, 1)]) (.cons p2 (.cons p1515979 .nil)) (by decide +kernel)
private theorem row2461 : Covered 2461 2462 :=
  one (certified_pair (j:=2461) (d:=159) p97022339 p97022657 (by decide +kernel))
private theorem p145361 : Nat.Prime 145361 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p97101149 : Nat.Prime 97101149 :=
  certified_prime (a:=2) (f:=[(2, 2), (167, 1), (145361, 1)]) (.cons p2 (.cons p167 (.cons p145361 .nil))) (by decide +kernel)
private theorem p1277651 : Nat.Prime 1277651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (11, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p101 .nil))))) (by decide +kernel)
private theorem p48550739 : Nat.Prime 48550739 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1277651, 1)]) (.cons p2 (.cons p19 (.cons p1277651 .nil))) (by decide +kernel)
private theorem p97101479 : Nat.Prime 97101479 :=
  certified_prime (a:=13) (f:=[(2, 1), (48550739, 1)]) (.cons p2 (.cons p48550739 .nil)) (by decide +kernel)
private theorem row2462 : Covered 2462 2463 :=
  one (certified_pair (j:=2462) (d:=165) p97101149 p97101479 (by decide +kernel))
private theorem p10193 : Nat.Prime 10193 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p97180063 : Nat.Prime 97180063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (227, 1), (10193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 (.cons p10193 .nil))))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p1619671 : Nat.Prime 1619671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (4153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p4153 .nil))))) (by decide +kernel)
private theorem p97180261 : Nat.Prime 97180261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1619671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1619671 .nil)))) (by decide +kernel)
private theorem row2463 : Covered 2463 2464 :=
  one (certified_pair (j:=2463) (d:=99) p97180063 p97180261 (by decide +kernel))
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p1620973 : Nat.Prime 1620973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5003, 1)]) (.cons p2 (.cons p3 (.cons p5003 .nil))) (by decide +kernel)
private theorem p9725839 : Nat.Prime 9725839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1620973, 1)]) (.cons p2 (.cons p3 (.cons p1620973 .nil))) (by decide +kernel)
private theorem p97258391 : Nat.Prime 97258391 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (9725839, 1)]) (.cons p2 (.cons p5 (.cons p9725839 .nil))) (by decide +kernel)
private theorem p6857 : Nat.Prime 6857 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1)]) (.cons p2 (.cons p857 .nil)) (by decide +kernel)
private theorem p24314923 : Nat.Prime 24314923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1), (6857, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p6857 .nil)))) (by decide +kernel)
private theorem p97259693 : Nat.Prime 97259693 :=
  certified_prime (a:=2) (f:=[(2, 2), (24314923, 1)]) (.cons p2 (.cons p24314923 .nil)) (by decide +kernel)
private theorem row2464 : Covered 2464 2465 :=
  one (certified_pair (j:=2464) (d:=651) p97258391 p97259693 (by decide +kernel))
private theorem p97337621 : Nat.Prime 97337621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (151, 1), (167, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p167 (.cons p193 .nil))))) (by decide +kernel)
private theorem p21737 : Nat.Prime 21737 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p97338287 : Nat.Prime 97338287 :=
  certified_prime (a:=5) (f:=[(2, 1), (2239, 1), (21737, 1)]) (.cons p2 (.cons p2239 (.cons p21737 .nil))) (by decide +kernel)
private theorem row2465 : Covered 2465 2466 :=
  one (certified_pair (j:=2465) (d:=333) p97337621 p97338287 (by decide +kernel))
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p97416769 : Nat.Prime 97416769 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (83, 1), (6113, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p6113 .nil)))) (by decide +kernel)
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p257717 : Nat.Prime 257717 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (3391, 1)]) (.cons p2 (.cons p19 (.cons p3391 .nil))) (by decide +kernel)
private theorem p97417027 : Nat.Prime 97417027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (257717, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257717 .nil)))) (by decide +kernel)
private theorem row2466 : Covered 2466 2467 :=
  one (certified_pair (j:=2466) (d:=129) p97416769 p97417027 (by decide +kernel))
private theorem p9547 : Nat.Prime 9547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p57283 : Nat.Prime 57283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9547, 1)]) (.cons p2 (.cons p3 (.cons p9547 .nil))) (by decide +kernel)
private theorem p97495667 : Nat.Prime 97495667 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (37, 1), (57283, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p57283 .nil)))) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p97496081 : Nat.Prime 97496081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (23, 1), (4817, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p4817 .nil))))) (by decide +kernel)
private theorem row2467 : Covered 2467 2468 :=
  one (certified_pair (j:=2467) (d:=207) p97495667 p97496081 (by decide +kernel))
private theorem p7951 : Nat.Prime 7951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p938219 : Nat.Prime 938219 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (7951, 1)]) (.cons p2 (.cons p59 (.cons p7951 .nil))) (by decide +kernel)
private theorem p97574777 : Nat.Prime 97574777 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (938219, 1)]) (.cons p2 (.cons p13 (.cons p938219 .nil))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p21751 : Nat.Prime 21751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p97574987 : Nat.Prime 97574987 :=
  certified_prime (a:=2) (f:=[(2, 1), (2243, 1), (21751, 1)]) (.cons p2 (.cons p2243 (.cons p21751 .nil))) (by decide +kernel)
private theorem row2468 : Covered 2468 2469 :=
  one (certified_pair (j:=2468) (d:=105) p97574777 p97574987 (by decide +kernel))
private theorem p27917 : Nat.Prime 27917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (997, 1)]) (.cons p2 (.cons p7 (.cons p997 .nil))) (by decide +kernel)
private theorem p97653667 : Nat.Prime 97653667 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (53, 1), (27917, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p27917 .nil))))) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p97654177 : Nat.Prime 97654177 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (211, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p1607 .nil)))) (by decide +kernel)
private theorem row2469 : Covered 2469 2470 :=
  one (certified_pair (j:=2469) (d:=255) p97653667 p97654177 (by decide +kernel))
private theorem p581743 : Nat.Prime 581743 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 7), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p24433207 : Nat.Prime 24433207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (581743, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p581743 .nil)))) (by decide +kernel)
private theorem p97732829 : Nat.Prime 97732829 :=
  certified_prime (a:=2) (f:=[(2, 2), (24433207, 1)]) (.cons p2 (.cons p24433207 .nil)) (by decide +kernel)
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p456697 : Nat.Prime 456697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (6343, 1)]) (.cons p2 (.cons p3 (.cons p6343 .nil))) (by decide +kernel)
private theorem p97733159 : Nat.Prime 97733159 :=
  certified_prime (a:=17) (f:=[(2, 1), (107, 1), (456697, 1)]) (.cons p2 (.cons p107 (.cons p456697 .nil))) (by decide +kernel)
private theorem row2470 : Covered 2470 2471 :=
  one (certified_pair (j:=2470) (d:=165) p97732829 p97733159 (by decide +kernel))
private theorem p5827 : Nat.Prime 5827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p971 .nil))) (by decide +kernel)
private theorem p97812023 : Nat.Prime 97812023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (109, 1), (5827, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p109 (.cons p5827 .nil))))) (by decide +kernel)
private theorem p4075507 : Nat.Prime 4075507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (257, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p881 .nil)))) (by decide +kernel)
private theorem p24453043 : Nat.Prime 24453043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4075507, 1)]) (.cons p2 (.cons p3 (.cons p4075507 .nil))) (by decide +kernel)
private theorem p97812173 : Nat.Prime 97812173 :=
  certified_prime (a:=2) (f:=[(2, 2), (24453043, 1)]) (.cons p2 (.cons p24453043 .nil)) (by decide +kernel)
private theorem row2471 : Covered 2471 2472 :=
  one (certified_pair (j:=2471) (d:=75) p97812023 p97812173 (by decide +kernel))
private theorem p163151 : Nat.Prime 163151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (13, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p251 .nil)))) (by decide +kernel)
private theorem p97890601 : Nat.Prime 97890601 :=
  certified_prime (a:=33) (f:=[(2, 3), (3, 1), (5, 2), (163151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163151 .nil)))) (by decide +kernel)
private theorem p5438437 : Nat.Prime 5438437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (53, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p503 .nil))))) (by decide +kernel)
private theorem p97891867 : Nat.Prime 97891867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5438437, 1)]) (.cons p2 (.cons p3 (.cons p5438437 .nil))) (by decide +kernel)
private theorem row2472 : Covered 2472 2473 :=
  one (certified_pair (j:=2472) (d:=633) p97890601 p97891867 (by decide +kernel))
private theorem p2129791 : Nat.Prime 2129791 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (43, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p43 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p97970387 : Nat.Prime 97970387 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (2129791, 1)]) (.cons p2 (.cons p23 (.cons p2129791 .nil))) (by decide +kernel)
private theorem p197521 : Nat.Prime 197521 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p823 .nil)))) (by decide +kernel)
private theorem p97970417 : Nat.Prime 97970417 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (197521, 1)]) (.cons p2 (.cons p31 (.cons p197521 .nil))) (by decide +kernel)
private theorem row2473 : Covered 2473 2474 :=
  one (certified_pair (j:=2473) (d:=15) p97970387 p97970417 (by decide +kernel))
private theorem p304501 : Nat.Prime 304501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p98049323 : Nat.Prime 98049323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (304501, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p304501 .nil)))) (by decide +kernel)
private theorem p7589 : Nat.Prime 7589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p98049881 : Nat.Prime 98049881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (19, 1), (7589, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p7589 .nil))))) (by decide +kernel)
private theorem row2474 : Covered 2474 2475 :=
  one (certified_pair (j:=2474) (d:=279) p98049323 p98049881 (by decide +kernel))
private theorem p32579 : Nat.Prime 32579 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (13, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p98127949 : Nat.Prime 98127949 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (251, 1), (32579, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p32579 .nil)))) (by decide +kernel)
private theorem p10627 : Nat.Prime 10627 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p98129719 : Nat.Prime 98129719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (19, 1), (10627, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p10627 .nil)))) (by decide +kernel)
private theorem row2475 : Covered 2475 2476 :=
  one (certified_pair (j:=2475) (d:=885) p98127949 p98129719 (by decide +kernel))
private theorem p98208083 : Nat.Prime 98208083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (412639, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p412639 .nil)))) (by decide +kernel)
private theorem p26921 : Nat.Prime 26921 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p673 .nil))) (by decide +kernel)
private theorem p323053 : Nat.Prime 323053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (26921, 1)]) (.cons p2 (.cons p3 (.cons p26921 .nil))) (by decide +kernel)
private theorem p98208113 : Nat.Prime 98208113 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (323053, 1)]) (.cons p2 (.cons p19 (.cons p323053 .nil))) (by decide +kernel)
private theorem row2476 : Covered 2476 2477 :=
  one (certified_pair (j:=2476) (d:=15) p98208083 p98208113 (by decide +kernel))
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p60821 : Nat.Prime 60821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3041, 1)]) (.cons p2 (.cons p5 (.cons p3041 .nil))) (by decide +kernel)
private theorem p98286737 : Nat.Prime 98286737 :=
  certified_prime (a:=3) (f:=[(2, 4), (101, 1), (60821, 1)]) (.cons p2 (.cons p101 (.cons p60821 .nil))) (by decide +kernel)
private theorem p16519 : Nat.Prime 16519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p98288051 : Nat.Prime 98288051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (17, 1), (16519, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p16519 .nil))))) (by decide +kernel)
private theorem row2477 : Covered 2477 2478 :=
  one (certified_pair (j:=2477) (d:=657) p98286737 p98288051 (by decide +kernel))
private theorem p86743 : Nat.Prime 86743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (61, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p79 .nil)))) (by decide +kernel)
private theorem p98366563 : Nat.Prime 98366563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (86743, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p86743 .nil)))) (by decide +kernel)
private theorem p204931 : Nat.Prime 204931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p98366881 : Nat.Prime 98366881 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (204931, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p204931 .nil)))) (by decide +kernel)
private theorem row2478 : Covered 2478 2479 :=
  one (certified_pair (j:=2478) (d:=159) p98366563 p98366881 (by decide +kernel))
private theorem p104729 : Nat.Prime 104729 :=
  certified_prime (a:=12) (f:=[(2, 3), (13, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p209459 : Nat.Prime 209459 :=
  certified_prime (a:=2) (f:=[(2, 1), (104729, 1)]) (.cons p2 (.cons p104729 .nil)) (by decide +kernel)
private theorem p98445731 : Nat.Prime 98445731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (47, 1), (209459, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p209459 .nil)))) (by decide +kernel)
private theorem p109873 : Nat.Prime 109873 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 2), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p439493 : Nat.Prime 439493 :=
  certified_prime (a:=2) (f:=[(2, 2), (109873, 1)]) (.cons p2 (.cons p109873 .nil)) (by decide +kernel)
private theorem p98446433 : Nat.Prime 98446433 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (439493, 1)]) (.cons p2 (.cons p7 (.cons p439493 .nil))) (by decide +kernel)
private theorem row2479 : Covered 2479 2480 :=
  one (certified_pair (j:=2479) (d:=351) p98445731 p98446433 (by decide +kernel))
private theorem p12315671 : Nat.Prime 12315671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (239, 1), (5153, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p5153 .nil)))) (by decide +kernel)
private theorem p98525369 : Nat.Prime 98525369 :=
  certified_prime (a:=3) (f:=[(2, 3), (12315671, 1)]) (.cons p2 (.cons p12315671 .nil)) (by decide +kernel)
private theorem p49262789 : Nat.Prime 49262789 :=
  certified_prime (a:=2) (f:=[(2, 2), (173, 1), (257, 1), (277, 1)]) (.cons p2 (.cons p173 (.cons p257 (.cons p277 .nil)))) (by decide +kernel)
private theorem p98525579 : Nat.Prime 98525579 :=
  certified_prime (a:=2) (f:=[(2, 1), (49262789, 1)]) (.cons p2 (.cons p49262789 .nil)) (by decide +kernel)
private theorem row2480 : Covered 2480 2481 :=
  one (certified_pair (j:=2480) (d:=105) p98525369 p98525579 (by decide +kernel))
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p98604859 : Nat.Prime 98604859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1), (7741, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p7741 .nil))))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p98604937 : Nat.Prime 98604937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (421, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p3253 .nil)))) (by decide +kernel)
private theorem row2481 : Covered 2481 2482 :=
  one (certified_pair (j:=2481) (d:=39) p98604859 p98604937 (by decide +kernel))
private theorem p106801 : Nat.Prime 106801 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p4485643 : Nat.Prime 4485643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (106801, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p106801 .nil)))) (by decide +kernel)
private theorem p98684147 : Nat.Prime 98684147 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (4485643, 1)]) (.cons p2 (.cons p11 (.cons p4485643 .nil))) (by decide +kernel)
private theorem p94889 : Nat.Prime 94889 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (409, 1)]) (.cons p2 (.cons p29 (.cons p409 .nil))) (by decide +kernel)
private theorem p98684561 : Nat.Prime 98684561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (94889, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p94889 .nil)))) (by decide +kernel)
private theorem row2482 : Covered 2482 2483 :=
  one (certified_pair (j:=2482) (d:=207) p98684147 p98684561 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p4938151 : Nat.Prime 4938151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (4703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p4703 .nil))))) (by decide +kernel)
private theorem p49381511 : Nat.Prime 49381511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (4938151, 1)]) (.cons p2 (.cons p5 (.cons p4938151 .nil))) (by decide +kernel)
private theorem p98763023 : Nat.Prime 98763023 :=
  certified_prime (a:=5) (f:=[(2, 1), (49381511, 1)]) (.cons p2 (.cons p49381511 .nil)) (by decide +kernel)
private theorem p129953 : Nat.Prime 129953 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p131 .nil))) (by decide +kernel)
private theorem p259907 : Nat.Prime 259907 :=
  certified_prime (a:=2) (f:=[(2, 1), (129953, 1)]) (.cons p2 (.cons p129953 .nil)) (by decide +kernel)
private theorem p98764661 : Nat.Prime 98764661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (259907, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p259907 .nil)))) (by decide +kernel)
private theorem row2483 : Covered 2483 2484 :=
  one (certified_pair (j:=2483) (d:=819) p98763023 p98764661 (by decide +kernel))
private theorem p98843137 : Nat.Prime 98843137 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (7, 1), (29, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p317 .nil))))) (by decide +kernel)
private theorem p7673 : Nat.Prime 7673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p137 .nil))) (by decide +kernel)
private theorem p98843587 : Nat.Prime 98843587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (113, 1), (7673, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p113 (.cons p7673 .nil))))) (by decide +kernel)
private theorem row2484 : Covered 2484 2485 :=
  one (certified_pair (j:=2484) (d:=225) p98843137 p98843587 (by decide +kernel))
private theorem p25261 : Nat.Prime 25261 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p421 .nil)))) (by decide +kernel)
private theorem p98922077 : Nat.Prime 98922077 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1), (25261, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p25261 .nil)))) (by decide +kernel)
private theorem p39569 : Nat.Prime 39569 :=
  certified_prime (a:=3) (f:=[(2, 4), (2473, 1)]) (.cons p2 (.cons p2473 .nil)) (by decide +kernel)
private theorem p79139 : Nat.Prime 79139 :=
  certified_prime (a:=2) (f:=[(2, 1), (39569, 1)]) (.cons p2 (.cons p39569 .nil)) (by decide +kernel)
private theorem p98923751 : Nat.Prime 98923751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 4), (79139, 1)]) (.cons p2 (.cons p5 (.cons p79139 .nil))) (by decide +kernel)
private theorem row2485 : Covered 2485 2486 :=
  one (certified_pair (j:=2485) (d:=837) p98922077 p98923751 (by decide +kernel))
private theorem p64877 : Nat.Prime 64877 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (331, 1)]) (.cons p2 (.cons p7 (.cons p331 .nil))) (by decide +kernel)
private theorem p99002303 : Nat.Prime 99002303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (109, 1), (64877, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p64877 .nil)))) (by decide +kernel)
private theorem p217111 : Nat.Prime 217111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7237 .nil)))) (by decide +kernel)
private theorem p1302667 : Nat.Prime 1302667 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (217111, 1)]) (.cons p2 (.cons p3 (.cons p217111 .nil))) (by decide +kernel)
private theorem p99002693 : Nat.Prime 99002693 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1302667, 1)]) (.cons p2 (.cons p19 (.cons p1302667 .nil))) (by decide +kernel)
private theorem row2486 : Covered 2486 2487 :=
  one (certified_pair (j:=2486) (d:=195) p99002303 p99002693 (by decide +kernel))
private theorem p1179547 : Nat.Prime 1179547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (6779, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p6779 .nil)))) (by decide +kernel)
private theorem p99081949 : Nat.Prime 99081949 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (1179547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1179547 .nil)))) (by decide +kernel)
private theorem p203873 : Nat.Prime 203873 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p277 .nil))) (by decide +kernel)
private theorem p99082279 : Nat.Prime 99082279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (203873, 1)]) (.cons p2 (.cons p3 (.cons p203873 .nil))) (by decide +kernel)
private theorem row2487 : Covered 2487 2488 :=
  one (certified_pair (j:=2487) (d:=165) p99081949 p99082279 (by decide +kernel))
private theorem p44507 : Nat.Prime 44507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p99161597 : Nat.Prime 99161597 :=
  certified_prime (a:=2) (f:=[(2, 2), (557, 1), (44507, 1)]) (.cons p2 (.cons p557 (.cons p44507 .nil))) (by decide +kernel)
private theorem p597361 : Nat.Prime 597361 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (19, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p131 .nil))))) (by decide +kernel)
private theorem p99161927 : Nat.Prime 99161927 :=
  certified_prime (a:=7) (f:=[(2, 1), (83, 1), (597361, 1)]) (.cons p2 (.cons p83 (.cons p597361 .nil))) (by decide +kernel)
private theorem row2488 : Covered 2488 2489 :=
  one (certified_pair (j:=2488) (d:=165) p99161597 p99161927 (by decide +kernel))
private theorem p4962053 : Nat.Prime 4962053 :=
  certified_prime (a:=2) (f:=[(2, 2), (541, 1), (2293, 1)]) (.cons p2 (.cons p541 (.cons p2293 .nil))) (by decide +kernel)
private theorem p99241061 : Nat.Prime 99241061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4962053, 1)]) (.cons p2 (.cons p5 (.cons p4962053 .nil))) (by decide +kernel)
private theorem p23629 : Nat.Prime 23629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 .nil)))) (by decide +kernel)
private theorem p4962091 : Nat.Prime 4962091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23629 .nil))))) (by decide +kernel)
private theorem p49620911 : Nat.Prime 49620911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (4962091, 1)]) (.cons p2 (.cons p5 (.cons p4962091 .nil))) (by decide +kernel)
private theorem p99241823 : Nat.Prime 99241823 :=
  certified_prime (a:=5) (f:=[(2, 1), (49620911, 1)]) (.cons p2 (.cons p49620911 .nil)) (by decide +kernel)
private theorem row2489 : Covered 2489 2490 :=
  one (certified_pair (j:=2489) (d:=381) p99241061 p99241823 (by decide +kernel))
private theorem p636673 : Nat.Prime 636673 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p99320989 : Nat.Prime 99320989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (636673, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p636673 .nil)))) (by decide +kernel)
private theorem p99321319 : Nat.Prime 99321319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (73, 1), (131, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p131 (.cons p577 .nil))))) (by decide +kernel)
private theorem row2490 : Covered 2490 2491 :=
  one (certified_pair (j:=2490) (d:=165) p99320989 p99321319 (by decide +kernel))
private theorem p99400577 : Nat.Prime 99400577 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (227, 1), (311, 1)]) (.cons p2 (.cons p11 (.cons p227 (.cons p311 .nil)))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p39227 : Nat.Prime 39227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1783, 1)]) (.cons p2 (.cons p11 (.cons p1783 .nil))) (by decide +kernel)
private theorem p99401219 : Nat.Prime 99401219 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (181, 1), (39227, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p39227 .nil)))) (by decide +kernel)
private theorem row2491 : Covered 2491 2492 :=
  one (certified_pair (j:=2491) (d:=321) p99400577 p99401219 (by decide +kernel))
private theorem p5227 : Nat.Prime 5227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p407707 : Nat.Prime 407707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (5227, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5227 .nil)))) (by decide +kernel)
private theorem p99480509 : Nat.Prime 99480509 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (407707, 1)]) (.cons p2 (.cons p61 (.cons p407707 .nil))) (by decide +kernel)
private theorem p11657 : Nat.Prime 11657 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (47, 1)]) (.cons p2 (.cons p31 (.cons p47 .nil))) (by decide +kernel)
private theorem p99480839 : Nat.Prime 99480839 :=
  certified_prime (a:=31) (f:=[(2, 1), (17, 1), (251, 1), (11657, 1)]) (.cons p2 (.cons p17 (.cons p251 (.cons p11657 .nil)))) (by decide +kernel)
private theorem row2492 : Covered 2492 2493 :=
  one (certified_pair (j:=2492) (d:=165) p99480509 p99480839 (by decide +kernel))
private theorem p259271 : Nat.Prime 259271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (2357, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2357 .nil)))) (by decide +kernel)
private theorem p518543 : Nat.Prime 518543 :=
  certified_prime (a:=5) (f:=[(2, 1), (259271, 1)]) (.cons p2 (.cons p259271 .nil)) (by decide +kernel)
private theorem p99560257 : Nat.Prime 99560257 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (518543, 1)]) (.cons p2 (.cons p3 (.cons p518543 .nil))) (by decide +kernel)
private theorem p99560707 : Nat.Prime 99560707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (443, 1), (5351, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p443 (.cons p5351 .nil))))) (by decide +kernel)
private theorem row2493 : Covered 2493 2494 :=
  one (certified_pair (j:=2493) (d:=225) p99560257 p99560707 (by decide +kernel))
private theorem p177929 : Nat.Prime 177929 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (967, 1)]) (.cons p2 (.cons p23 (.cons p967 .nil))) (by decide +kernel)
private theorem p99640241 : Nat.Prime 99640241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (177929, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p177929 .nil)))) (by decide +kernel)
private theorem p49820201 : Nat.Prime 49820201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (17, 1), (14653, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p14653 .nil)))) (by decide +kernel)
private theorem p99640403 : Nat.Prime 99640403 :=
  certified_prime (a:=2) (f:=[(2, 1), (49820201, 1)]) (.cons p2 (.cons p49820201 .nil)) (by decide +kernel)
private theorem row2494 : Covered 2494 2495 :=
  one (certified_pair (j:=2494) (d:=81) p99640241 p99640403 (by decide +kernel))
private theorem p136603 : Nat.Prime 136603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7589, 1)]) (.cons p2 (.cons p3 (.cons p7589 .nil))) (by decide +kernel)
private theorem p99720191 : Nat.Prime 99720191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (73, 1), (136603, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p136603 .nil)))) (by decide +kernel)
private theorem p99720197 : Nat.Prime 99720197 :=
  certified_prime (a:=2) (f:=[(2, 2), (4993, 2)]) (.cons p2 (.cons p4993 .nil)) (by decide +kernel)
private theorem row2495 : Covered 2495 2496 :=
  one (certified_pair (j:=2495) (d:=3) p99720191 p99720197 (by decide +kernel))
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p99799993 : Nat.Prime 99799993 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (131, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p3527 .nil)))) (by decide +kernel)
private theorem p99800203 : Nat.Prime 99800203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (167, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p167 (.cons p967 .nil))))) (by decide +kernel)
private theorem row2496 : Covered 2496 2497 :=
  one (certified_pair (j:=2496) (d:=105) p99799993 p99800203 (by decide +kernel))
private theorem p16883 : Nat.Prime 16883 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (367, 1)]) (.cons p2 (.cons p23 (.cons p367 .nil))) (by decide +kernel)
private theorem p1722067 : Nat.Prime 1722067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (16883, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p16883 .nil)))) (by decide +kernel)
private theorem p99879887 : Nat.Prime 99879887 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1722067, 1)]) (.cons p2 (.cons p29 (.cons p1722067 .nil))) (by decide +kernel)
private theorem p81869 : Nat.Prime 81869 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (211, 1)]) (.cons p2 (.cons p97 (.cons p211 .nil))) (by decide +kernel)
private theorem p99880181 : Nat.Prime 99880181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (81869, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p81869 .nil)))) (by decide +kernel)
private theorem row2497 : Covered 2497 2498 :=
  one (certified_pair (j:=2497) (d:=147) p99879887 p99880181 (by decide +kernel))
private theorem p99959441 : Nat.Prime 99959441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (103, 1), (1733, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 (.cons p1733 .nil))))) (by decide +kernel)
private theorem p14563 : Nat.Prime 14563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p961159 : Nat.Prime 961159 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (14563, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14563 .nil)))) (by decide +kernel)
private theorem p3844637 : Nat.Prime 3844637 :=
  certified_prime (a:=2) (f:=[(2, 2), (961159, 1)]) (.cons p2 (.cons p961159 .nil)) (by decide +kernel)
private theorem p99960563 : Nat.Prime 99960563 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (3844637, 1)]) (.cons p2 (.cons p13 (.cons p3844637 .nil))) (by decide +kernel)
private theorem row2498 : Covered 2498 2499 :=
  one (certified_pair (j:=2498) (d:=561) p99959441 p99960563 (by decide +kernel))
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p17189 : Nat.Prime 17189 :=
  certified_prime (a:=2) (f:=[(2, 2), (4297, 1)]) (.cons p2 (.cons p4297 .nil)) (by decide +kernel)
private theorem p100039981 : Nat.Prime 100039981 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (97, 1), (17189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p17189 .nil))))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p617531 : Nat.Prime 617531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (1669, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p100040023 : Nat.Prime 100040023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (617531, 1)]) (.cons p2 (.cons p3 (.cons p617531 .nil))) (by decide +kernel)
private theorem row2499 : Covered 2499 2500 :=
  one (certified_pair (j:=2499) (d:=21) p100039981 p100040023 (by decide +kernel))
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p5005991 : Nat.Prime 5005991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (2677, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p2677 .nil))))) (by decide +kernel)
private theorem p100119821 : Nat.Prime 100119821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5005991, 1)]) (.cons p2 (.cons p5 (.cons p5005991 .nil))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p1065109 : Nat.Prime 1065109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (8069, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8069 .nil)))) (by decide +kernel)
private theorem p100120247 : Nat.Prime 100120247 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (1065109, 1)]) (.cons p2 (.cons p47 (.cons p1065109 .nil))) (by decide +kernel)
private theorem row2500 : Covered 2500 2501 :=
  one (certified_pair (j:=2500) (d:=213) p100119821 p100120247 (by decide +kernel))
private theorem p1926919 : Nat.Prime 1926919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p373 .nil))))) (by decide +kernel)
private theorem p100199789 : Nat.Prime 100199789 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1926919, 1)]) (.cons p2 (.cons p13 (.cons p1926919 .nil))) (by decide +kernel)
private theorem p1165121 : Nat.Prime 1165121 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (11, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p331 .nil)))) (by decide +kernel)
private theorem p100200407 : Nat.Prime 100200407 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (1165121, 1)]) (.cons p2 (.cons p43 (.cons p1165121 .nil))) (by decide +kernel)
private theorem row2501 : Covered 2501 2502 :=
  one (certified_pair (j:=2501) (d:=309) p100199789 p100200407 (by decide +kernel))
private theorem p100280029 : Nat.Prime 100280029 :=
  certified_prime (a:=35) (f:=[(2, 2), (3, 1), (29, 1), (53, 1), (5437, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p53 (.cons p5437 .nil))))) (by decide +kernel)
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p5571131 : Nat.Prime 5571131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (61, 1), (9133, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p9133 .nil)))) (by decide +kernel)
private theorem p100280359 : Nat.Prime 100280359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5571131, 1)]) (.cons p2 (.cons p3 (.cons p5571131 .nil))) (by decide +kernel)
private theorem row2502 : Covered 2502 2503 :=
  one (certified_pair (j:=2502) (d:=165) p100280029 p100280359 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p74231 : Nat.Prime 74231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p571 .nil)))) (by decide +kernel)
private theorem p100360313 : Nat.Prime 100360313 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (74231, 1)]) (.cons p2 (.cons p13 (.cons p74231 .nil))) (by decide +kernel)
private theorem p6607 : Nat.Prime 6607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p100360331 : Nat.Prime 100360331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (31, 1), (6607, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p6607 .nil))))) (by decide +kernel)
private theorem row2503 : Covered 2503 2504 :=
  one (certified_pair (j:=2503) (d:=9) p100360313 p100360331 (by decide +kernel))
private theorem p100440161 : Nat.Prime 100440161 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (41, 1), (61, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p61 (.cons p251 .nil))))) (by decide +kernel)
private theorem p34327 : Nat.Prime 34327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p100440803 : Nat.Prime 100440803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (19, 1), (34327, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p34327 .nil))))) (by decide +kernel)
private theorem row2504 : Covered 2504 2505 :=
  one (certified_pair (j:=2504) (d:=321) p100440161 p100440803 (by decide +kernel))
private theorem p100520509 : Nat.Prime 100520509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (107, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 (.cons p647 .nil))))) (by decide +kernel)
private theorem p18803 : Nat.Prime 18803 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p100520839 : Nat.Prime 100520839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1), (18803, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p18803 .nil)))) (by decide +kernel)
private theorem row2505 : Covered 2505 2506 :=
  one (certified_pair (j:=2505) (d:=165) p100520509 p100520839 (by decide +kernel))
private theorem p105673 : Nat.Prime 105673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p100600697 : Nat.Prime 100600697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (105673, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p105673 .nil)))) (by decide +kernel)
private theorem p17351 : Nat.Prime 17351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (347, 1)]) (.cons p2 (.cons p5 (.cons p347 .nil))) (by decide +kernel)
private theorem p100601099 : Nat.Prime 100601099 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (223, 1), (17351, 1)]) (.cons p2 (.cons p13 (.cons p223 (.cons p17351 .nil)))) (by decide +kernel)
private theorem row2506 : Covered 2506 2507 :=
  one (certified_pair (j:=2506) (d:=201) p100600697 p100601099 (by decide +kernel))
private theorem p100681121 : Nat.Prime 100681121 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (23, 1), (109, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p109 (.cons p251 .nil))))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p15971 : Nat.Prime 15971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1597, 1)]) (.cons p2 (.cons p5 (.cons p1597 .nil))) (by decide +kernel)
private theorem p50340593 : Nat.Prime 50340593 :=
  certified_prime (a:=3) (f:=[(2, 4), (197, 1), (15971, 1)]) (.cons p2 (.cons p197 (.cons p15971 .nil))) (by decide +kernel)
private theorem p100681187 : Nat.Prime 100681187 :=
  certified_prime (a:=2) (f:=[(2, 1), (50340593, 1)]) (.cons p2 (.cons p50340593 .nil)) (by decide +kernel)
private theorem row2507 : Covered 2507 2508 :=
  one (certified_pair (j:=2507) (d:=33) p100681121 p100681187 (by decide +kernel))
private theorem p2399081 : Nat.Prime 2399081 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (37, 1), (1621, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1621 .nil)))) (by decide +kernel)
private theorem p100761403 : Nat.Prime 100761403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2399081, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2399081 .nil)))) (by decide +kernel)
private theorem p5281 : Nat.Prime 5281 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p100761481 : Nat.Prime 100761481 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (53, 1), (5281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p5281 .nil))))) (by decide +kernel)
private theorem row2508 : Covered 2508 2509 :=
  one (certified_pair (j:=2508) (d:=39) p100761403 p100761481 (by decide +kernel))
private theorem p6302609 : Nat.Prime 6302609 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (157, 1), (193, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p193 .nil)))) (by decide +kernel)
private theorem p50420873 : Nat.Prime 50420873 :=
  certified_prime (a:=3) (f:=[(2, 3), (6302609, 1)]) (.cons p2 (.cons p6302609 .nil)) (by decide +kernel)
private theorem p100841747 : Nat.Prime 100841747 :=
  certified_prime (a:=2) (f:=[(2, 1), (50420873, 1)]) (.cons p2 (.cons p50420873 .nil)) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p100841777 : Nat.Prime 100841777 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (691, 1), (1303, 1)]) (.cons p2 (.cons p7 (.cons p691 (.cons p1303 .nil)))) (by decide +kernel)
private theorem row2509 : Covered 2509 2510 :=
  one (certified_pair (j:=2509) (d:=15) p100841747 p100841777 (by decide +kernel))
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p100921859 : Nat.Prime 100921859 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (83, 1), (11471, 1)]) (.cons p2 (.cons p53 (.cons p83 (.cons p11471 .nil)))) (by decide +kernel)
private theorem p100922369 : Nat.Prime 100922369 :=
  certified_prime (a:=3) (f:=[(2, 10), (67, 1), (1471, 1)]) (.cons p2 (.cons p67 (.cons p1471 .nil))) (by decide +kernel)
private theorem row2510 : Covered 2510 2511 :=
  one (certified_pair (j:=2510) (d:=255) p100921859 p100922369 (by decide +kernel))
private theorem p54833 : Nat.Prime 54833 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (149, 1)]) (.cons p2 (.cons p23 (.cons p149 .nil))) (by decide +kernel)
private theorem p101002387 : Nat.Prime 101002387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (307, 1), (54833, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p54833 .nil)))) (by decide +kernel)
private theorem p101002609 : Nat.Prime 101002609 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 2), (7, 1), (97, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p1033 .nil))))) (by decide +kernel)
private theorem row2511 : Covered 2511 2512 :=
  one (certified_pair (j:=2511) (d:=111) p101002387 p101002609 (by decide +kernel))
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p165709 : Nat.Prime 165709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4603, 1)]) (.cons p2 (.cons p3 (.cons p4603 .nil))) (by decide +kernel)
private theorem p101082491 : Nat.Prime 101082491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (61, 1), (165709, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p165709 .nil)))) (by decide +kernel)
private theorem p13931 : Nat.Prime 13931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p199 .nil)))) (by decide +kernel)
private theorem p101083337 : Nat.Prime 101083337 :=
  certified_prime (a:=3) (f:=[(2, 3), (907, 1), (13931, 1)]) (.cons p2 (.cons p907 (.cons p13931 .nil))) (by decide +kernel)
private theorem row2512 : Covered 2512 2513 :=
  one (certified_pair (j:=2512) (d:=423) p101082491 p101083337 (by decide +kernel))
private theorem p15733 : Nat.Prime 15733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p101163191 : Nat.Prime 101163191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (643, 1), (15733, 1)]) (.cons p2 (.cons p5 (.cons p643 (.cons p15733 .nil)))) (by decide +kernel)
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p101163533 : Nat.Prime 101163533 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (191, 1), (7789, 1)]) (.cons p2 (.cons p17 (.cons p191 (.cons p7789 .nil)))) (by decide +kernel)
private theorem row2513 : Covered 2513 2514 :=
  one (certified_pair (j:=2513) (d:=171) p101163191 p101163533 (by decide +kernel))
private theorem p101243557 : Nat.Prime 101243557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (79, 1), (97, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p97 (.cons p367 .nil))))) (by decide +kernel)
private theorem p843701 : Nat.Prime 843701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p59 .nil))))) (by decide +kernel)
private theorem p16874021 : Nat.Prime 16874021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (843701, 1)]) (.cons p2 (.cons p5 (.cons p843701 .nil))) (by decide +kernel)
private theorem p101244127 : Nat.Prime 101244127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (16874021, 1)]) (.cons p2 (.cons p3 (.cons p16874021 .nil))) (by decide +kernel)
private theorem row2514 : Covered 2514 2515 :=
  one (certified_pair (j:=2514) (d:=285) p101243557 p101244127 (by decide +kernel))
private theorem p5066207 : Nat.Prime 5066207 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1), (1993, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p1993 .nil)))) (by decide +kernel)
private theorem p101324141 : Nat.Prime 101324141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5066207, 1)]) (.cons p2 (.cons p5 (.cons p5066207 .nil))) (by decide +kernel)
private theorem p7237469 : Nat.Prime 7237469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (53, 1), (4877, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p4877 .nil)))) (by decide +kernel)
private theorem p101324567 : Nat.Prime 101324567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (7237469, 1)]) (.cons p2 (.cons p7 (.cons p7237469 .nil))) (by decide +kernel)
private theorem row2515 : Covered 2515 2516 :=
  one (certified_pair (j:=2515) (d:=213) p101324141 p101324567 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p12675587 : Nat.Prime 12675587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (53, 1), (1553, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 (.cons p1553 .nil))))) (by decide +kernel)
private theorem p101404697 : Nat.Prime 101404697 :=
  certified_prime (a:=3) (f:=[(2, 3), (12675587, 1)]) (.cons p2 (.cons p12675587 .nil)) (by decide +kernel)
private theorem p465161 : Nat.Prime 465161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p401 .nil)))) (by decide +kernel)
private theorem p101405099 : Nat.Prime 101405099 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (465161, 1)]) (.cons p2 (.cons p109 (.cons p465161 .nil))) (by decide +kernel)
private theorem row2516 : Covered 2516 2517 :=
  one (certified_pair (j:=2516) (d:=201) p101404697 p101405099 (by decide +kernel))
private theorem p27281 : Nat.Prime 27281 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1691423 : Nat.Prime 1691423 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (27281, 1)]) (.cons p2 (.cons p31 (.cons p27281 .nil))) (by decide +kernel)
private theorem p101485381 : Nat.Prime 101485381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1691423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1691423 .nil)))) (by decide +kernel)
private theorem p101485567 : Nat.Prime 101485567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (13, 1), (53, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p53 (.cons p167 .nil)))))) (by decide +kernel)
private theorem row2517 : Covered 2517 2518 :=
  one (certified_pair (j:=2517) (d:=93) p101485381 p101485567 (by decide +kernel))
private theorem p15241 : Nat.Prime 15241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p3627359 : Nat.Prime 3627359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (15241, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p15241 .nil)))) (by decide +kernel)
private theorem p7254719 : Nat.Prime 7254719 :=
  certified_prime (a:=17) (f:=[(2, 1), (3627359, 1)]) (.cons p2 (.cons p3627359 .nil)) (by decide +kernel)
private theorem p101566067 : Nat.Prime 101566067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (7254719, 1)]) (.cons p2 (.cons p7 (.cons p7254719 .nil))) (by decide +kernel)
private theorem p334099 : Nat.Prime 334099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p269 .nil)))) (by decide +kernel)
private theorem p101566097 : Nat.Prime 101566097 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (334099, 1)]) (.cons p2 (.cons p19 (.cons p334099 .nil))) (by decide +kernel)
private theorem row2518 : Covered 2518 2519 :=
  one (certified_pair (j:=2518) (d:=15) p101566067 p101566097 (by decide +kernel))
private theorem p101646641 : Nat.Prime 101646641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (487, 1), (2609, 1)]) (.cons p2 (.cons p5 (.cons p487 (.cons p2609 .nil)))) (by decide +kernel)
private theorem p50823401 : Nat.Prime 50823401 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 2), (163, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p101646803 : Nat.Prime 101646803 :=
  certified_prime (a:=2) (f:=[(2, 1), (50823401, 1)]) (.cons p2 (.cons p50823401 .nil)) (by decide +kernel)
private theorem row2519 : Covered 2519 2520 :=
  one (certified_pair (j:=2519) (d:=81) p101646641 p101646803 (by decide +kernel))
private theorem p101727391 : Nat.Prime 101727391 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (379, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p379 (.cons p389 .nil)))))) (by decide +kernel)
private theorem p101727397 : Nat.Prime 101727397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 4)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem row2520 : Covered 2520 2521 :=
  one (certified_pair (j:=2520) (d:=3) p101727391 p101727397 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p101807933 : Nat.Prime 101807933 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (107, 1), (3011, 1)]) (.cons p2 (.cons p79 (.cons p107 (.cons p3011 .nil)))) (by decide +kernel)
private theorem p8641 : Nat.Prime 8641 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p101808263 : Nat.Prime 101808263 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1), (8641, 1)]) (.cons p2 (.cons p43 (.cons p137 (.cons p8641 .nil)))) (by decide +kernel)
private theorem row2521 : Covered 2521 2522 :=
  one (certified_pair (j:=2521) (d:=165) p101807933 p101808263 (by decide +kernel))
private theorem p417577 : Nat.Prime 417577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (127, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p137 .nil)))) (by decide +kernel)
private theorem p101888789 : Nat.Prime 101888789 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (417577, 1)]) (.cons p2 (.cons p61 (.cons p417577 .nil))) (by decide +kernel)
private theorem p9029 : Nat.Prime 9029 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (61, 1)]) (.cons p2 (.cons p37 (.cons p61 .nil))) (by decide +kernel)
private theorem p18059 : Nat.Prime 18059 :=
  certified_prime (a:=2) (f:=[(2, 1), (9029, 1)]) (.cons p2 (.cons p9029 .nil)) (by decide +kernel)
private theorem p101888879 : Nat.Prime 101888879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (31, 1), (18059, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p31 (.cons p18059 .nil))))) (by decide +kernel)
private theorem row2522 : Covered 2522 2523 :=
  one (certified_pair (j:=2522) (d:=45) p101888789 p101888879 (by decide +kernel))
private theorem p75533 : Nat.Prime 75533 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (821, 1)]) (.cons p2 (.cons p23 (.cons p821 .nil))) (by decide +kernel)
private theorem p101969551 : Nat.Prime 101969551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (75533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p75533 .nil)))) (by decide +kernel)
private theorem p17029 : Nat.Prime 17029 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p101969653 : Nat.Prime 101969653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (499, 1), (17029, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p17029 .nil)))) (by decide +kernel)
private theorem row2523 : Covered 2523 2524 :=
  one (certified_pair (j:=2523) (d:=51) p101969551 p101969653 (by decide +kernel))
private theorem p248903 : Nat.Prime 248903 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (1283, 1)]) (.cons p2 (.cons p97 (.cons p1283 .nil))) (by decide +kernel)
private theorem p102050231 : Nat.Prime 102050231 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (41, 1), (248903, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p248903 .nil)))) (by decide +kernel)
private theorem p102050573 : Nat.Prime 102050573 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (71, 1), (131, 1), (211, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p131 (.cons p211 .nil))))) (by decide +kernel)
private theorem row2524 : Covered 2524 2525 :=
  one (certified_pair (j:=2524) (d:=171) p102050231 p102050573 (by decide +kernel))
private theorem p15451 : Nat.Prime 15451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p102131111 : Nat.Prime 102131111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (661, 1), (15451, 1)]) (.cons p2 (.cons p5 (.cons p661 (.cons p15451 .nil)))) (by decide +kernel)
private theorem p109583 : Nat.Prime 109583 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (293, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p293 .nil)))) (by decide +kernel)
private theorem p102131357 : Nat.Prime 102131357 :=
  certified_prime (a:=2) (f:=[(2, 2), (233, 1), (109583, 1)]) (.cons p2 (.cons p233 (.cons p109583 .nil))) (by decide +kernel)
private theorem row2525 : Covered 2525 2526 :=
  one (certified_pair (j:=2525) (d:=123) p102131111 p102131357 (by decide +kernel))
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p102212059 : Nat.Prime 102212059 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (19, 1), (4057, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p19 (.cons p4057 .nil)))))) (by decide +kernel)
private theorem p109201 : Nat.Prime 109201 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p102212137 : Nat.Prime 102212137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (109201, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109201 .nil)))) (by decide +kernel)
private theorem row2526 : Covered 2526 2527 :=
  one (certified_pair (j:=2526) (d:=39) p102212059 p102212137 (by decide +kernel))
private theorem p19381 : Nat.Prime 19381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p102292919 : Nat.Prime 102292919 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1), (19381, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p19381 .nil))))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p17921 : Nat.Prime 17921 :=
  certified_prime (a:=3) (f:=[(2, 9), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p102293069 : Nat.Prime 102293069 :=
  certified_prime (a:=2) (f:=[(2, 2), (1427, 1), (17921, 1)]) (.cons p2 (.cons p1427 (.cons p17921 .nil))) (by decide +kernel)
private theorem row2527 : Covered 2527 2528 :=
  one (certified_pair (j:=2527) (d:=75) p102292919 p102293069 (by decide +kernel))
private theorem p20089 : Nat.Prime 20089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p562493 : Nat.Prime 562493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (20089, 1)]) (.cons p2 (.cons p7 (.cons p20089 .nil))) (by decide +kernel)
private theorem p102373727 : Nat.Prime 102373727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (562493, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p562493 .nil)))) (by decide +kernel)
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p102374117 : Nat.Prime 102374117 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (37, 1), (4093, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p4093 .nil)))) (by decide +kernel)
private theorem row2528 : Covered 2528 2529 :=
  one (certified_pair (j:=2528) (d:=195) p102373727 p102374117 (by decide +kernel))
private theorem p54037 : Nat.Prime 54037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p102454153 : Nat.Prime 102454153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (79, 1), (54037, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p54037 .nil)))) (by decide +kernel)
private theorem p3415187 : Nat.Prime 3415187 :=
  certified_prime (a:=2) (f:=[(2, 1), (1153, 1), (1481, 1)]) (.cons p2 (.cons p1153 (.cons p1481 .nil))) (by decide +kernel)
private theorem p102455611 : Nat.Prime 102455611 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (3415187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3415187 .nil)))) (by decide +kernel)
private theorem row2529 : Covered 2529 2530 :=
  one (certified_pair (j:=2529) (d:=729) p102454153 p102455611 (by decide +kernel))
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p410143 : Nat.Prime 410143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (4021, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4021 .nil)))) (by decide +kernel)
private theorem p102535751 : Nat.Prime 102535751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 3), (410143, 1)]) (.cons p2 (.cons p5 (.cons p410143 .nil))) (by decide +kernel)
private theorem p102535997 : Nat.Prime 102535997 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (67, 1), (79, 1), (167, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p79 (.cons p167 .nil))))) (by decide +kernel)
private theorem row2530 : Covered 2530 2531 :=
  one (certified_pair (j:=2530) (d:=123) p102535751 p102535997 (by decide +kernel))
private theorem p272917 : Nat.Prime 272917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p102616793 : Nat.Prime 102616793 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (272917, 1)]) (.cons p2 (.cons p47 (.cons p272917 .nil))) (by decide +kernel)
private theorem p51308501 : Nat.Prime 51308501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (89, 1), (1153, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p102617003 : Nat.Prime 102617003 :=
  certified_prime (a:=2) (f:=[(2, 1), (51308501, 1)]) (.cons p2 (.cons p51308501 .nil)) (by decide +kernel)
private theorem row2531 : Covered 2531 2532 :=
  one (certified_pair (j:=2531) (d:=105) p102616793 p102617003 (by decide +kernel))
private theorem p6481 : Nat.Prime 6481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p102697927 : Nat.Prime 102697927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (139, 1), (6481, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p139 (.cons p6481 .nil))))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p22229 : Nat.Prime 22229 :=
  certified_prime (a:=2) (f:=[(2, 2), (5557, 1)]) (.cons p2 (.cons p5557 .nil)) (by decide +kernel)
private theorem p102697981 : Nat.Prime 102697981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (22229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p22229 .nil)))))) (by decide +kernel)
private theorem row2532 : Covered 2532 2533 :=
  one (certified_pair (j:=2532) (d:=27) p102697927 p102697981 (by decide +kernel))
private theorem p1167937 : Nat.Prime 1167937 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p79 .nil))))) (by decide +kernel)
private theorem p102778457 : Nat.Prime 102778457 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1167937, 1)]) (.cons p2 (.cons p11 (.cons p1167937 .nil))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p102779627 : Nat.Prime 102779627 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (773, 1), (3499, 1)]) (.cons p2 (.cons p19 (.cons p773 (.cons p3499 .nil)))) (by decide +kernel)
private theorem row2533 : Covered 2533 2534 :=
  one (certified_pair (j:=2533) (d:=585) p102778457 p102779627 (by decide +kernel))
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p102859871 : Nat.Prime 102859871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 2), (5563, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p5563 .nil)))) (by decide +kernel)
private theorem p71233 : Nat.Prime 71233 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p102860453 : Nat.Prime 102860453 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (71233, 1)]) (.cons p2 (.cons p19 (.cons p71233 .nil))) (by decide +kernel)
private theorem row2534 : Covered 2534 2535 :=
  one (certified_pair (j:=2534) (d:=291) p102859871 p102860453 (by decide +kernel))
private theorem p102941161 : Nat.Prime 102941161 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 3), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p33641 : Nat.Prime 33641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 2)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p17156911 : Nat.Prime 17156911 :=
  certified_prime (a:=26) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (33641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p33641 .nil))))) (by decide +kernel)
private theorem p102941467 : Nat.Prime 102941467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17156911, 1)]) (.cons p2 (.cons p3 (.cons p17156911 .nil))) (by decide +kernel)
private theorem row2535 : Covered 2535 2536 :=
  one (certified_pair (j:=2535) (d:=153) p102941161 p102941467 (by decide +kernel))
private theorem p613229 : Nat.Prime 613229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 2), (181, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p181 .nil)))) (by decide +kernel)
private theorem p25755619 : Nat.Prime 25755619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (613229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p613229 .nil)))) (by decide +kernel)
private theorem p103022477 : Nat.Prime 103022477 :=
  certified_prime (a:=2) (f:=[(2, 2), (25755619, 1)]) (.cons p2 (.cons p25755619 .nil)) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p19387 : Nat.Prime 19387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (359, 1)]) (.cons p2 (.cons p3 (.cons p359 .nil))) (by decide +kernel)
private theorem p103022519 : Nat.Prime 103022519 :=
  certified_prime (a:=13) (f:=[(2, 1), (2657, 1), (19387, 1)]) (.cons p2 (.cons p2657 (.cons p19387 .nil))) (by decide +kernel)
private theorem row2536 : Covered 2536 2537 :=
  one (certified_pair (j:=2536) (d:=21) p103022477 p103022519 (by decide +kernel))
private theorem p1718393 : Nat.Prime 1718393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (31, 1), (41, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p41 .nil)))) (by decide +kernel)
private theorem p10310359 : Nat.Prime 10310359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1718393, 1)]) (.cons p2 (.cons p3 (.cons p1718393 .nil))) (by decide +kernel)
private theorem p103103591 : Nat.Prime 103103591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (10310359, 1)]) (.cons p2 (.cons p5 (.cons p10310359 .nil))) (by decide +kernel)
private theorem p2343269 : Nat.Prime 2343269 :=
  certified_prime (a:=2) (f:=[(2, 2), (479, 1), (1223, 1)]) (.cons p2 (.cons p479 (.cons p1223 .nil))) (by decide +kernel)
private theorem p103103837 : Nat.Prime 103103837 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2343269, 1)]) (.cons p2 (.cons p11 (.cons p2343269 .nil))) (by decide +kernel)
private theorem row2537 : Covered 2537 2538 :=
  one (certified_pair (j:=2537) (d:=123) p103103591 p103103837 (by decide +kernel))
private theorem p74771 : Nat.Prime 74771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7477, 1)]) (.cons p2 (.cons p5 (.cons p7477 .nil))) (by decide +kernel)
private theorem p149543 : Nat.Prime 149543 :=
  certified_prime (a:=5) (f:=[(2, 1), (74771, 1)]) (.cons p2 (.cons p74771 .nil)) (by decide +kernel)
private theorem p103184671 : Nat.Prime 103184671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (149543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p149543 .nil))))) (by decide +kernel)
private theorem p318473 : Nat.Prime 318473 :=
  certified_prime (a:=10) (f:=[(2, 3), (7, 1), (11, 2), (47, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p103185253 : Nat.Prime 103185253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (318473, 1)]) (.cons p2 (.cons p3 (.cons p318473 .nil))) (by decide +kernel)
private theorem row2538 : Covered 2538 2539 :=
  one (certified_pair (j:=2538) (d:=291) p103184671 p103185253 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1053737 : Nat.Prime 1053737 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1), (1231, 1)]) (.cons p2 (.cons p107 (.cons p1231 .nil))) (by decide +kernel)
private theorem p103266227 : Nat.Prime 103266227 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (1053737, 1)]) (.cons p2 (.cons p7 (.cons p1053737 .nil))) (by decide +kernel)
private theorem p6454141 : Nat.Prime 6454141 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p127 .nil)))))) (by decide +kernel)
private theorem p103266257 : Nat.Prime 103266257 :=
  certified_prime (a:=3) (f:=[(2, 4), (6454141, 1)]) (.cons p2 (.cons p6454141 .nil)) (by decide +kernel)
private theorem row2539 : Covered 2539 2540 :=
  one (certified_pair (j:=2539) (d:=15) p103266227 p103266257 (by decide +kernel))
private theorem p2066951 : Nat.Prime 2066951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (67, 1), (617, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p617 .nil)))) (by decide +kernel)
private theorem p103347551 : Nat.Prime 103347551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (2066951, 1)]) (.cons p2 (.cons p5 (.cons p2066951 .nil))) (by decide +kernel)
private theorem p103347557 : Nat.Prime 103347557 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 2), (17, 2), (23, 2)]) (.cons p2 (.cons p13 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem row2540 : Covered 2540 2541 :=
  one (certified_pair (j:=2540) (d:=3) p103347551 p103347557 (by decide +kernel))
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p8619059 : Nat.Prime 8619059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (7793, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p7793 .nil)))) (by decide +kernel)
private theorem p103428709 : Nat.Prime 103428709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8619059, 1)]) (.cons p2 (.cons p3 (.cons p8619059 .nil))) (by decide +kernel)
private theorem p89317 : Nat.Prime 89317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (827, 1)]) (.cons p2 (.cons p3 (.cons p827 .nil))) (by decide +kernel)
private theorem p103429087 : Nat.Prime 103429087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (193, 1), (89317, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p89317 .nil)))) (by decide +kernel)
private theorem row2541 : Covered 2541 2542 :=
  one (certified_pair (j:=2541) (d:=189) p103428709 p103429087 (by decide +kernel))
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p616129 : Nat.Prime 616129 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (3209, 1)]) (.cons p2 (.cons p3 (.cons p3209 .nil))) (by decide +kernel)
private theorem p25877419 : Nat.Prime 25877419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (616129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p616129 .nil)))) (by decide +kernel)
private theorem p103509677 : Nat.Prime 103509677 :=
  certified_prime (a:=2) (f:=[(2, 2), (25877419, 1)]) (.cons p2 (.cons p25877419 .nil)) (by decide +kernel)
private theorem p10351087 : Nat.Prime 10351087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p31 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p103510871 : Nat.Prime 103510871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (10351087, 1)]) (.cons p2 (.cons p5 (.cons p10351087 .nil))) (by decide +kernel)
private theorem row2542 : Covered 2542 2543 :=
  one (certified_pair (j:=2542) (d:=597) p103509677 p103510871 (by decide +kernel))
private theorem p103591643 : Nat.Prime 103591643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (39569, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p39569 .nil))))) (by decide +kernel)
private theorem p2589793 : Nat.Prime 2589793 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (53, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p509 .nil)))) (by decide +kernel)
private theorem p103591721 : Nat.Prime 103591721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2589793, 1)]) (.cons p2 (.cons p5 (.cons p2589793 .nil))) (by decide +kernel)
private theorem row2543 : Covered 2543 2544 :=
  one (certified_pair (j:=2543) (d:=39) p103591643 p103591721 (by decide +kernel))
private theorem p103673113 : Nat.Prime 103673113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (313, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p313 (.cons p373 .nil))))) (by decide +kernel)
private theorem p314161 : Nat.Prime 314161 :=
  certified_prime (a:=37) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p103673131 : Nat.Prime 103673131 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (314161, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p314161 .nil))))) (by decide +kernel)
private theorem row2544 : Covered 2544 2545 :=
  one (certified_pair (j:=2544) (d:=9) p103673113 p103673131 (by decide +kernel))
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p43159 : Nat.Prime 43159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7193, 1)]) (.cons p2 (.cons p3 (.cons p7193 .nil))) (by decide +kernel)
private theorem p103754237 : Nat.Prime 103754237 :=
  certified_prime (a:=2) (f:=[(2, 2), (601, 1), (43159, 1)]) (.cons p2 (.cons p601 (.cons p43159 .nil))) (by decide +kernel)
private theorem p79811 : Nat.Prime 79811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p347 .nil)))) (by decide +kernel)
private theorem p159623 : Nat.Prime 159623 :=
  certified_prime (a:=5) (f:=[(2, 1), (79811, 1)]) (.cons p2 (.cons p79811 .nil)) (by decide +kernel)
private theorem p103754951 : Nat.Prime 103754951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (13, 1), (159623, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p159623 .nil)))) (by decide +kernel)
private theorem row2545 : Covered 2545 2546 :=
  one (certified_pair (j:=2545) (d:=357) p103754237 p103754951 (by decide +kernel))
private theorem p103836059 : Nat.Prime 103836059 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (311, 1), (1201, 1)]) (.cons p2 (.cons p139 (.cons p311 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p103836137 : Nat.Prime 103836137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (137, 1), (5573, 1)]) (.cons p2 (.cons p17 (.cons p137 (.cons p5573 .nil)))) (by decide +kernel)
private theorem row2546 : Covered 2546 2547 :=
  one (certified_pair (j:=2546) (d:=39) p103836059 p103836137 (by decide +kernel))
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1154639 : Nat.Prime 1154639 :=
  certified_prime (a:=13) (f:=[(2, 1), (167, 1), (3457, 1)]) (.cons p2 (.cons p167 (.cons p3457 .nil))) (by decide +kernel)
private theorem p103917511 : Nat.Prime 103917511 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (1154639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1154639 .nil)))) (by decide +kernel)
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p103917757 : Nat.Prime 103917757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (37, 1), (43, 1), (5443, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 (.cons p5443 .nil))))) (by decide +kernel)
private theorem row2547 : Covered 2547 2548 :=
  one (certified_pair (j:=2547) (d:=123) p103917511 p103917757 (by decide +kernel))
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p103999151 : Nat.Prime 103999151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (389, 1), (5347, 1)]) (.cons p2 (.cons p5 (.cons p389 (.cons p5347 .nil)))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p3714259 : Nat.Prime 3714259 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (281, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p2203 .nil)))) (by decide +kernel)
private theorem p103999253 : Nat.Prime 103999253 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (3714259, 1)]) (.cons p2 (.cons p7 (.cons p3714259 .nil))) (by decide +kernel)
private theorem row2548 : Covered 2548 2549 :=
  one (certified_pair (j:=2548) (d:=51) p103999151 p103999253 (by decide +kernel))
private theorem p84481 : Nat.Prime 84481 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2365469 : Nat.Prime 2365469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (84481, 1)]) (.cons p2 (.cons p7 (.cons p84481 .nil))) (by decide +kernel)
private theorem p104080637 : Nat.Prime 104080637 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2365469, 1)]) (.cons p2 (.cons p11 (.cons p2365469 .nil))) (by decide +kernel)
private theorem p98561 : Nat.Prime 98561 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p197123 : Nat.Prime 197123 :=
  certified_prime (a:=2) (f:=[(2, 1), (98561, 1)]) (.cons p2 (.cons p98561 .nil)) (by decide +kernel)
private theorem p4730953 : Nat.Prime 4730953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (197123, 1)]) (.cons p2 (.cons p3 (.cons p197123 .nil))) (by decide +kernel)
private theorem p104080967 : Nat.Prime 104080967 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4730953, 1)]) (.cons p2 (.cons p11 (.cons p4730953 .nil))) (by decide +kernel)
private theorem row2549 : Covered 2549 2550 :=
  one (certified_pair (j:=2549) (d:=165) p104080637 p104080967 (by decide +kernel))
private theorem p104162221 : Nat.Prime 104162221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (67, 1), (2879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p2879 .nil))))) (by decide +kernel)
private theorem p2480063 : Nat.Prime 2480063 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (31, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p31 (.cons p181 .nil))))) (by decide +kernel)
private theorem p104162647 : Nat.Prime 104162647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2480063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2480063 .nil)))) (by decide +kernel)
private theorem row2550 : Covered 2550 2551 :=
  one (certified_pair (j:=2550) (d:=213) p104162221 p104162647 (by decide +kernel))
private theorem p2369183 : Nat.Prime 2369183 :=
  certified_prime (a:=5) (f:=[(2, 1), (919, 1), (1289, 1)]) (.cons p2 (.cons p919 (.cons p1289 .nil))) (by decide +kernel)
private theorem p104244053 : Nat.Prime 104244053 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (2369183, 1)]) (.cons p2 (.cons p11 (.cons p2369183 .nil))) (by decide +kernel)
private theorem p2266177 : Nat.Prime 2266177 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (11, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p104244143 : Nat.Prime 104244143 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (2266177, 1)]) (.cons p2 (.cons p23 (.cons p2266177 .nil))) (by decide +kernel)
private theorem row2551 : Covered 2551 2552 :=
  one (certified_pair (j:=2551) (d:=45) p104244053 p104244143 (by decide +kernel))
private theorem p652033 : Nat.Prime 652033 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 2), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p104325281 : Nat.Prime 104325281 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (652033, 1)]) (.cons p2 (.cons p5 (.cons p652033 .nil))) (by decide +kernel)
private theorem p133069 : Nat.Prime 133069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p853 .nil)))) (by decide +kernel)
private theorem p532277 : Nat.Prime 532277 :=
  certified_prime (a:=2) (f:=[(2, 2), (133069, 1)]) (.cons p2 (.cons p133069 .nil)) (by decide +kernel)
private theorem p7451879 : Nat.Prime 7451879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (532277, 1)]) (.cons p2 (.cons p7 (.cons p532277 .nil))) (by decide +kernel)
private theorem p104326307 : Nat.Prime 104326307 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (7451879, 1)]) (.cons p2 (.cons p7 (.cons p7451879 .nil))) (by decide +kernel)
private theorem row2552 : Covered 2552 2553 :=
  one (certified_pair (j:=2552) (d:=513) p104325281 p104326307 (by decide +kernel))
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p104407423 : Nat.Prime 104407423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (557, 1), (4463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p557 (.cons p4463 .nil))))) (by decide +kernel)
private theorem p104407621 : Nat.Prime 104407621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (293, 1), (5939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 (.cons p5939 .nil))))) (by decide +kernel)
private theorem row2553 : Covered 2553 2554 :=
  one (certified_pair (j:=2553) (d:=99) p104407423 p104407621 (by decide +kernel))
private theorem p549943 : Nat.Prime 549943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (151, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p607 .nil)))) (by decide +kernel)
private theorem p104489171 : Nat.Prime 104489171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (19, 1), (549943, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p549943 .nil)))) (by decide +kernel)
private theorem p932941 : Nat.Prime 932941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (71, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p73 .nil))))) (by decide +kernel)
private theorem p104489393 : Nat.Prime 104489393 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (932941, 1)]) (.cons p2 (.cons p7 (.cons p932941 .nil))) (by decide +kernel)
private theorem row2554 : Covered 2554 2555 :=
  one (certified_pair (j:=2554) (d:=111) p104489171 p104489393 (by decide +kernel))
private theorem p104570909 : Nat.Prime 104570909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (53, 1), (1997, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p53 (.cons p1997 .nil))))) (by decide +kernel)
private theorem p13147 : Nat.Prime 13147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p313 .nil)))) (by decide +kernel)
private theorem p104571239 : Nat.Prime 104571239 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (97, 1), (13147, 1)]) (.cons p2 (.cons p41 (.cons p97 (.cons p13147 .nil)))) (by decide +kernel)
private theorem row2555 : Covered 2555 2556 :=
  one (certified_pair (j:=2555) (d:=165) p104570909 p104571239 (by decide +kernel))
private theorem p379177 : Nat.Prime 379177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (37, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p61 .nil))))) (by decide +kernel)
private theorem p17442143 : Nat.Prime 17442143 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (379177, 1)]) (.cons p2 (.cons p23 (.cons p379177 .nil))) (by decide +kernel)
private theorem p104652859 : Nat.Prime 104652859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17442143, 1)]) (.cons p2 (.cons p3 (.cons p17442143 .nil))) (by decide +kernel)
private theorem p1453513 : Nat.Prime 1453513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (71, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p853 .nil)))) (by decide +kernel)
private theorem p104652937 : Nat.Prime 104652937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1453513, 1)]) (.cons p2 (.cons p3 (.cons p1453513 .nil))) (by decide +kernel)
private theorem row2556 : Covered 2556 2557 :=
  one (certified_pair (j:=2556) (d:=39) p104652859 p104652937 (by decide +kernel))
private theorem p104734697 : Nat.Prime 104734697 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 2), (257, 1), (421, 1)]) (.cons p2 (.cons p11 (.cons p257 (.cons p421 .nil)))) (by decide +kernel)
private theorem p97883 : Nat.Prime 97883 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (449, 1)]) (.cons p2 (.cons p109 (.cons p449 .nil))) (by decide +kernel)
private theorem p104734811 : Nat.Prime 104734811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (107, 1), (97883, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p97883 .nil)))) (by decide +kernel)
private theorem row2557 : Covered 2557 2558 :=
  one (certified_pair (j:=2557) (d:=57) p104734697 p104734811 (by decide +kernel))
private theorem p4933 : Nat.Prime 4933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p3275513 : Nat.Prime 3275513 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (4933, 1)]) (.cons p2 (.cons p83 (.cons p4933 .nil))) (by decide +kernel)
private theorem p104816417 : Nat.Prime 104816417 :=
  certified_prime (a:=3) (f:=[(2, 5), (3275513, 1)]) (.cons p2 (.cons p3275513 .nil)) (by decide +kernel)
private theorem p10009 : Nat.Prime 10009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p40037 : Nat.Prime 40037 :=
  certified_prime (a:=2) (f:=[(2, 2), (10009, 1)]) (.cons p2 (.cons p10009 .nil)) (by decide +kernel)
private theorem p104816867 : Nat.Prime 104816867 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (40037, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p40037 .nil))))) (by decide +kernel)
private theorem row2558 : Covered 2558 2559 :=
  one (certified_pair (j:=2558) (d:=225) p104816417 p104816867 (by decide +kernel))
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p8741533 : Nat.Prime 8741533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (149, 1), (4889, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p4889 .nil)))) (by decide +kernel)
private theorem p104898397 : Nat.Prime 104898397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (8741533, 1)]) (.cons p2 (.cons p3 (.cons p8741533 .nil))) (by decide +kernel)
private theorem p71947 : Nat.Prime 71947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p571 .nil)))) (by decide +kernel)
private theorem p104898727 : Nat.Prime 104898727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 6), (71947, 1)]) (.cons p2 (.cons p3 (.cons p71947 .nil))) (by decide +kernel)
private theorem row2559 : Covered 2559 2560 :=
  one (certified_pair (j:=2559) (d:=165) p104898397 p104898727 (by decide +kernel))

theorem block2048 : Covered 2048 2560 :=
  (join (join (join (join (join (join (join (join (join row2048 row2049) (join row2050 row2051)) (join (join row2052 row2053) (join row2054 row2055))) (join (join (join row2056 row2057) (join row2058 row2059)) (join (join row2060 row2061) (join row2062 row2063)))) (join (join (join (join row2064 row2065) (join row2066 row2067)) (join (join row2068 row2069) (join row2070 row2071))) (join (join (join row2072 row2073) (join row2074 row2075)) (join (join row2076 row2077) (join row2078 row2079))))) (join (join (join (join (join row2080 row2081) (join row2082 row2083)) (join (join row2084 row2085) (join row2086 row2087))) (join (join (join row2088 row2089) (join row2090 row2091)) (join (join row2092 row2093) (join row2094 row2095)))) (join (join (join (join row2096 row2097) (join row2098 row2099)) (join (join row2100 row2101) (join row2102 row2103))) (join (join (join row2104 row2105) (join row2106 row2107)) (join (join row2108 row2109) (join row2110 row2111)))))) (join (join (join (join (join (join row2112 row2113) (join row2114 row2115)) (join (join row2116 row2117) (join row2118 row2119))) (join (join (join row2120 row2121) (join row2122 row2123)) (join (join row2124 row2125) (join row2126 row2127)))) (join (join (join (join row2128 row2129) (join row2130 row2131)) (join (join row2132 row2133) (join row2134 row2135))) (join (join (join row2136 row2137) (join row2138 row2139)) (join (join row2140 row2141) (join row2142 row2143))))) (join (join (join (join (join row2144 row2145) (join row2146 row2147)) (join (join row2148 row2149) (join row2150 row2151))) (join (join (join row2152 row2153) (join row2154 row2155)) (join (join row2156 row2157) (join row2158 row2159)))) (join (join (join (join row2160 row2161) (join row2162 row2163)) (join (join row2164 row2165) (join row2166 row2167))) (join (join (join row2168 row2169) (join row2170 row2171)) (join (join row2172 row2173) (join row2174 row2175))))))) (join (join (join (join (join (join (join row2176 row2177) (join row2178 row2179)) (join (join row2180 row2181) (join row2182 row2183))) (join (join (join row2184 row2185) (join row2186 row2187)) (join (join row2188 row2189) (join row2190 row2191)))) (join (join (join (join row2192 row2193) (join row2194 row2195)) (join (join row2196 row2197) (join row2198 row2199))) (join (join (join row2200 row2201) (join row2202 row2203)) (join (join row2204 row2205) (join row2206 row2207))))) (join (join (join (join (join row2208 row2209) (join row2210 row2211)) (join (join row2212 row2213) (join row2214 row2215))) (join (join (join row2216 row2217) (join row2218 row2219)) (join (join row2220 row2221) (join row2222 row2223)))) (join (join (join (join row2224 row2225) (join row2226 row2227)) (join (join row2228 row2229) (join row2230 row2231))) (join (join (join row2232 row2233) (join row2234 row2235)) (join (join row2236 row2237) (join row2238 row2239)))))) (join (join (join (join (join (join row2240 row2241) (join row2242 row2243)) (join (join row2244 row2245) (join row2246 row2247))) (join (join (join row2248 row2249) (join row2250 row2251)) (join (join row2252 row2253) (join row2254 row2255)))) (join (join (join (join row2256 row2257) (join row2258 row2259)) (join (join row2260 row2261) (join row2262 row2263))) (join (join (join row2264 row2265) (join row2266 row2267)) (join (join row2268 row2269) (join row2270 row2271))))) (join (join (join (join (join row2272 row2273) (join row2274 row2275)) (join (join row2276 row2277) (join row2278 row2279))) (join (join (join row2280 row2281) (join row2282 row2283)) (join (join row2284 row2285) (join row2286 row2287)))) (join (join (join (join row2288 row2289) (join row2290 row2291)) (join (join row2292 row2293) (join row2294 row2295))) (join (join (join row2296 row2297) (join row2298 row2299)) (join (join row2300 row2301) (join row2302 row2303)))))))) (join (join (join (join (join (join (join (join row2304 row2305) (join row2306 row2307)) (join (join row2308 row2309) (join row2310 row2311))) (join (join (join row2312 row2313) (join row2314 row2315)) (join (join row2316 row2317) (join row2318 row2319)))) (join (join (join (join row2320 row2321) (join row2322 row2323)) (join (join row2324 row2325) (join row2326 row2327))) (join (join (join row2328 row2329) (join row2330 row2331)) (join (join row2332 row2333) (join row2334 row2335))))) (join (join (join (join (join row2336 row2337) (join row2338 row2339)) (join (join row2340 row2341) (join row2342 row2343))) (join (join (join row2344 row2345) (join row2346 row2347)) (join (join row2348 row2349) (join row2350 row2351)))) (join (join (join (join row2352 row2353) (join row2354 row2355)) (join (join row2356 row2357) (join row2358 row2359))) (join (join (join row2360 row2361) (join row2362 row2363)) (join (join row2364 row2365) (join row2366 row2367)))))) (join (join (join (join (join (join row2368 row2369) (join row2370 row2371)) (join (join row2372 row2373) (join row2374 row2375))) (join (join (join row2376 row2377) (join row2378 row2379)) (join (join row2380 row2381) (join row2382 row2383)))) (join (join (join (join row2384 row2385) (join row2386 row2387)) (join (join row2388 row2389) (join row2390 row2391))) (join (join (join row2392 row2393) (join row2394 row2395)) (join (join row2396 row2397) (join row2398 row2399))))) (join (join (join (join (join row2400 row2401) (join row2402 row2403)) (join (join row2404 row2405) (join row2406 row2407))) (join (join (join row2408 row2409) (join row2410 row2411)) (join (join row2412 row2413) (join row2414 row2415)))) (join (join (join (join row2416 row2417) (join row2418 row2419)) (join (join row2420 row2421) (join row2422 row2423))) (join (join (join row2424 row2425) (join row2426 row2427)) (join (join row2428 row2429) (join row2430 row2431))))))) (join (join (join (join (join (join (join row2432 row2433) (join row2434 row2435)) (join (join row2436 row2437) (join row2438 row2439))) (join (join (join row2440 row2441) (join row2442 row2443)) (join (join row2444 row2445) (join row2446 row2447)))) (join (join (join (join row2448 row2449) (join row2450 row2451)) (join (join row2452 row2453) (join row2454 row2455))) (join (join (join row2456 row2457) (join row2458 row2459)) (join (join row2460 row2461) (join row2462 row2463))))) (join (join (join (join (join row2464 row2465) (join row2466 row2467)) (join (join row2468 row2469) (join row2470 row2471))) (join (join (join row2472 row2473) (join row2474 row2475)) (join (join row2476 row2477) (join row2478 row2479)))) (join (join (join (join row2480 row2481) (join row2482 row2483)) (join (join row2484 row2485) (join row2486 row2487))) (join (join (join row2488 row2489) (join row2490 row2491)) (join (join row2492 row2493) (join row2494 row2495)))))) (join (join (join (join (join (join row2496 row2497) (join row2498 row2499)) (join (join row2500 row2501) (join row2502 row2503))) (join (join (join row2504 row2505) (join row2506 row2507)) (join (join row2508 row2509) (join row2510 row2511)))) (join (join (join (join row2512 row2513) (join row2514 row2515)) (join (join row2516 row2517) (join row2518 row2519))) (join (join (join row2520 row2521) (join row2522 row2523)) (join (join row2524 row2525) (join row2526 row2527))))) (join (join (join (join (join row2528 row2529) (join row2530 row2531)) (join (join row2532 row2533) (join row2534 row2535))) (join (join (join row2536 row2537) (join row2538 row2539)) (join (join row2540 row2541) (join row2542 row2543)))) (join (join (join (join row2544 row2545) (join row2546 row2547)) (join (join row2548 row2549) (join row2550 row2551))) (join (join (join row2552 row2553) (join row2554 row2555)) (join (join row2556 row2557) (join row2558 row2559)))))))))

end Erdos470PrimePairs.Finite
