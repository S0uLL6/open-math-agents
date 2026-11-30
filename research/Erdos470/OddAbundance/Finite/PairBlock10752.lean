module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p1850204107 : Nat.Prime 1850204107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (2693, 1), (4241, 1)]) (.cons p2 (.cons p3 (.cons p2693 (.cons p4241 .nil)))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p15418369 : Nat.Prime 15418369 :=
  certified_prime (a:=13) (f:=[(2, 10), (3, 2), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p1850204281 : Nat.Prime 1850204281 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (15418369, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15418369 .nil)))) (by decide +kernel)
private theorem row10752 : Covered 10752 10753 :=
  one (certified_pair (j:=10752) (d:=87) p1850204107 p1850204281 (by decide +kernel))
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p974999 : Nat.Prime 974999 :=
  certified_prime (a:=7) (f:=[(2, 1), (103, 1), (4733, 1)]) (.cons p2 (.cons p103 (.cons p4733 .nil))) (by decide +kernel)
private theorem p1850548103 : Nat.Prime 1850548103 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (73, 1), (974999, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p974999 .nil)))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p1850548541 : Nat.Prime 1850548541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 2), (97, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p97 (.cons p179 .nil))))) (by decide +kernel)
private theorem row10753 : Covered 10753 10754 :=
  one (certified_pair (j:=10753) (d:=219) p1850548103 p1850548541 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11113 : Nat.Prime 11113 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p1850892377 : Nat.Prime 1850892377 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (191, 1), (11113, 1)]) (.cons p2 (.cons p109 (.cons p191 (.cons p11113 .nil)))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p17159 : Nat.Prime 17159 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (373, 1)]) (.cons p2 (.cons p23 (.cons p373 .nil))) (by decide +kernel)
private theorem p34319 : Nat.Prime 34319 :=
  certified_prime (a:=19) (f:=[(2, 1), (17159, 1)]) (.cons p2 (.cons p17159 .nil)) (by decide +kernel)
private theorem p6657887 : Nat.Prime 6657887 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (34319, 1)]) (.cons p2 (.cons p97 (.cons p34319 .nil))) (by decide +kernel)
private theorem p1850892587 : Nat.Prime 1850892587 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (6657887, 1)]) (.cons p2 (.cons p139 (.cons p6657887 .nil))) (by decide +kernel)
private theorem row10754 : Covered 10754 10755 :=
  one (certified_pair (j:=10754) (d:=105) p1850892377 p1850892587 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p59107 : Nat.Prime 59107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9851, 1)]) (.cons p2 (.cons p3 (.cons p9851 .nil))) (by decide +kernel)
private theorem p354643 : Nat.Prime 354643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59107, 1)]) (.cons p2 (.cons p3 (.cons p59107 .nil))) (by decide +kernel)
private theorem p1851236461 : Nat.Prime 1851236461 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (29, 1), (354643, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p354643 .nil))))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p23459 : Nat.Prime 23459 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (317, 1)]) (.cons p2 (.cons p37 (.cons p317 .nil))) (by decide +kernel)
private theorem p46919 : Nat.Prime 46919 :=
  certified_prime (a:=11) (f:=[(2, 1), (23459, 1)]) (.cons p2 (.cons p23459 .nil)) (by decide +kernel)
private theorem p2252113 : Nat.Prime 2252113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (46919, 1)]) (.cons p2 (.cons p3 (.cons p46919 .nil))) (by decide +kernel)
private theorem p1851236887 : Nat.Prime 1851236887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (2252113, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p2252113 .nil)))) (by decide +kernel)
private theorem row10755 : Covered 10755 10756 :=
  one (certified_pair (j:=10755) (d:=213) p1851236461 p1851236887 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p66109 : Nat.Prime 66109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p787 .nil)))) (by decide +kernel)
private theorem p462895219 : Nat.Prime 462895219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (389, 1), (66109, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p66109 .nil)))) (by decide +kernel)
private theorem p1851580877 : Nat.Prime 1851580877 :=
  certified_prime (a:=2) (f:=[(2, 2), (462895219, 1)]) (.cons p2 (.cons p462895219 .nil)) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p84162769 : Nat.Prime 84162769 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (31, 1), (163, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p163 (.cons p347 .nil))))) (by decide +kernel)
private theorem p1851580919 : Nat.Prime 1851580919 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (84162769, 1)]) (.cons p2 (.cons p11 (.cons p84162769 .nil))) (by decide +kernel)
private theorem row10756 : Covered 10756 10757 :=
  one (certified_pair (j:=10756) (d:=21) p1851580877 p1851580919 (by decide +kernel))
private theorem p6073 : Nat.Prime 6073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6353 : Nat.Prime 6353 :=
  certified_prime (a:=3) (f:=[(2, 4), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p462981229 : Nat.Prime 462981229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6073, 1), (6353, 1)]) (.cons p2 (.cons p3 (.cons p6073 (.cons p6353 .nil)))) (by decide +kernel)
private theorem p1851924917 : Nat.Prime 1851924917 :=
  certified_prime (a:=2) (f:=[(2, 2), (462981229, 1)]) (.cons p2 (.cons p462981229 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p10067 : Nat.Prime 10067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p719 .nil))) (by decide +kernel)
private theorem p26456077 : Nat.Prime 26456077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (73, 1), (10067, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p10067 .nil)))) (by decide +kernel)
private theorem p1851925391 : Nat.Prime 1851925391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (26456077, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p26456077 .nil)))) (by decide +kernel)
private theorem row10757 : Covered 10757 10758 :=
  one (certified_pair (j:=10757) (d:=237) p1851924917 p1851925391 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p1852269277 : Nat.Prime 1852269277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (337, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p337 (.cons p3203 .nil)))))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1852269607 : Nat.Prime 1852269607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (19, 1), (227, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p227 (.cons p241 .nil)))))) (by decide +kernel)
private theorem row10758 : Covered 10758 10759 :=
  one (certified_pair (j:=10758) (d:=165) p1852269277 p1852269607 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p139483 : Nat.Prime 139483 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1852613207 : Nat.Prime 1852613207 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (229, 1), (139483, 1)]) (.cons p2 (.cons p29 (.cons p229 (.cons p139483 .nil)))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p1852614317 : Nat.Prime 1852614317 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (101, 1), (163, 1), (4019, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p163 (.cons p4019 .nil))))) (by decide +kernel)
private theorem row10759 : Covered 10759 10760 :=
  one (certified_pair (j:=10759) (d:=555) p1852613207 p1852614317 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p536467 : Nat.Prime 536467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p241 .nil))))) (by decide +kernel)
private theorem p1852957019 : Nat.Prime 1852957019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (157, 1), (536467, 1)]) (.cons p2 (.cons p11 (.cons p157 (.cons p536467 .nil)))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p1852959209 : Nat.Prime 1852959209 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (859, 1), (5737, 1)]) (.cons p2 (.cons p47 (.cons p859 (.cons p5737 .nil)))) (by decide +kernel)
private theorem row10760 : Covered 10760 10761 :=
  one (certified_pair (j:=10760) (d:=1095) p1852957019 p1852959209 (by decide +kernel))
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p26371 : Nat.Prime 26371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p1853301139 : Nat.Prime 1853301139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (53, 1), (26371, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p53 (.cons p26371 .nil)))))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p16451 : Nat.Prime 16451 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1853303857 : Nat.Prime 1853303857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2347, 1), (16451, 1)]) (.cons p2 (.cons p3 (.cons p2347 (.cons p16451 .nil)))) (by decide +kernel)
private theorem row10761 : Covered 10761 10762 :=
  one (certified_pair (j:=10761) (d:=1359) p1853301139 p1853303857 (by decide +kernel))
private theorem p7989857 : Nat.Prime 7989857 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (53, 1), (673, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p673 .nil)))) (by decide +kernel)
private theorem p926823413 : Nat.Prime 926823413 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (7989857, 1)]) (.cons p2 (.cons p29 (.cons p7989857 .nil))) (by decide +kernel)
private theorem p1853646827 : Nat.Prime 1853646827 :=
  certified_prime (a:=2) (f:=[(2, 1), (926823413, 1)]) (.cons p2 (.cons p926823413 .nil)) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p1853647 : Nat.Prime 1853647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (1069, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p1853647001 : Nat.Prime 1853647001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (1853647, 1)]) (.cons p2 (.cons p5 (.cons p1853647 .nil))) (by decide +kernel)
private theorem row10762 : Covered 10762 10763 :=
  one (certified_pair (j:=10762) (d:=87) p1853646827 p1853647001 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p9178171 : Nat.Prime 9178171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (71, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p71 (.cons p139 .nil)))))) (by decide +kernel)
private theorem p1853990543 : Nat.Prime 1853990543 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (9178171, 1)]) (.cons p2 (.cons p101 (.cons p9178171 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p5591 : Nat.Prime 5591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p111821 : Nat.Prime 111821 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (5591, 1)]) (.cons p2 (.cons p5 (.cons p5591 .nil))) (by decide +kernel)
private theorem p1853992181 : Nat.Prime 1853992181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (829, 1), (111821, 1)]) (.cons p2 (.cons p5 (.cons p829 (.cons p111821 .nil)))) (by decide +kernel)
private theorem row10763 : Covered 10763 10764 :=
  one (certified_pair (j:=10763) (d:=819) p1853990543 p1853992181 (by decide +kernel))
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p29063 : Nat.Prime 29063 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (1321, 1)]) (.cons p2 (.cons p11 (.cons p1321 .nil))) (by decide +kernel)
private theorem p1854335653 : Nat.Prime 1854335653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (409, 1), (29063, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p409 (.cons p29063 .nil))))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p98269 : Nat.Prime 98269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p431 .nil)))) (by decide +kernel)
private theorem p1854336031 : Nat.Prime 1854336031 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (37, 1), (98269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 (.cons p98269 .nil)))))) (by decide +kernel)
private theorem row10764 : Covered 10764 10765 :=
  one (certified_pair (j:=10764) (d:=189) p1854335653 p1854336031 (by decide +kernel))
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p2390051 : Nat.Prime 2390051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (3677, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3677 .nil)))) (by decide +kernel)
private theorem p1854679577 : Nat.Prime 1854679577 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (2390051, 1)]) (.cons p2 (.cons p97 (.cons p2390051 .nil))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p7187 : Nat.Prime 7187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3593, 1)]) (.cons p2 (.cons p3593 .nil)) (by decide +kernel)
private theorem p474343 : Nat.Prime 474343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (7187, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7187 .nil)))) (by decide +kernel)
private theorem p1854681131 : Nat.Prime 1854681131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (474343, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p474343 .nil))))) (by decide +kernel)
private theorem row10765 : Covered 10765 10766 :=
  one (certified_pair (j:=10765) (d:=777) p1854679577 p1854681131 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p33125441 : Nat.Prime 33125441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (61, 1), (1697, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p1697 .nil)))) (by decide +kernel)
private theorem p1855024697 : Nat.Prime 1855024697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (33125441, 1)]) (.cons p2 (.cons p7 (.cons p33125441 .nil))) (by decide +kernel)
private theorem p1380227 : Nat.Prime 1380227 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (53, 1), (449, 1)]) (.cons p2 (.cons p29 (.cons p53 (.cons p449 .nil)))) (by decide +kernel)
private theorem p231878137 : Nat.Prime 231878137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (1380227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1380227 .nil)))) (by decide +kernel)
private theorem p927512549 : Nat.Prime 927512549 :=
  certified_prime (a:=2) (f:=[(2, 2), (231878137, 1)]) (.cons p2 (.cons p231878137 .nil)) (by decide +kernel)
private theorem p1855025099 : Nat.Prime 1855025099 :=
  certified_prime (a:=2) (f:=[(2, 1), (927512549, 1)]) (.cons p2 (.cons p927512549 .nil)) (by decide +kernel)
private theorem row10766 : Covered 10766 10767 :=
  one (certified_pair (j:=10766) (d:=201) p1855024697 p1855025099 (by decide +kernel))
private theorem p1855369441 : Nat.Prime 1855369441 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 2), (5, 1), (37, 1), (97, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p97 (.cons p359 .nil)))))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p2360521 : Nat.Prime 2360521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (79, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p83 .nil))))) (by decide +kernel)
private theorem p1855369507 : Nat.Prime 1855369507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1), (2360521, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p2360521 .nil)))) (by decide +kernel)
private theorem row10767 : Covered 10767 10768 :=
  one (certified_pair (j:=10767) (d:=33) p1855369441 p1855369507 (by decide +kernel))
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p27067 : Nat.Prime 27067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p347 .nil)))) (by decide +kernel)
private theorem p1855713521 : Nat.Prime 1855713521 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (857, 1), (27067, 1)]) (.cons p2 (.cons p5 (.cons p857 (.cons p27067 .nil)))) (by decide +kernel)
private theorem p927857321 : Nat.Prime 927857321 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (13, 2), (29, 1), (4733, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p4733 .nil))))) (by decide +kernel)
private theorem p1855714643 : Nat.Prime 1855714643 :=
  certified_prime (a:=2) (f:=[(2, 1), (927857321, 1)]) (.cons p2 (.cons p927857321 .nil)) (by decide +kernel)
private theorem row10768 : Covered 10768 10769 :=
  one (certified_pair (j:=10768) (d:=561) p1855713521 p1855714643 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1856058401 : Nat.Prime 1856058401 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (7, 1), (431, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p431 (.cons p769 .nil))))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p24373 : Nat.Prime 24373 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p292477 : Nat.Prime 292477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (24373, 1)]) (.cons p2 (.cons p3 (.cons p24373 .nil))) (by decide +kernel)
private theorem p1856059043 : Nat.Prime 1856059043 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (167, 1), (292477, 1)]) (.cons p2 (.cons p19 (.cons p167 (.cons p292477 .nil)))) (by decide +kernel)
private theorem row10769 : Covered 10769 10770 :=
  one (certified_pair (j:=10769) (d:=321) p1856058401 p1856059043 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p76207 : Nat.Prime 76207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p977 .nil)))) (by decide +kernel)
private theorem p2133797 : Nat.Prime 2133797 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (76207, 1)]) (.cons p2 (.cons p7 (.cons p76207 .nil))) (by decide +kernel)
private theorem p1856403391 : Nat.Prime 1856403391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (2133797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2133797 .nil))))) (by decide +kernel)
private theorem p1856403397 : Nat.Prime 1856403397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 2), (167, 2)]) (.cons p2 (.cons p3 (.cons p43 (.cons p167 .nil)))) (by decide +kernel)
private theorem row10770 : Covered 10770 10771 :=
  one (certified_pair (j:=10770) (d:=3) p1856403391 p1856403397 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p8053 : Nat.Prime 8053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1856747999 : Nat.Prime 1856747999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (43, 1), (383, 1), (8053, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p383 (.cons p8053 .nil))))) (by decide +kernel)
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1487779 : Nat.Prime 1487779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (10781, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p10781 .nil)))) (by decide +kernel)
private theorem p464187049 : Nat.Prime 464187049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (1487779, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1487779 .nil)))) (by decide +kernel)
private theorem p1856748197 : Nat.Prime 1856748197 :=
  certified_prime (a:=2) (f:=[(2, 2), (464187049, 1)]) (.cons p2 (.cons p464187049 .nil)) (by decide +kernel)
private theorem row10771 : Covered 10771 10772 :=
  one (certified_pair (j:=10771) (d:=99) p1856747999 p1856748197 (by decide +kernel))
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10924073 : Nat.Prime 10924073 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1), (2017, 1)]) (.cons p2 (.cons p677 (.cons p2017 .nil))) (by decide +kernel)
private theorem p1857092411 : Nat.Prime 1857092411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (10924073, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p10924073 .nil)))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p187661 : Nat.Prime 187661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (853, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p853 .nil)))) (by decide +kernel)
private theorem p1857093257 : Nat.Prime 1857093257 :=
  certified_prime (a:=3) (f:=[(2, 3), (1237, 1), (187661, 1)]) (.cons p2 (.cons p1237 (.cons p187661 .nil))) (by decide +kernel)
private theorem row10772 : Covered 10772 10773 :=
  one (certified_pair (j:=10772) (d:=423) p1857092411 p1857093257 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p56543 : Nat.Prime 56543 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1663, 1)]) (.cons p2 (.cons p17 (.cons p1663 .nil))) (by decide +kernel)
private theorem p1857437551 : Nat.Prime 1857437551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (73, 1), (56543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p56543 .nil))))) (by decide +kernel)
private theorem p22112353 : Nat.Prime 22112353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (19, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p449 .nil)))) (by decide +kernel)
private theorem p1857437653 : Nat.Prime 1857437653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (22112353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p22112353 .nil)))) (by decide +kernel)
private theorem row10773 : Covered 10773 10774 :=
  one (certified_pair (j:=10773) (d:=51) p1857437551 p1857437653 (by decide +kernel))
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p1857781853 : Nat.Prime 1857781853 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (59, 2), (5801, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p5801 .nil)))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1857782951 : Nat.Prime 1857782951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (17, 1), (19, 1), (37, 1), (3109, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p37 (.cons p3109 .nil)))))) (by decide +kernel)
private theorem row10774 : Covered 10774 10775 :=
  one (certified_pair (j:=10774) (d:=549) p1857781853 p1857782951 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p262151 : Nat.Prime 262151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (7, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1858126289 : Nat.Prime 1858126289 :=
  certified_prime (a:=3) (f:=[(2, 4), (443, 1), (262151, 1)]) (.cons p2 (.cons p443 (.cons p262151 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1939591 : Nat.Prime 1939591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p937 .nil))))) (by decide +kernel)
private theorem p1858128179 : Nat.Prime 1858128179 :=
  certified_prime (a:=2) (f:=[(2, 1), (479, 1), (1939591, 1)]) (.cons p2 (.cons p479 (.cons p1939591 .nil))) (by decide +kernel)
private theorem row10775 : Covered 10775 10776 :=
  one (certified_pair (j:=10775) (d:=945) p1858126289 p1858128179 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p2624959 : Nat.Prime 2624959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (83, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p251 .nil))))) (by decide +kernel)
private theorem p1858470973 : Nat.Prime 1858470973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (2624959, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p2624959 .nil)))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8371501 : Nat.Prime 8371501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (5581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5581 .nil)))) (by decide +kernel)
private theorem p1858473223 : Nat.Prime 1858473223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (8371501, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p8371501 .nil)))) (by decide +kernel)
private theorem row10776 : Covered 10776 10777 :=
  one (certified_pair (j:=10776) (d:=1125) p1858470973 p1858473223 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p8317 : Nat.Prime 8317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3027389 : Nat.Prime 3027389 :=
  certified_prime (a:=10) (f:=[(2, 2), (7, 1), (13, 1), (8317, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p8317 .nil)))) (by decide +kernel)
private theorem p1858816847 : Nat.Prime 1858816847 :=
  certified_prime (a:=5) (f:=[(2, 1), (307, 1), (3027389, 1)]) (.cons p2 (.cons p307 (.cons p3027389 .nil))) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p471781 : Nat.Prime 471781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2621 .nil)))) (by decide +kernel)
private theorem p1858817141 : Nat.Prime 1858817141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (197, 1), (471781, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p471781 .nil)))) (by decide +kernel)
private theorem row10777 : Covered 10777 10778 :=
  one (certified_pair (j:=10777) (d:=147) p1858816847 p1858817141 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p39359 : Nat.Prime 39359 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (1789, 1)]) (.cons p2 (.cons p11 (.cons p1789 .nil))) (by decide +kernel)
private theorem p929580863 : Nat.Prime 929580863 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (241, 1), (39359, 1)]) (.cons p2 (.cons p7 (.cons p241 (.cons p39359 .nil)))) (by decide +kernel)
private theorem p1859161727 : Nat.Prime 1859161727 :=
  certified_prime (a:=5) (f:=[(2, 1), (929580863, 1)]) (.cons p2 (.cons p929580863 .nil)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p23893 : Nat.Prime 23893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p181 .nil)))) (by decide +kernel)
private theorem p1859162117 : Nat.Prime 1859162117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (397, 1), (23893, 1)]) (.cons p2 (.cons p7 (.cons p397 (.cons p23893 .nil)))) (by decide +kernel)
private theorem row10778 : Covered 10778 10779 :=
  one (certified_pair (j:=10778) (d:=195) p1859161727 p1859162117 (by decide +kernel))
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p1859506531 : Nat.Prime 1859506531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1), (113, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p113 (.cons p3407 .nil))))))) (by decide +kernel)
private theorem p13757 : Nat.Prime 13757 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (181, 1)]) (.cons p2 (.cons p19 (.cons p181 .nil))) (by decide +kernel)
private theorem p1760897 : Nat.Prime 1760897 :=
  certified_prime (a:=3) (f:=[(2, 7), (13757, 1)]) (.cons p2 (.cons p13757 .nil)) (by decide +kernel)
private theorem p1859507233 : Nat.Prime 1859507233 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (1760897, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1760897 .nil)))) (by decide +kernel)
private theorem row10779 : Covered 10779 10780 :=
  one (certified_pair (j:=10779) (d:=351) p1859506531 p1859507233 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p1859850497 : Nat.Prime 1859850497 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (419, 1), (2477, 1)]) (.cons p2 (.cons p7 (.cons p419 (.cons p2477 .nil)))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p8867 : Nat.Prime 8867 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1859853251 : Nat.Prime 1859853251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (839, 1), (8867, 1)]) (.cons p2 (.cons p5 (.cons p839 (.cons p8867 .nil)))) (by decide +kernel)
private theorem row10780 : Covered 10780 10781 :=
  one (certified_pair (j:=10780) (d:=1377) p1859850497 p1859853251 (by decide +kernel))
private theorem p5333 : Nat.Prime 5333 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (43, 1)]) (.cons p2 (.cons p31 (.cons p43 .nil))) (by decide +kernel)
private theorem p10667 : Nat.Prime 10667 :=
  certified_prime (a:=2) (f:=[(2, 1), (5333, 1)]) (.cons p2 (.cons p5333 .nil)) (by decide +kernel)
private theorem p43597 : Nat.Prime 43597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p930098399 : Nat.Prime 930098399 :=
  certified_prime (a:=19) (f:=[(2, 1), (10667, 1), (43597, 1)]) (.cons p2 (.cons p10667 (.cons p43597 .nil))) (by decide +kernel)
private theorem p1860196799 : Nat.Prime 1860196799 :=
  certified_prime (a:=13) (f:=[(2, 1), (930098399, 1)]) (.cons p2 (.cons p930098399 .nil)) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p1860196997 : Nat.Prime 1860196997 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 2), (29, 1), (83, 1), (3943, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p83 (.cons p3943 .nil))))) (by decide +kernel)
private theorem row10781 : Covered 10781 10782 :=
  one (certified_pair (j:=10781) (d:=99) p1860196799 p1860196997 (by decide +kernel))
private theorem p10859 : Nat.Prime 10859 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p61 (.cons p89 .nil))) (by decide +kernel)
private theorem p477797 : Nat.Prime 477797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (10859, 1)]) (.cons p2 (.cons p11 (.cons p10859 .nil))) (by decide +kernel)
private theorem p1860541519 : Nat.Prime 1860541519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (59, 1), (477797, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p477797 .nil))))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p267781 : Nat.Prime 267781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (4463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4463 .nil)))) (by decide +kernel)
private theorem p1860542389 : Nat.Prime 1860542389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (193, 1), (267781, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p267781 .nil)))) (by decide +kernel)
private theorem row10782 : Covered 10782 10783 :=
  one (certified_pair (j:=10782) (d:=435) p1860541519 p1860542389 (by decide +kernel))
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p11399 : Nat.Prime 11399 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p41 (.cons p139 .nil))) (by decide +kernel)
private theorem p1860886751 : Nat.Prime 1860886751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (653, 1), (11399, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p11399 .nil)))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p15649 : Nat.Prime 15649 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p62597 : Nat.Prime 62597 :=
  certified_prime (a:=2) (f:=[(2, 2), (15649, 1)]) (.cons p2 (.cons p15649 .nil)) (by decide +kernel)
private theorem p500777 : Nat.Prime 500777 :=
  certified_prime (a:=3) (f:=[(2, 3), (62597, 1)]) (.cons p2 (.cons p62597 .nil)) (by decide +kernel)
private theorem p1860887333 : Nat.Prime 1860887333 :=
  certified_prime (a:=2) (f:=[(2, 2), (929, 1), (500777, 1)]) (.cons p2 (.cons p929 (.cons p500777 .nil))) (by decide +kernel)
private theorem row10783 : Covered 10783 10784 :=
  one (certified_pair (j:=10783) (d:=291) p1860886751 p1860887333 (by decide +kernel))
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p8948227 : Nat.Prime 8948227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (257, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 (.cons p829 .nil))))) (by decide +kernel)
private theorem p1861231217 : Nat.Prime 1861231217 :=
  certified_prime (a:=5) (f:=[(2, 4), (13, 1), (8948227, 1)]) (.cons p2 (.cons p13 (.cons p8948227 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p356831 : Nat.Prime 356831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (2099, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p713663 : Nat.Prime 713663 :=
  certified_prime (a:=5) (f:=[(2, 1), (356831, 1)]) (.cons p2 (.cons p356831 .nil)) (by decide +kernel)
private theorem p930616553 : Nat.Prime 930616553 :=
  certified_prime (a:=3) (f:=[(2, 3), (163, 1), (713663, 1)]) (.cons p2 (.cons p163 (.cons p713663 .nil))) (by decide +kernel)
private theorem p1861233107 : Nat.Prime 1861233107 :=
  certified_prime (a:=2) (f:=[(2, 1), (930616553, 1)]) (.cons p2 (.cons p930616553 .nil)) (by decide +kernel)
private theorem row10784 : Covered 10784 10785 :=
  one (certified_pair (j:=10784) (d:=945) p1861231217 p1861233107 (by decide +kernel))
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p155209 : Nat.Prime 155209 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (29, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p223 .nil)))) (by decide +kernel)
private theorem p1861576747 : Nat.Prime 1861576747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1999, 1), (155209, 1)]) (.cons p2 (.cons p3 (.cons p1999 (.cons p155209 .nil)))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p330067 : Nat.Prime 330067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1667 .nil)))) (by decide +kernel)
private theorem p1861577881 : Nat.Prime 1861577881 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (47, 1), (330067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p330067 .nil))))) (by decide +kernel)
private theorem row10785 : Covered 10785 10786 :=
  one (certified_pair (j:=10785) (d:=567) p1861576747 p1861577881 (by decide +kernel))
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p8312153 : Nat.Prime 8312153 :=
  certified_prime (a:=3) (f:=[(2, 3), (389, 1), (2671, 1)]) (.cons p2 (.cons p389 (.cons p2671 .nil))) (by decide +kernel)
private theorem p1861922273 : Nat.Prime 1861922273 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (8312153, 1)]) (.cons p2 (.cons p7 (.cons p8312153 .nil))) (by decide +kernel)
private theorem p4978403 : Nat.Prime 4978403 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 3), (103, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1861922723 : Nat.Prime 1861922723 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (4978403, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p4978403 .nil)))) (by decide +kernel)
private theorem row10786 : Covered 10786 10787 :=
  one (certified_pair (j:=10786) (d:=225) p1861922273 p1861922723 (by decide +kernel))
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p3156383 : Nat.Prime 3156383 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (59, 1), (1163, 1)]) (.cons p2 (.cons p23 (.cons p59 (.cons p1163 .nil)))) (by decide +kernel)
private theorem p1862265971 : Nat.Prime 1862265971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (3156383, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p3156383 .nil)))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p18797 : Nat.Prime 18797 :=
  certified_prime (a:=3) (f:=[(2, 2), (37, 1), (127, 1)]) (.cons p2 (.cons p37 (.cons p127 .nil))) (by decide +kernel)
private theorem p150377 : Nat.Prime 150377 :=
  certified_prime (a:=3) (f:=[(2, 3), (18797, 1)]) (.cons p2 (.cons p18797 .nil)) (by decide +kernel)
private theorem p2706787 : Nat.Prime 2706787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (150377, 1)]) (.cons p2 (.cons p3 (.cons p150377 .nil))) (by decide +kernel)
private theorem p1862269457 : Nat.Prime 1862269457 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (2706787, 1)]) (.cons p2 (.cons p43 (.cons p2706787 .nil))) (by decide +kernel)
private theorem row10787 : Covered 10787 10788 :=
  one (certified_pair (j:=10787) (d:=1743) p1862265971 p1862269457 (by decide +kernel))
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p183581 : Nat.Prime 183581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1862612827 : Nat.Prime 1862612827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (89, 1), (183581, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p89 (.cons p183581 .nil))))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p5641 : Nat.Prime 5641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p77608879 : Nat.Prime 77608879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2293, 1), (5641, 1)]) (.cons p2 (.cons p3 (.cons p2293 (.cons p5641 .nil)))) (by decide +kernel)
private theorem p1862613097 : Nat.Prime 1862613097 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (77608879, 1)]) (.cons p2 (.cons p3 (.cons p77608879 .nil))) (by decide +kernel)
private theorem row10788 : Covered 10788 10789 :=
  one (certified_pair (j:=10788) (d:=135) p1862612827 p1862613097 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p69203 : Nat.Prime 69203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4943, 1)]) (.cons p2 (.cons p7 (.cons p4943 .nil))) (by decide +kernel)
private theorem p138407 : Nat.Prime 138407 :=
  certified_prime (a:=5) (f:=[(2, 1), (69203, 1)]) (.cons p2 (.cons p69203 .nil)) (by decide +kernel)
private theorem p1862958221 : Nat.Prime 1862958221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (673, 1), (138407, 1)]) (.cons p2 (.cons p5 (.cons p673 (.cons p138407 .nil)))) (by decide +kernel)
private theorem p84679921 : Nat.Prime 84679921 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (13, 1), (83, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p83 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p1862958263 : Nat.Prime 1862958263 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (84679921, 1)]) (.cons p2 (.cons p11 (.cons p84679921 .nil))) (by decide +kernel)
private theorem row10789 : Covered 10789 10790 :=
  one (certified_pair (j:=10789) (d:=21) p1862958221 p1862958263 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p1863303467 : Nat.Prime 1863303467 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (89, 1), (199, 1), (1283, 1)]) (.cons p2 (.cons p41 (.cons p89 (.cons p199 (.cons p1283 .nil))))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p19249 : Nat.Prime 19249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p4234781 : Nat.Prime 4234781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (19249, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19249 .nil)))) (by decide +kernel)
private theorem p1863303641 : Nat.Prime 1863303641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (4234781, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4234781 .nil)))) (by decide +kernel)
private theorem row10790 : Covered 10790 10791 :=
  one (certified_pair (j:=10790) (d:=87) p1863303467 p1863303641 (by decide +kernel))
private theorem p19413001 : Nat.Prime 19413001 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (5, 3), (719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p719 .nil)))) (by decide +kernel)
private theorem p1863648097 : Nat.Prime 1863648097 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19413001, 1)]) (.cons p2 (.cons p3 (.cons p19413001 .nil))) (by decide +kernel)
private theorem p1669937 : Nat.Prime 1669937 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (59, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p59 (.cons p61 .nil)))) (by decide +kernel)
private theorem p310608283 : Nat.Prime 310608283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (1669937, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1669937 .nil)))) (by decide +kernel)
private theorem p1863649699 : Nat.Prime 1863649699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (310608283, 1)]) (.cons p2 (.cons p3 (.cons p310608283 .nil))) (by decide +kernel)
private theorem row10791 : Covered 10791 10792 :=
  one (certified_pair (j:=10791) (d:=801) p1863648097 p1863649699 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p1863993977 : Nat.Prime 1863993977 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (2137, 1), (8387, 1)]) (.cons p2 (.cons p13 (.cons p2137 (.cons p8387 .nil)))) (by decide +kernel)
private theorem p34841 : Nat.Prime 34841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1742051 : Nat.Prime 1742051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (34841, 1)]) (.cons p2 (.cons p5 (.cons p34841 .nil))) (by decide +kernel)
private theorem p1863994571 : Nat.Prime 1863994571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (107, 1), (1742051, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p1742051 .nil)))) (by decide +kernel)
private theorem row10792 : Covered 10792 10793 :=
  one (certified_pair (j:=10792) (d:=297) p1863993977 p1863994571 (by decide +kernel))
private theorem p12289 : Nat.Prime 12289 :=
  certified_prime (a:=11) (f:=[(2, 12), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1864339613 : Nat.Prime 1864339613 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (23, 1), (97, 1), (12289, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p97 (.cons p12289 .nil))))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1864339751 : Nat.Prime 1864339751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (7, 2), (13, 1), (23, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p509 .nil)))))) (by decide +kernel)
private theorem row10793 : Covered 10793 10794 :=
  one (certified_pair (j:=10793) (d:=69) p1864339613 p1864339751 (by decide +kernel))
private theorem p361373 : Nat.Prime 361373 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p191 .nil)))) (by decide +kernel)
private theorem p31078079 : Nat.Prime 31078079 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (361373, 1)]) (.cons p2 (.cons p43 (.cons p361373 .nil))) (by decide +kernel)
private theorem p1864684741 : Nat.Prime 1864684741 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (31078079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31078079 .nil)))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p28097 : Nat.Prime 28097 :=
  certified_prime (a:=3) (f:=[(2, 6), (439, 1)]) (.cons p2 (.cons p439 .nil)) (by decide +kernel)
private theorem p1864685503 : Nat.Prime 1864685503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1229, 1), (28097, 1)]) (.cons p2 (.cons p3 (.cons p1229 (.cons p28097 .nil)))) (by decide +kernel)
private theorem row10794 : Covered 10794 10795 :=
  one (certified_pair (j:=10794) (d:=381) p1864684741 p1864685503 (by decide +kernel))
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p11003 : Nat.Prime 11003 :=
  certified_prime (a:=2) (f:=[(2, 1), (5501, 1)]) (.cons p2 (.cons p5501 .nil)) (by decide +kernel)
private theorem p84751 : Nat.Prime 84751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p1865030507 : Nat.Prime 1865030507 :=
  certified_prime (a:=2) (f:=[(2, 1), (11003, 1), (84751, 1)]) (.cons p2 (.cons p11003 (.cons p84751 .nil))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1504057 : Nat.Prime 1504057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2161 .nil)))) (by decide +kernel)
private theorem p1865030681 : Nat.Prime 1865030681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (1504057, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1504057 .nil)))) (by decide +kernel)
private theorem row10795 : Covered 10795 10796 :=
  one (certified_pair (j:=10795) (d:=87) p1865030507 p1865030681 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p52727 : Nat.Prime 52727 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (643, 1)]) (.cons p2 (.cons p41 (.cons p643 .nil))) (by decide +kernel)
private theorem p1865375807 : Nat.Prime 1865375807 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (19, 2), (52727, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p52727 .nil)))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p11941 : Nat.Prime 11941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p1647859 : Nat.Prime 1647859 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (23, 1), (11941, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p11941 .nil)))) (by decide +kernel)
private theorem p1865376389 : Nat.Prime 1865376389 :=
  certified_prime (a:=2) (f:=[(2, 2), (283, 1), (1647859, 1)]) (.cons p2 (.cons p283 (.cons p1647859 .nil))) (by decide +kernel)
private theorem row10796 : Covered 10796 10797 :=
  one (certified_pair (j:=10796) (d:=291) p1865375807 p1865376389 (by decide +kernel))
private theorem p1865721601 : Nat.Prime 1865721601 :=
  certified_prime (a:=22) (f:=[(2, 8), (3, 4), (5, 2), (59, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p2826851 : Nat.Prime 2826851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (4349, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p4349 .nil)))) (by decide +kernel)
private theorem p310953611 : Nat.Prime 310953611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (2826851, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2826851 .nil)))) (by decide +kernel)
private theorem p1865721667 : Nat.Prime 1865721667 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (310953611, 1)]) (.cons p2 (.cons p3 (.cons p310953611 .nil))) (by decide +kernel)
private theorem row10797 : Covered 10797 10798 :=
  one (certified_pair (j:=10797) (d:=33) p1865721601 p1865721667 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p12117319 : Nat.Prime 12117319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (541, 1), (3733, 1)]) (.cons p2 (.cons p3 (.cons p541 (.cons p3733 .nil)))) (by decide +kernel)
private theorem p1866067127 : Nat.Prime 1866067127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (12117319, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p12117319 .nil)))) (by decide +kernel)
private theorem p11378459 : Nat.Prime 11378459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (101, 1), (619, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p101 (.cons p619 .nil))))) (by decide +kernel)
private theorem p1866067277 : Nat.Prime 1866067277 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (11378459, 1)]) (.cons p2 (.cons p41 (.cons p11378459 .nil))) (by decide +kernel)
private theorem row10798 : Covered 10798 10799 :=
  one (certified_pair (j:=10798) (d:=75) p1866067127 p1866067277 (by decide +kernel))
private theorem p74017 : Nat.Prime 74017 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p1866412673 : Nat.Prime 1866412673 :=
  certified_prime (a:=3) (f:=[(2, 7), (197, 1), (74017, 1)]) (.cons p2 (.cons p197 (.cons p74017 .nil))) (by decide +kernel)
private theorem p637001 : Nat.Prime 637001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1866412931 : Nat.Prime 1866412931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (293, 1), (637001, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p637001 .nil)))) (by decide +kernel)
private theorem row10799 : Covered 10799 10800 :=
  one (certified_pair (j:=10799) (d:=129) p1866412673 p1866412931 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p155563183 : Nat.Prime 155563183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (859, 1), (10061, 1)]) (.cons p2 (.cons p3 (.cons p859 (.cons p10061 .nil)))) (by decide +kernel)
private theorem p1866758197 : Nat.Prime 1866758197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (155563183, 1)]) (.cons p2 (.cons p3 (.cons p155563183 .nil))) (by decide +kernel)
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p1866758671 : Nat.Prime 1866758671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (293, 1), (3371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p293 (.cons p3371 .nil)))))) (by decide +kernel)
private theorem row10800 : Covered 10800 10801 :=
  one (certified_pair (j:=10800) (d:=237) p1866758197 p1866758671 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p349907 : Nat.Prime 349907 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (3301, 1)]) (.cons p2 (.cons p53 (.cons p3301 .nil))) (by decide +kernel)
private theorem p1867103753 : Nat.Prime 1867103753 :=
  certified_prime (a:=5) (f:=[(2, 3), (23, 1), (29, 1), (349907, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p349907 .nil)))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p1867104443 : Nat.Prime 1867104443 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 2), (59, 1), (4273, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p59 (.cons p4273 .nil))))) (by decide +kernel)
private theorem row10801 : Covered 10801 10802 :=
  one (certified_pair (j:=10801) (d:=345) p1867103753 p1867104443 (by decide +kernel))
private theorem p643061 : Nat.Prime 643061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p79 .nil))))) (by decide +kernel)
private theorem p3858367 : Nat.Prime 3858367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (643061, 1)]) (.cons p2 (.cons p3 (.cons p643061 .nil))) (by decide +kernel)
private theorem p1867449629 : Nat.Prime 1867449629 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (3858367, 1)]) (.cons p2 (.cons p11 (.cons p3858367 .nil))) (by decide +kernel)
private theorem p137131 : Nat.Prime 137131 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p653 .nil))))) (by decide +kernel)
private theorem p1867449959 : Nat.Prime 1867449959 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (619, 1), (137131, 1)]) (.cons p2 (.cons p11 (.cons p619 (.cons p137131 .nil)))) (by decide +kernel)
private theorem row10802 : Covered 10802 10803 :=
  one (certified_pair (j:=10802) (d:=165) p1867449629 p1867449959 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p34337 : Nat.Prime 34337 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (37, 1)]) (.cons p2 (.cons p29 (.cons p37 .nil))) (by decide +kernel)
private theorem p1867795453 : Nat.Prime 1867795453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1511, 1), (34337, 1)]) (.cons p2 (.cons p3 (.cons p1511 (.cons p34337 .nil)))) (by decide +kernel)
private theorem p379633 : Nat.Prime 379633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p719 .nil)))) (by decide +kernel)
private theorem p1518533 : Nat.Prime 1518533 :=
  certified_prime (a:=2) (f:=[(2, 2), (379633, 1)]) (.cons p2 (.cons p379633 .nil)) (by decide +kernel)
private theorem p1867795591 : Nat.Prime 1867795591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (1518533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p1518533 .nil))))) (by decide +kernel)
private theorem row10803 : Covered 10803 10804 :=
  one (certified_pair (j:=10803) (d:=69) p1867795453 p1867795591 (by decide +kernel))
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p208591 : Nat.Prime 208591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p409 .nil))))) (by decide +kernel)
private theorem p1868140997 : Nat.Prime 1868140997 :=
  certified_prime (a:=2) (f:=[(2, 2), (2239, 1), (208591, 1)]) (.cons p2 (.cons p2239 (.cons p208591 .nil))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p1208371 : Nat.Prime 1208371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p857 .nil))))) (by decide +kernel)
private theorem p1868141567 : Nat.Prime 1868141567 :=
  certified_prime (a:=5) (f:=[(2, 1), (773, 1), (1208371, 1)]) (.cons p2 (.cons p773 (.cons p1208371 .nil))) (by decide +kernel)
private theorem row10804 : Covered 10804 10805 :=
  one (certified_pair (j:=10804) (d:=285) p1868140997 p1868141567 (by decide +kernel))
private theorem p11981 : Nat.Prime 11981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p599 .nil))) (by decide +kernel)
private theorem p71887 : Nat.Prime 71887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11981, 1)]) (.cons p2 (.cons p3 (.cons p11981 .nil))) (by decide +kernel)
private theorem p467121727 : Nat.Prime 467121727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 2), (71887, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71887 .nil)))) (by decide +kernel)
private theorem p1868486909 : Nat.Prime 1868486909 :=
  certified_prime (a:=2) (f:=[(2, 2), (467121727, 1)]) (.cons p2 (.cons p467121727 .nil)) (by decide +kernel)
private theorem p51169 : Nat.Prime 51169 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p54955507 : Nat.Prime 54955507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (179, 1), (51169, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p51169 .nil)))) (by decide +kernel)
private theorem p1868487239 : Nat.Prime 1868487239 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (54955507, 1)]) (.cons p2 (.cons p17 (.cons p54955507 .nil))) (by decide +kernel)
private theorem row10805 : Covered 10805 10806 :=
  one (certified_pair (j:=10805) (d:=165) p1868486909 p1868487239 (by decide +kernel))
private theorem p2994923 : Nat.Prime 2994923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (71, 1), (131, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p71 (.cons p131 .nil))))) (by decide +kernel)
private theorem p1868831953 : Nat.Prime 1868831953 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (13, 1), (2994923, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2994923 .nil)))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p1868833843 : Nat.Prime 1868833843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (499, 1), (569, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p569 (.cons p1097 .nil))))) (by decide +kernel)
private theorem row10806 : Covered 10806 10807 :=
  one (certified_pair (j:=10806) (d:=945) p1868831953 p1868833843 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1869178709 : Nat.Prime 1869178709 :=
  certified_prime (a:=2) (f:=[(2, 2), (467, 1), (479, 1), (2089, 1)]) (.cons p2 (.cons p467 (.cons p479 (.cons p2089 .nil)))) (by decide +kernel)
private theorem p155299 : Nat.Prime 155299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p181 .nil))))) (by decide +kernel)
private theorem p54975847 : Nat.Prime 54975847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (155299, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p155299 .nil)))) (by decide +kernel)
private theorem p1869178799 : Nat.Prime 1869178799 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (54975847, 1)]) (.cons p2 (.cons p17 (.cons p54975847 .nil))) (by decide +kernel)
private theorem row10807 : Covered 10807 10808 :=
  one (certified_pair (j:=10807) (d:=45) p1869178709 p1869178799 (by decide +kernel))
private theorem p7459 : Nat.Prime 7459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p113 .nil)))) (by decide +kernel)
private theorem p3878681 : Nat.Prime 3878681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (7459, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p7459 .nil)))) (by decide +kernel)
private theorem p1869524243 : Nat.Prime 1869524243 :=
  certified_prime (a:=2) (f:=[(2, 1), (241, 1), (3878681, 1)]) (.cons p2 (.cons p241 (.cons p3878681 .nil))) (by decide +kernel)
private theorem p23369063 : Nat.Prime 23369063 :=
  certified_prime (a:=5) (f:=[(2, 1), (151, 1), (223, 1), (347, 1)]) (.cons p2 (.cons p151 (.cons p223 (.cons p347 .nil)))) (by decide +kernel)
private theorem p1869525041 : Nat.Prime 1869525041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (23369063, 1)]) (.cons p2 (.cons p5 (.cons p23369063 .nil))) (by decide +kernel)
private theorem row10808 : Covered 10808 10809 :=
  one (certified_pair (j:=10808) (d:=399) p1869524243 p1869525041 (by decide +kernel))
private theorem p1869870481 : Nat.Prime 1869870481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (37, 1), (43, 1), (59, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p43 (.cons p59 (.cons p83 .nil))))))) (by decide +kernel)
private theorem p233617 : Nat.Prime 233617 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (31, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p157 .nil)))) (by decide +kernel)
private theorem p10746383 : Nat.Prime 10746383 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (233617, 1)]) (.cons p2 (.cons p23 (.cons p233617 .nil))) (by decide +kernel)
private theorem p1869870643 : Nat.Prime 1869870643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (10746383, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p10746383 .nil)))) (by decide +kernel)
private theorem row10809 : Covered 10809 10810 :=
  one (certified_pair (j:=10809) (d:=81) p1869870481 p1869870643 (by decide +kernel))
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1870216109 : Nat.Prime 1870216109 :=
  certified_prime (a:=2) (f:=[(2, 2), (239, 1), (449, 1), (4357, 1)]) (.cons p2 (.cons p239 (.cons p449 (.cons p4357 .nil)))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p30164789 : Nat.Prime 30164789 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (281, 1), (571, 1)]) (.cons p2 (.cons p47 (.cons p281 (.cons p571 .nil)))) (by decide +kernel)
private theorem p1870216919 : Nat.Prime 1870216919 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (30164789, 1)]) (.cons p2 (.cons p31 (.cons p30164789 .nil))) (by decide +kernel)
private theorem row10810 : Covered 10810 10811 :=
  one (certified_pair (j:=10810) (d:=405) p1870216109 p1870216919 (by decide +kernel))
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1870561739 : Nat.Prime 1870561739 :=
  certified_prime (a:=2) (f:=[(2, 1), (389, 1), (1381, 1), (1741, 1)]) (.cons p2 (.cons p389 (.cons p1381 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p524261 : Nat.Prime 524261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (2383, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p233820407 : Nat.Prime 233820407 :=
  certified_prime (a:=5) (f:=[(2, 1), (223, 1), (524261, 1)]) (.cons p2 (.cons p223 (.cons p524261 .nil))) (by decide +kernel)
private theorem p1870563257 : Nat.Prime 1870563257 :=
  certified_prime (a:=3) (f:=[(2, 3), (233820407, 1)]) (.cons p2 (.cons p233820407 .nil)) (by decide +kernel)
private theorem row10811 : Covered 10811 10812 :=
  one (certified_pair (j:=10811) (d:=759) p1870561739 p1870563257 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p20787869 : Nat.Prime 20787869 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (151, 1), (271, 1)]) (.cons p2 (.cons p127 (.cons p151 (.cons p271 .nil)))) (by decide +kernel)
private theorem p1870908211 : Nat.Prime 1870908211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (20787869, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20787869 .nil)))) (by decide +kernel)
private theorem p5568181 : Nat.Prime 5568181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (53, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p53 (.cons p103 .nil)))))) (by decide +kernel)
private theorem p1870908817 : Nat.Prime 1870908817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (5568181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5568181 .nil)))) (by decide +kernel)
private theorem row10812 : Covered 10812 10813 :=
  one (certified_pair (j:=10812) (d:=303) p1870908211 p1870908817 (by decide +kernel))
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p54277 : Nat.Prime 54277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (4523, 1)]) (.cons p2 (.cons p3 (.cons p4523 .nil))) (by decide +kernel)
private theorem p55036879 : Nat.Prime 55036879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 2), (54277, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p54277 .nil)))) (by decide +kernel)
private theorem p1871253887 : Nat.Prime 1871253887 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (55036879, 1)]) (.cons p2 (.cons p17 (.cons p55036879 .nil))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p467813809 : Nat.Prime 467813809 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (7, 1), (11, 1), (31, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 (.cons p1361 .nil)))))) (by decide +kernel)
private theorem p1871255237 : Nat.Prime 1871255237 :=
  certified_prime (a:=2) (f:=[(2, 2), (467813809, 1)]) (.cons p2 (.cons p467813809 .nil)) (by decide +kernel)
private theorem row10813 : Covered 10813 10814 :=
  one (certified_pair (j:=10813) (d:=675) p1871253887 p1871255237 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p25183 : Nat.Prime 25183 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1399 .nil))) (by decide +kernel)
private theorem p1871600561 : Nat.Prime 1871600561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (929, 1), (25183, 1)]) (.cons p2 (.cons p5 (.cons p929 (.cons p25183 .nil)))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p11261 : Nat.Prime 11261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p563 .nil))) (by decide +kernel)
private theorem p83101 : Nat.Prime 83101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 .nil)))) (by decide +kernel)
private theorem p1871600723 : Nat.Prime 1871600723 :=
  certified_prime (a:=2) (f:=[(2, 1), (11261, 1), (83101, 1)]) (.cons p2 (.cons p11261 (.cons p83101 .nil))) (by decide +kernel)
private theorem row10814 : Covered 10814 10815 :=
  one (certified_pair (j:=10814) (d:=81) p1871600561 p1871600723 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1871945851 : Nat.Prime 1871945851 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (23, 2), (31, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 (.cons p761 .nil)))))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p1529369 : Nat.Prime 1529369 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (3607, 1)]) (.cons p2 (.cons p53 (.cons p3607 .nil))) (by decide +kernel)
private theorem p1871947657 : Nat.Prime 1871947657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (1529369, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1529369 .nil)))) (by decide +kernel)
private theorem row10815 : Covered 10815 10816 :=
  one (certified_pair (j:=10815) (d:=903) p1871945851 p1871947657 (by decide +kernel))
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p294293 : Nat.Prime 294293 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (43, 1), (59, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1872292067 : Nat.Prime 1872292067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3181, 1), (294293, 1)]) (.cons p2 (.cons p3181 (.cons p294293 .nil))) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1872293729 : Nat.Prime 1872293729 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1), (223, 1), (4447, 1)]) (.cons p2 (.cons p59 (.cons p223 (.cons p4447 .nil)))) (by decide +kernel)
private theorem row10816 : Covered 10816 10817 :=
  one (certified_pair (j:=10816) (d:=831) p1872292067 p1872293729 (by decide +kernel))
private theorem p104851 : Nat.Prime 104851 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p1872638861 : Nat.Prime 1872638861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (47, 1), (104851, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p104851 .nil))))) (by decide +kernel)
private theorem p8461 : Nat.Prime 8461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p15809 : Nat.Prime 15809 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (19, 1)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p1872639287 : Nat.Prime 1872639287 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (8461, 1), (15809, 1)]) (.cons p2 (.cons p7 (.cons p8461 (.cons p15809 .nil)))) (by decide +kernel)
private theorem row10817 : Covered 10817 10818 :=
  one (certified_pair (j:=10817) (d:=213) p1872638861 p1872639287 (by decide +kernel))
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1872985141 : Nat.Prime 1872985141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (13, 1), (37, 1), (7211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p7211 .nil)))))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p1872985423 : Nat.Prime 1872985423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1061, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1061 (.cons p3821 .nil)))))) (by decide +kernel)
private theorem row10818 : Covered 10818 10819 :=
  one (certified_pair (j:=10818) (d:=141) p1872985141 p1872985423 (by decide +kernel))
private theorem p9006397 : Nat.Prime 9006397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (17, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1873330577 : Nat.Prime 1873330577 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (9006397, 1)]) (.cons p2 (.cons p13 (.cons p9006397 .nil))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p73823 : Nat.Prime 73823 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (5273, 1)]) (.cons p2 (.cons p7 (.cons p5273 .nil))) (by decide +kernel)
private theorem p117083279 : Nat.Prime 117083279 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (61, 1), (73823, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p73823 .nil)))) (by decide +kernel)
private theorem p936666233 : Nat.Prime 936666233 :=
  certified_prime (a:=3) (f:=[(2, 3), (117083279, 1)]) (.cons p2 (.cons p117083279 .nil)) (by decide +kernel)
private theorem p1873332467 : Nat.Prime 1873332467 :=
  certified_prime (a:=2) (f:=[(2, 1), (936666233, 1)]) (.cons p2 (.cons p936666233 .nil)) (by decide +kernel)
private theorem row10819 : Covered 10819 10820 :=
  one (certified_pair (j:=10819) (d:=945) p1873330577 p1873332467 (by decide +kernel))
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3535241 : Nat.Prime 3535241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (31, 1), (2851, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p2851 .nil)))) (by decide +kernel)
private theorem p1873677731 : Nat.Prime 1873677731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (3535241, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p3535241 .nil)))) (by decide +kernel)
private theorem p1873677857 : Nat.Prime 1873677857 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (83, 1), (107, 1), (347, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p107 (.cons p347 .nil))))) (by decide +kernel)
private theorem row10820 : Covered 10820 10821 :=
  one (certified_pair (j:=10820) (d:=63) p1873677731 p1873677857 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p78084289 : Nat.Prime 78084289 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (31, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p4373 .nil)))) (by decide +kernel)
private theorem p1874022937 : Nat.Prime 1874022937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (78084289, 1)]) (.cons p2 (.cons p3 (.cons p78084289 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p44619649 : Nat.Prime 44619649 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (131, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p887 .nil)))) (by decide +kernel)
private theorem p1874025259 : Nat.Prime 1874025259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (44619649, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p44619649 .nil)))) (by decide +kernel)
private theorem row10821 : Covered 10821 10822 :=
  one (certified_pair (j:=10821) (d:=1161) p1874022937 p1874025259 (by decide +kernel))
private theorem p187437037 : Nat.Prime 187437037 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (17, 1), (31, 1), (107, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p107 (.cons p277 .nil)))))) (by decide +kernel)
private theorem p1874370371 : Nat.Prime 1874370371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (187437037, 1)]) (.cons p2 (.cons p5 (.cons p187437037 .nil))) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p1874370497 : Nat.Prime 1874370497 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (229, 1), (7523, 1)]) (.cons p2 (.cons p17 (.cons p229 (.cons p7523 .nil)))) (by decide +kernel)
private theorem row10822 : Covered 10822 10823 :=
  one (certified_pair (j:=10822) (d:=63) p1874370371 p1874370497 (by decide +kernel))
private theorem p452393 : Nat.Prime 452393 :=
  certified_prime (a:=3) (f:=[(2, 3), (193, 1), (293, 1)]) (.cons p2 (.cons p193 (.cons p293 .nil))) (by decide +kernel)
private theorem p133908329 : Nat.Prime 133908329 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (452393, 1)]) (.cons p2 (.cons p37 (.cons p452393 .nil))) (by decide +kernel)
private theorem p1874716607 : Nat.Prime 1874716607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (133908329, 1)]) (.cons p2 (.cons p7 (.cons p133908329 .nil))) (by decide +kernel)
private theorem p12967 : Nat.Prime 12967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p468679249 : Nat.Prime 468679249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (251, 1), (12967, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p12967 .nil)))) (by decide +kernel)
private theorem p1874716997 : Nat.Prime 1874716997 :=
  certified_prime (a:=2) (f:=[(2, 2), (468679249, 1)]) (.cons p2 (.cons p468679249 .nil)) (by decide +kernel)
private theorem row10823 : Covered 10823 10824 :=
  one (certified_pair (j:=10823) (d:=195) p1874716607 p1874716997 (by decide +kernel))
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p1875063061 : Nat.Prime 1875063061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (13, 1), (37, 1), (7219, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p7219 .nil)))))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p20873 : Nat.Prime 20873 :=
  certified_prime (a:=3) (f:=[(2, 3), (2609, 1)]) (.cons p2 (.cons p2609 .nil)) (by decide +kernel)
private theorem p312510557 : Nat.Prime 312510557 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (197, 1), (20873, 1)]) (.cons p2 (.cons p19 (.cons p197 (.cons p20873 .nil)))) (by decide +kernel)
private theorem p1875063343 : Nat.Prime 1875063343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (312510557, 1)]) (.cons p2 (.cons p3 (.cons p312510557 .nil))) (by decide +kernel)
private theorem row10824 : Covered 10824 10825 :=
  one (certified_pair (j:=10824) (d:=141) p1875063061 p1875063343 (by decide +kernel))
private theorem p115183 : Nat.Prime 115183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p1875409607 : Nat.Prime 1875409607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1163, 1), (115183, 1)]) (.cons p2 (.cons p7 (.cons p1163 (.cons p115183 .nil)))) (by decide +kernel)
private theorem p37181 : Nat.Prime 37181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p93770483 : Nat.Prime 93770483 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (97, 1), (37181, 1)]) (.cons p2 (.cons p13 (.cons p97 (.cons p37181 .nil)))) (by decide +kernel)
private theorem p1875409661 : Nat.Prime 1875409661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (93770483, 1)]) (.cons p2 (.cons p5 (.cons p93770483 .nil))) (by decide +kernel)
private theorem row10825 : Covered 10825 10826 :=
  one (certified_pair (j:=10825) (d:=27) p1875409607 p1875409661 (by decide +kernel))
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p28393 : Nat.Prime 28393 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1875755153 : Nat.Prime 1875755153 :=
  certified_prime (a:=3) (f:=[(2, 4), (4129, 1), (28393, 1)]) (.cons p2 (.cons p4129 (.cons p28393 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p21713 : Nat.Prime 21713 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (59, 1)]) (.cons p2 (.cons p23 (.cons p59 .nil))) (by decide +kernel)
private theorem p130279 : Nat.Prime 130279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (21713, 1)]) (.cons p2 (.cons p3 (.cons p21713 .nil))) (by decide +kernel)
private theorem p1875757043 : Nat.Prime 1875757043 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (313, 1), (130279, 1)]) (.cons p2 (.cons p23 (.cons p313 (.cons p130279 .nil)))) (by decide +kernel)
private theorem row10826 : Covered 10826 10827 :=
  one (certified_pair (j:=10826) (d:=945) p1875755153 p1875757043 (by decide +kernel))
private theorem p44071 : Nat.Prime 44071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p113 .nil))))) (by decide +kernel)
private theorem p1876102471 : Nat.Prime 1876102471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (43, 1), (44071, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p43 (.cons p44071 .nil)))))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p16141 : Nat.Prime 16141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p936179 : Nat.Prime 936179 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (16141, 1)]) (.cons p2 (.cons p29 (.cons p16141 .nil))) (by decide +kernel)
private theorem p1876102717 : Nat.Prime 1876102717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (167, 1), (936179, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p936179 .nil)))) (by decide +kernel)
private theorem row10827 : Covered 10827 10828 :=
  one (certified_pair (j:=10827) (d:=123) p1876102471 p1876102717 (by decide +kernel))
private theorem p13049 : Nat.Prime 13049 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p233 .nil))) (by decide +kernel)
private theorem p652451 : Nat.Prime 652451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13049, 1)]) (.cons p2 (.cons p5 (.cons p13049 .nil))) (by decide +kernel)
private theorem p1876449077 : Nat.Prime 1876449077 :=
  certified_prime (a:=2) (f:=[(2, 2), (719, 1), (652451, 1)]) (.cons p2 (.cons p719 (.cons p652451 .nil))) (by decide +kernel)
private theorem p2959699 : Nat.Prime 2959699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (10067, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10067 .nil)))) (by decide +kernel)
private theorem p1876449167 : Nat.Prime 1876449167 :=
  certified_prime (a:=5) (f:=[(2, 1), (317, 1), (2959699, 1)]) (.cons p2 (.cons p317 (.cons p2959699 .nil))) (by decide +kernel)
private theorem row10828 : Covered 10828 10829 :=
  one (certified_pair (j:=10828) (d:=45) p1876449077 p1876449167 (by decide +kernel))
private theorem p11027 : Nat.Prime 11027 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (149, 1)]) (.cons p2 (.cons p37 (.cons p149 .nil))) (by decide +kernel)
private theorem p37535909 : Nat.Prime 37535909 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (37, 1), (11027, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p11027 .nil)))) (by decide +kernel)
private theorem p1876795451 : Nat.Prime 1876795451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (37535909, 1)]) (.cons p2 (.cons p5 (.cons p37535909 .nil))) (by decide +kernel)
private theorem p10289 : Nat.Prime 10289 :=
  certified_prime (a:=3) (f:=[(2, 4), (643, 1)]) (.cons p2 (.cons p643 .nil)) (by decide +kernel)
private theorem p1876795913 : Nat.Prime 1876795913 :=
  certified_prime (a:=3) (f:=[(2, 3), (151, 2), (10289, 1)]) (.cons p2 (.cons p151 (.cons p10289 .nil))) (by decide +kernel)
private theorem row10829 : Covered 10829 10830 :=
  one (certified_pair (j:=10829) (d:=231) p1876795451 p1876795913 (by decide +kernel))
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p78214177 : Nat.Prime 78214177 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (59, 1), (4603, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p4603 .nil)))) (by decide +kernel)
private theorem p1877140249 : Nat.Prime 1877140249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (78214177, 1)]) (.cons p2 (.cons p3 (.cons p78214177 .nil))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p38653 : Nat.Prime 38653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3221, 1)]) (.cons p2 (.cons p3 (.cons p3221 .nil))) (by decide +kernel)
private theorem p312857383 : Nat.Prime 312857383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (71, 1), (38653, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p38653 .nil))))) (by decide +kernel)
private theorem p1877144299 : Nat.Prime 1877144299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (312857383, 1)]) (.cons p2 (.cons p3 (.cons p312857383 .nil))) (by decide +kernel)
private theorem row10830 : Covered 10830 10831 :=
  one (certified_pair (j:=10830) (d:=2025) p1877140249 p1877144299 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p6095743 : Nat.Prime 6095743 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (29, 1), (53, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p53 (.cons p661 .nil))))) (by decide +kernel)
private theorem p134106347 : Nat.Prime 134106347 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (6095743, 1)]) (.cons p2 (.cons p11 (.cons p6095743 .nil))) (by decide +kernel)
private theorem p1877488859 : Nat.Prime 1877488859 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (134106347, 1)]) (.cons p2 (.cons p7 (.cons p134106347 .nil))) (by decide +kernel)
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p48121 : Nat.Prime 48121 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p401 .nil)))) (by decide +kernel)
private theorem p1877488937 : Nat.Prime 1877488937 :=
  certified_prime (a:=3) (f:=[(2, 3), (4877, 1), (48121, 1)]) (.cons p2 (.cons p4877 (.cons p48121 .nil))) (by decide +kernel)
private theorem row10831 : Covered 10831 10832 :=
  one (certified_pair (j:=10831) (d:=39) p1877488859 p1877488937 (by decide +kernel))
private theorem p43891 : Nat.Prime 43891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p1228949 : Nat.Prime 1228949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43891, 1)]) (.cons p2 (.cons p7 (.cons p43891 .nil))) (by decide +kernel)
private theorem p2457899 : Nat.Prime 2457899 :=
  certified_prime (a:=2) (f:=[(2, 1), (1228949, 1)]) (.cons p2 (.cons p1228949 .nil)) (by decide +kernel)
private theorem p1877834837 : Nat.Prime 1877834837 :=
  certified_prime (a:=2) (f:=[(2, 2), (191, 1), (2457899, 1)]) (.cons p2 (.cons p191 (.cons p2457899 .nil))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p149153 : Nat.Prime 149153 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1), (79, 1)]) (.cons p2 (.cons p59 (.cons p79 .nil))) (by decide +kernel)
private theorem p1877836271 : Nat.Prime 1877836271 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (1259, 1), (149153, 1)]) (.cons p2 (.cons p5 (.cons p1259 (.cons p149153 .nil)))) (by decide +kernel)
private theorem row10832 : Covered 10832 10833 :=
  one (certified_pair (j:=10832) (d:=717) p1877834837 p1877836271 (by decide +kernel))
private theorem p291191 : Nat.Prime 291191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (37, 1), (787, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p787 .nil)))) (by decide +kernel)
private theorem p1878181951 : Nat.Prime 1878181951 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (43, 1), (291191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p291191 .nil))))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p40163 : Nat.Prime 40163 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (467, 1)]) (.cons p2 (.cons p43 (.cons p467 .nil))) (by decide +kernel)
private theorem p1878182533 : Nat.Prime 1878182533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (433, 1), (40163, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p40163 .nil)))) (by decide +kernel)
private theorem row10833 : Covered 10833 10834 :=
  one (certified_pair (j:=10833) (d:=291) p1878181951 p1878182533 (by decide +kernel))
private theorem p865681 : Nat.Prime 865681 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3607 .nil)))) (by decide +kernel)
private theorem p1878527771 : Nat.Prime 1878527771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (865681, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p865681 .nil))))) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1878530153 : Nat.Prime 1878530153 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (127, 1), (4231, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p127 (.cons p4231 .nil))))) (by decide +kernel)
private theorem row10834 : Covered 10834 10835 :=
  one (certified_pair (j:=10834) (d:=1191) p1878527771 p1878530153 (by decide +kernel))
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p1878874271 : Nat.Prime 1878874271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (353, 1), (5849, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p353 (.cons p5849 .nil)))))) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p36132253 : Nat.Prime 36132253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (61, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p3797 .nil))))) (by decide +kernel)
private theorem p1878877157 : Nat.Prime 1878877157 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (36132253, 1)]) (.cons p2 (.cons p13 (.cons p36132253 .nil))) (by decide +kernel)
private theorem row10835 : Covered 10835 10836 :=
  one (certified_pair (j:=10835) (d:=1443) p1878874271 p1878877157 (by decide +kernel))
private theorem p12721 : Nat.Prime 12721 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1879222447 : Nat.Prime 1879222447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (283, 1), (12721, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p283 (.cons p12721 .nil))))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1879222549 : Nat.Prime 1879222549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (211, 1), (229, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 (.cons p229 (.cons p463 .nil)))))) (by decide +kernel)
private theorem row10836 : Covered 10836 10837 :=
  one (certified_pair (j:=10836) (d:=51) p1879222447 p1879222549 (by decide +kernel))
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p187956907 : Nat.Prime 187956907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (233, 1), (4337, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p233 (.cons p4337 .nil))))) (by decide +kernel)
private theorem p1879569071 : Nat.Prime 1879569071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (187956907, 1)]) (.cons p2 (.cons p5 (.cons p187956907 .nil))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p22193 : Nat.Prime 22193 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (73, 1)]) (.cons p2 (.cons p19 (.cons p73 .nil))) (by decide +kernel)
private theorem p1879569557 : Nat.Prime 1879569557 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (683, 1), (22193, 1)]) (.cons p2 (.cons p31 (.cons p683 (.cons p22193 .nil)))) (by decide +kernel)
private theorem row10837 : Covered 10837 10838 :=
  one (certified_pair (j:=10837) (d:=243) p1879569071 p1879569557 (by decide +kernel))
private theorem p1382291 : Nat.Prime 1382291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 3), (13, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p11058329 : Nat.Prime 11058329 :=
  certified_prime (a:=3) (f:=[(2, 3), (1382291, 1)]) (.cons p2 (.cons p1382291 .nil)) (by decide +kernel)
private theorem p1879915931 : Nat.Prime 1879915931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (11058329, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p11058329 .nil)))) (by decide +kernel)
private theorem p1236787 : Nat.Prime 1236787 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 2), (571, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p571 .nil)))) (by decide +kernel)
private theorem p12367871 : Nat.Prime 12367871 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (1236787, 1)]) (.cons p2 (.cons p5 (.cons p1236787 .nil))) (by decide +kernel)
private theorem p1879916393 : Nat.Prime 1879916393 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (12367871, 1)]) (.cons p2 (.cons p19 (.cons p12367871 .nil))) (by decide +kernel)
private theorem row10838 : Covered 10838 10839 :=
  one (certified_pair (j:=10838) (d:=231) p1879915931 p1879916393 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1880262991 : Nat.Prime 1880262991 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 3), (5, 1), (19, 1), (313, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p313 (.cons p1171 .nil)))))) (by decide +kernel)
private theorem p10141 : Nat.Prime 10141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p15451 : Nat.Prime 15451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1880263093 : Nat.Prime 1880263093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10141, 1), (15451, 1)]) (.cons p2 (.cons p3 (.cons p10141 (.cons p15451 .nil)))) (by decide +kernel)
private theorem row10839 : Covered 10839 10840 :=
  one (certified_pair (j:=10839) (d:=51) p1880262991 p1880263093 (by decide +kernel))
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p255587 : Nat.Prime 255587 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (2719, 1)]) (.cons p2 (.cons p47 (.cons p2719 .nil))) (by decide +kernel)
private theorem p1880609147 : Nat.Prime 1880609147 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (283, 1), (255587, 1)]) (.cons p2 (.cons p13 (.cons p283 (.cons p255587 .nil)))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p18301 : Nat.Prime 18301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1880610761 : Nat.Prime 1880610761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (367, 1), (18301, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p367 (.cons p18301 .nil))))) (by decide +kernel)
private theorem row10840 : Covered 10840 10841 :=
  one (certified_pair (j:=10840) (d:=807) p1880609147 p1880610761 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p11839 : Nat.Prime 11839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p1973 .nil))) (by decide +kernel)
private theorem p1880956643 : Nat.Prime 1880956643 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (37, 1), (113, 1), (11839, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p113 (.cons p11839 .nil))))) (by decide +kernel)
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p58779911 : Nat.Prime 58779911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 3), (17137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17137 .nil)))) (by decide +kernel)
private theorem p1880957153 : Nat.Prime 1880957153 :=
  certified_prime (a:=3) (f:=[(2, 5), (58779911, 1)]) (.cons p2 (.cons p58779911 .nil)) (by decide +kernel)
private theorem row10841 : Covered 10841 10842 :=
  one (certified_pair (j:=10841) (d:=255) p1880956643 p1880957153 (by decide +kernel))
private theorem p27611 : Nat.Prime 27611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p251 .nil)))) (by decide +kernel)
private theorem p1881303097 : Nat.Prime 1881303097 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (17, 1), (167, 1), (27611, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p167 (.cons p27611 .nil))))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p1393559 : Nat.Prime 1393559 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 2), (2411, 1)]) (.cons p2 (.cons p17 (.cons p2411 .nil))) (by decide +kernel)
private theorem p1881304651 : Nat.Prime 1881304651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (1393559, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1393559 .nil)))) (by decide +kernel)
private theorem row10842 : Covered 10842 10843 :=
  one (certified_pair (j:=10842) (d:=777) p1881303097 p1881304651 (by decide +kernel))
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p6069841 : Nat.Prime 6069841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (3613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3613 .nil))))) (by decide +kernel)
private theorem p1881650711 : Nat.Prime 1881650711 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (31, 1), (6069841, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p6069841 .nil)))) (by decide +kernel)
private theorem p23371 : Nat.Prime 23371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p373937 : Nat.Prime 373937 :=
  certified_prime (a:=3) (f:=[(2, 4), (23371, 1)]) (.cons p2 (.cons p23371 .nil)) (by decide +kernel)
private theorem p27671339 : Nat.Prime 27671339 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (373937, 1)]) (.cons p2 (.cons p37 (.cons p373937 .nil))) (by decide +kernel)
private theorem p1881651053 : Nat.Prime 1881651053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (27671339, 1)]) (.cons p2 (.cons p17 (.cons p27671339 .nil))) (by decide +kernel)
private theorem row10843 : Covered 10843 10844 :=
  one (certified_pair (j:=10843) (d:=171) p1881650711 p1881651053 (by decide +kernel))
private theorem p78416573 : Nat.Prime 78416573 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (19, 1), (139, 1), (571, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p139 (.cons p571 .nil))))) (by decide +kernel)
private theorem p470499439 : Nat.Prime 470499439 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (78416573, 1)]) (.cons p2 (.cons p3 (.cons p78416573 .nil))) (by decide +kernel)
private theorem p1881997757 : Nat.Prime 1881997757 :=
  certified_prime (a:=2) (f:=[(2, 2), (470499439, 1)]) (.cons p2 (.cons p470499439 .nil)) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p816131 : Nat.Prime 816131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (89, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 (.cons p131 .nil))))) (by decide +kernel)
private theorem p1881998087 : Nat.Prime 1881998087 :=
  certified_prime (a:=5) (f:=[(2, 1), (1153, 1), (816131, 1)]) (.cons p2 (.cons p1153 (.cons p816131 .nil))) (by decide +kernel)
private theorem row10844 : Covered 10844 10845 :=
  one (certified_pair (j:=10844) (d:=165) p1881997757 p1881998087 (by decide +kernel))
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p14260189 : Nat.Prime 14260189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (281, 1), (4229, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p4229 .nil)))) (by decide +kernel)
private theorem p1882344949 : Nat.Prime 1882344949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (14260189, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14260189 .nil)))) (by decide +kernel)
private theorem p1042273 : Nat.Prime 1042273 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p1882345039 : Nat.Prime 1882345039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (1042273, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p1042273 .nil))))) (by decide +kernel)
private theorem row10845 : Covered 10845 10846 :=
  one (certified_pair (j:=10845) (d:=45) p1882344949 p1882345039 (by decide +kernel))
private theorem p1882691819 : Nat.Prime 1882691819 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (23, 1), (79, 1), (97, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p79 (.cons p97 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p6193067 : Nat.Prime 6193067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (29, 1), (571, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p29 (.cons p571 .nil))))) (by decide +kernel)
private theorem p235336547 : Nat.Prime 235336547 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (6193067, 1)]) (.cons p2 (.cons p19 (.cons p6193067 .nil))) (by decide +kernel)
private theorem p1882692377 : Nat.Prime 1882692377 :=
  certified_prime (a:=3) (f:=[(2, 3), (235336547, 1)]) (.cons p2 (.cons p235336547 .nil)) (by decide +kernel)
private theorem row10846 : Covered 10846 10847 :=
  one (certified_pair (j:=10846) (d:=279) p1882691819 p1882692377 (by decide +kernel))
private theorem p55021 : Nat.Prime 55021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 .nil))))) (by decide +kernel)
private theorem p10233907 : Nat.Prime 10233907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (55021, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p55021 .nil)))) (by decide +kernel)
private theorem p1883038889 : Nat.Prime 1883038889 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (10233907, 1)]) (.cons p2 (.cons p23 (.cons p10233907 .nil))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p85999 : Nat.Prime 85999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1303 .nil)))) (by decide +kernel)
private theorem p343997 : Nat.Prime 343997 :=
  certified_prime (a:=2) (f:=[(2, 2), (85999, 1)]) (.cons p2 (.cons p85999 .nil)) (by decide +kernel)
private theorem p1883039579 : Nat.Prime 1883039579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (23, 1), (343997, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p343997 .nil))))) (by decide +kernel)
private theorem row10847 : Covered 10847 10848 :=
  one (certified_pair (j:=10847) (d:=345) p1883038889 p1883039579 (by decide +kernel))
private theorem p1883386051 : Nat.Prime 1883386051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 2), (13, 1), (23, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p857 .nil))))))) (by decide +kernel)
private theorem p1883386753 : Nat.Prime 1883386753 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1), (17, 1), (22193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p22193 .nil))))) (by decide +kernel)
private theorem row10848 : Covered 10848 10849 :=
  one (certified_pair (j:=10848) (d:=351) p1883386051 p1883386753 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p11299 : Nat.Prime 11299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p203383 : Nat.Prime 203383 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11299, 1)]) (.cons p2 (.cons p3 (.cons p11299 .nil))) (by decide +kernel)
private theorem p1883733347 : Nat.Prime 1883733347 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (421, 1), (203383, 1)]) (.cons p2 (.cons p11 (.cons p421 (.cons p203383 .nil)))) (by decide +kernel)
private theorem p2559421 : Nat.Prime 2559421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (59, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p241 .nil))))) (by decide +kernel)
private theorem p1883733857 : Nat.Prime 1883733857 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (2559421, 1)]) (.cons p2 (.cons p23 (.cons p2559421 .nil))) (by decide +kernel)
private theorem row10849 : Covered 10849 10850 :=
  one (certified_pair (j:=10849) (d:=255) p1883733347 p1883733857 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p10853 : Nat.Prime 10853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1)]) (.cons p2 (.cons p2713 .nil)) (by decide +kernel)
private theorem p1884080801 : Nat.Prime 1884080801 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (7, 1), (31, 1), (10853, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p10853 .nil))))) (by decide +kernel)
private theorem p1884080867 : Nat.Prime 1884080867 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (101, 1), (113, 1), (1399, 1)]) (.cons p2 (.cons p59 (.cons p101 (.cons p113 (.cons p1399 .nil))))) (by decide +kernel)
private theorem row10850 : Covered 10850 10851 :=
  one (certified_pair (j:=10850) (d:=33) p1884080801 p1884080867 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1884428017 : Nat.Prime 1884428017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (83, 1), (331, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p331 (.cons p1429 .nil))))) (by decide +kernel)
private theorem p10830047 : Nat.Prime 10830047 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (163, 1), (239, 1)]) (.cons p2 (.cons p139 (.cons p163 (.cons p239 .nil)))) (by decide +kernel)
private theorem p1884428179 : Nat.Prime 1884428179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (10830047, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p10830047 .nil)))) (by decide +kernel)
private theorem row10851 : Covered 10851 10852 :=
  one (certified_pair (j:=10851) (d:=81) p1884428017 p1884428179 (by decide +kernel))
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p15647 : Nat.Prime 15647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7823, 1)]) (.cons p2 (.cons p7823 .nil)) (by decide +kernel)
private theorem p471193759 : Nat.Prime 471193759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (239, 1), (15647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 (.cons p15647 .nil))))) (by decide +kernel)
private theorem p1884775037 : Nat.Prime 1884775037 :=
  certified_prime (a:=2) (f:=[(2, 2), (471193759, 1)]) (.cons p2 (.cons p471193759 .nil)) (by decide +kernel)
private theorem p52721 : Nat.Prime 52721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (659, 1)]) (.cons p2 (.cons p5 (.cons p659 .nil))) (by decide +kernel)
private theorem p1884775751 : Nat.Prime 1884775751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (11, 1), (13, 1), (52721, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p52721 .nil))))) (by decide +kernel)
private theorem row10852 : Covered 10852 10853 :=
  one (certified_pair (j:=10852) (d:=357) p1884775037 p1884775751 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p42797 : Nat.Prime 42797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (823, 1)]) (.cons p2 (.cons p13 (.cons p823 .nil))) (by decide +kernel)
private theorem p1885122257 : Nat.Prime 1885122257 :=
  certified_prime (a:=3) (f:=[(2, 4), (2753, 1), (42797, 1)]) (.cons p2 (.cons p2753 (.cons p42797 .nil))) (by decide +kernel)
private theorem p176081 : Nat.Prime 176081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (31, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1885123187 : Nat.Prime 1885123187 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (101, 1), (176081, 1)]) (.cons p2 (.cons p53 (.cons p101 (.cons p176081 .nil)))) (by decide +kernel)
private theorem row10853 : Covered 10853 10854 :=
  one (certified_pair (j:=10853) (d:=465) p1885122257 p1885123187 (by decide +kernel))
private theorem p59879 : Nat.Prime 59879 :=
  certified_prime (a:=14) (f:=[(2, 1), (7, 2), (13, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1885469953 : Nat.Prime 1885469953 :=
  certified_prime (a:=15) (f:=[(2, 8), (3, 1), (41, 1), (59879, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p59879 .nil)))) (by decide +kernel)
private theorem p179057 : Nat.Prime 179057 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 2), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p1885470211 : Nat.Prime 1885470211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 4), (5, 1), (13, 1), (179057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p179057 .nil))))) (by decide +kernel)
private theorem row10854 : Covered 10854 10855 :=
  one (certified_pair (j:=10854) (d:=129) p1885469953 p1885470211 (by decide +kernel))
private theorem p21928103 : Nat.Prime 21928103 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (83, 1), (113, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p113 (.cons p167 .nil))))) (by decide +kernel)
private theorem p1885816859 : Nat.Prime 1885816859 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (21928103, 1)]) (.cons p2 (.cons p43 (.cons p21928103 .nil))) (by decide +kernel)
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p1885818089 : Nat.Prime 1885818089 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (431, 1), (7103, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p431 (.cons p7103 .nil))))) (by decide +kernel)
private theorem row10855 : Covered 10855 10856 :=
  one (certified_pair (j:=10855) (d:=615) p1885816859 p1885818089 (by decide +kernel))
private theorem p21611 : Nat.Prime 21611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2161, 1)]) (.cons p2 (.cons p5 (.cons p2161 .nil))) (by decide +kernel)
private theorem p1886164859 : Nat.Prime 1886164859 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (151, 1), (21611, 1)]) (.cons p2 (.cons p17 (.cons p151 (.cons p21611 .nil)))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p241321 : Nat.Prime 241321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2011 .nil)))) (by decide +kernel)
private theorem p1886164937 : Nat.Prime 1886164937 :=
  certified_prime (a:=3) (f:=[(2, 3), (977, 1), (241321, 1)]) (.cons p2 (.cons p977 (.cons p241321 .nil))) (by decide +kernel)
private theorem row10856 : Covered 10856 10857 :=
  one (certified_pair (j:=10856) (d:=39) p1886164859 p1886164937 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p1917187 : Nat.Prime 1917187 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (173, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p1847 .nil)))) (by decide +kernel)
private theorem p1886512009 : Nat.Prime 1886512009 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (41, 1), (1917187, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1917187 .nil)))) (by decide +kernel)
private theorem p1886512699 : Nat.Prime 1886512699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (29, 2), (937, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p29 (.cons p937 .nil)))))) (by decide +kernel)
private theorem row10857 : Covered 10857 10858 :=
  one (certified_pair (j:=10857) (d:=345) p1886512009 p1886512699 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p37737191 : Nat.Prime 37737191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (607, 1), (6217, 1)]) (.cons p2 (.cons p5 (.cons p607 (.cons p6217 .nil)))) (by decide +kernel)
private theorem p1886859551 : Nat.Prime 1886859551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (37737191, 1)]) (.cons p2 (.cons p5 (.cons p37737191 .nil))) (by decide +kernel)
private theorem p243403 : Nat.Prime 243403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p359 .nil)))) (by decide +kernel)
private theorem p24827107 : Nat.Prime 24827107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (243403, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p243403 .nil)))) (by decide +kernel)
private theorem p1886860133 : Nat.Prime 1886860133 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (24827107, 1)]) (.cons p2 (.cons p19 (.cons p24827107 .nil))) (by decide +kernel)
private theorem row10858 : Covered 10858 10859 :=
  one (certified_pair (j:=10858) (d:=291) p1886859551 p1886860133 (by decide +kernel))
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20249 : Nat.Prime 20249 :=
  certified_prime (a:=3) (f:=[(2, 3), (2531, 1)]) (.cons p2 (.cons p2531 .nil)) (by decide +kernel)
private theorem p1887206801 : Nat.Prime 1887206801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (233, 1), (20249, 1)]) (.cons p2 (.cons p5 (.cons p233 (.cons p20249 .nil)))) (by decide +kernel)
private theorem p38609 : Nat.Prime 38609 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (127, 1)]) (.cons p2 (.cons p19 (.cons p127 .nil))) (by decide +kernel)
private theorem p943603961 : Nat.Prime 943603961 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (47, 1), (38609, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47 (.cons p38609 .nil))))) (by decide +kernel)
private theorem p1887207923 : Nat.Prime 1887207923 :=
  certified_prime (a:=2) (f:=[(2, 1), (943603961, 1)]) (.cons p2 (.cons p943603961 .nil)) (by decide +kernel)
private theorem row10859 : Covered 10859 10860 :=
  one (certified_pair (j:=10859) (d:=561) p1887206801 p1887207923 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1887554839 : Nat.Prime 1887554839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1471, 1), (16451, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1471 (.cons p16451 .nil))))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1887554989 : Nat.Prime 1887554989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (11, 3), (1459, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1459 .nil)))) (by decide +kernel)
private theorem row10860 : Covered 10860 10861 :=
  one (certified_pair (j:=10860) (d:=75) p1887554839 p1887554989 (by decide +kernel))
private theorem p95233 : Nat.Prime 95233 :=
  certified_prime (a:=5) (f:=[(2, 10), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p571399 : Nat.Prime 571399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (95233, 1)]) (.cons p2 (.cons p3 (.cons p95233 .nil))) (by decide +kernel)
private theorem p1887902297 : Nat.Prime 1887902297 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (59, 1), (571399, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p571399 .nil)))) (by decide +kernel)
private theorem p1887902699 : Nat.Prime 1887902699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (839, 1), (4447, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p839 (.cons p4447 .nil))))) (by decide +kernel)
private theorem row10861 : Covered 10861 10862 :=
  one (certified_pair (j:=10861) (d:=201) p1887902297 p1887902699 (by decide +kernel))
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p1888249991 : Nat.Prime 1888249991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (31, 1), (157, 1), (3527, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p157 (.cons p3527 .nil)))))) (by decide +kernel)
private theorem p131861 : Nat.Prime 131861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p347 .nil)))) (by decide +kernel)
private theorem p2637221 : Nat.Prime 2637221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131861, 1)]) (.cons p2 (.cons p5 (.cons p131861 .nil))) (by decide +kernel)
private theorem p1888250237 : Nat.Prime 1888250237 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (2637221, 1)]) (.cons p2 (.cons p179 (.cons p2637221 .nil))) (by decide +kernel)
private theorem row10862 : Covered 10862 10863 :=
  one (certified_pair (j:=10862) (d:=123) p1888249991 p1888250237 (by decide +kernel))
private theorem p12433 : Nat.Prime 12433 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1888597567 : Nat.Prime 1888597567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (29, 1), (97, 1), (12433, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 (.cons p12433 .nil))))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p1888597957 : Nat.Prime 1888597957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (37, 1), (733, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p733 (.cons p829 .nil)))))) (by decide +kernel)
private theorem row10863 : Covered 10863 10864 :=
  one (certified_pair (j:=10863) (d:=195) p1888597567 p1888597957 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p1888944581 : Nat.Prime 1888944581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (941, 1), (3461, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p941 (.cons p3461 .nil))))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p21739 : Nat.Prime 21739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3623, 1)]) (.cons p2 (.cons p3 (.cons p3623 .nil))) (by decide +kernel)
private theorem p1695643 : Nat.Prime 1695643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (21739, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p21739 .nil)))) (by decide +kernel)
private theorem p1888946303 : Nat.Prime 1888946303 :=
  certified_prime (a:=5) (f:=[(2, 1), (557, 1), (1695643, 1)]) (.cons p2 (.cons p557 (.cons p1695643 .nil))) (by decide +kernel)
private theorem row10864 : Covered 10864 10865 :=
  one (certified_pair (j:=10864) (d:=861) p1888944581 p1888946303 (by decide +kernel))
private theorem p1889293121 : Nat.Prime 1889293121 :=
  certified_prime (a:=15) (f:=[(2, 6), (5, 1), (11, 1), (13, 1), (19, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p19 (.cons p41 (.cons p53 .nil))))))) (by decide +kernel)
private theorem p100913 : Nat.Prime 100913 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1889293187 : Nat.Prime 1889293187 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (37, 1), (100913, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p37 (.cons p100913 .nil))))) (by decide +kernel)
private theorem row10865 : Covered 10865 10866 :=
  one (certified_pair (j:=10865) (d:=33) p1889293121 p1889293187 (by decide +kernel))
private theorem p719041 : Nat.Prime 719041 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (5, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p107 .nil))))) (by decide +kernel)
private theorem p1889639749 : Nat.Prime 1889639749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (73, 1), (719041, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p719041 .nil)))) (by decide +kernel)
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p81233 : Nat.Prime 81233 :=
  certified_prime (a:=3) (f:=[(2, 4), (5077, 1)]) (.cons p2 (.cons p5077 .nil)) (by decide +kernel)
private theorem p1889642047 : Nat.Prime 1889642047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3877, 1), (81233, 1)]) (.cons p2 (.cons p3 (.cons p3877 (.cons p81233 .nil)))) (by decide +kernel)
private theorem row10866 : Covered 10866 10867 :=
  one (certified_pair (j:=10866) (d:=1149) p1889639749 p1889642047 (by decide +kernel))
private theorem p2916649 : Nat.Prime 2916649 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 4), (7, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p643 .nil)))) (by decide +kernel)
private theorem p472497139 : Nat.Prime 472497139 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 4), (2916649, 1)]) (.cons p2 (.cons p3 (.cons p2916649 .nil))) (by decide +kernel)
private theorem p1889988557 : Nat.Prime 1889988557 :=
  certified_prime (a:=2) (f:=[(2, 2), (472497139, 1)]) (.cons p2 (.cons p472497139 .nil)) (by decide +kernel)
private theorem p7583 : Nat.Prime 7583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p17 (.cons p223 .nil))) (by decide +kernel)
private theorem p1016123 : Nat.Prime 1016123 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (7583, 1)]) (.cons p2 (.cons p67 (.cons p7583 .nil))) (by decide +kernel)
private theorem p188998879 : Nat.Prime 188998879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (1016123, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1016123 .nil)))) (by decide +kernel)
private theorem p1889988791 : Nat.Prime 1889988791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (188998879, 1)]) (.cons p2 (.cons p5 (.cons p188998879 .nil))) (by decide +kernel)
private theorem row10867 : Covered 10867 10868 :=
  one (certified_pair (j:=10867) (d:=117) p1889988557 p1889988791 (by decide +kernel))
private theorem p14207 : Nat.Prime 14207 :=
  certified_prime (a:=5) (f:=[(2, 1), (7103, 1)]) (.cons p2 (.cons p7103 .nil)) (by decide +kernel)
private theorem p198899 : Nat.Prime 198899 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (14207, 1)]) (.cons p2 (.cons p7 (.cons p14207 .nil))) (by decide +kernel)
private theorem p10740547 : Nat.Prime 10740547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (198899, 1)]) (.cons p2 (.cons p3 (.cons p198899 .nil))) (by decide +kernel)
private theorem p42962189 : Nat.Prime 42962189 :=
  certified_prime (a:=2) (f:=[(2, 2), (10740547, 1)]) (.cons p2 (.cons p10740547 .nil)) (by decide +kernel)
private theorem p1890336317 : Nat.Prime 1890336317 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (42962189, 1)]) (.cons p2 (.cons p11 (.cons p42962189 .nil))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p210599 : Nat.Prime 210599 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (3631, 1)]) (.cons p2 (.cons p29 (.cons p3631 .nil))) (by decide +kernel)
private theorem p85924393 : Nat.Prime 85924393 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (17, 1), (210599, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p210599 .nil)))) (by decide +kernel)
private theorem p1890336647 : Nat.Prime 1890336647 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (85924393, 1)]) (.cons p2 (.cons p11 (.cons p85924393 .nil))) (by decide +kernel)
private theorem row10868 : Covered 10868 10869 :=
  one (certified_pair (j:=10868) (d:=165) p1890336317 p1890336647 (by decide +kernel))
private theorem p27259 : Nat.Prime 27259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p1890684241 : Nat.Prime 1890684241 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (17, 2), (27259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p27259 .nil))))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p195359 : Nat.Prime 195359 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (53, 1), (97, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1890684403 : Nat.Prime 1890684403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1613, 1), (195359, 1)]) (.cons p2 (.cons p3 (.cons p1613 (.cons p195359 .nil)))) (by decide +kernel)
private theorem row10869 : Covered 10869 10870 :=
  one (certified_pair (j:=10869) (d:=81) p1890684241 p1890684403 (by decide +kernel))
private theorem p41911 : Nat.Prime 41911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p127 .nil))))) (by decide +kernel)
private theorem p251467 : Nat.Prime 251467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41911, 1)]) (.cons p2 (.cons p3 (.cons p41911 .nil))) (by decide +kernel)
private theorem p23637899 : Nat.Prime 23637899 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (251467, 1)]) (.cons p2 (.cons p47 (.cons p251467 .nil))) (by decide +kernel)
private theorem p1891031921 : Nat.Prime 1891031921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (23637899, 1)]) (.cons p2 (.cons p5 (.cons p23637899 .nil))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p14713 : Nat.Prime 14713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p613 .nil))) (by decide +kernel)
private theorem p945516233 : Nat.Prime 945516233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (277, 1), (14713, 1)]) (.cons p2 (.cons p29 (.cons p277 (.cons p14713 .nil)))) (by decide +kernel)
private theorem p1891032467 : Nat.Prime 1891032467 :=
  certified_prime (a:=2) (f:=[(2, 1), (945516233, 1)]) (.cons p2 (.cons p945516233 .nil)) (by decide +kernel)
private theorem row10870 : Covered 10870 10871 :=
  one (certified_pair (j:=10870) (d:=273) p1891031921 p1891032467 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1891380077 : Nat.Prime 1891380077 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (2473, 1), (2693, 1)]) (.cons p2 (.cons p71 (.cons p2473 (.cons p2693 .nil)))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1891380119 : Nat.Prime 1891380119 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (19, 1), (67, 1), (89, 1), (491, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p67 (.cons p89 (.cons p491 .nil)))))) (by decide +kernel)
private theorem row10871 : Covered 10871 10872 :=
  one (certified_pair (j:=10871) (d:=21) p1891380077 p1891380119 (by decide +kernel))
private theorem p1891728001 : Nat.Prime 1891728001 :=
  certified_prime (a:=26) (f:=[(2, 7), (3, 3), (5, 3), (29, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p151 .nil))))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p72647 : Nat.Prime 72647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (5189, 1)]) (.cons p2 (.cons p7 (.cons p5189 .nil))) (by decide +kernel)
private theorem p10170581 : Nat.Prime 10170581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (72647, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p72647 .nil)))) (by decide +kernel)
private theorem p1891728067 : Nat.Prime 1891728067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (10170581, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p10170581 .nil)))) (by decide +kernel)
private theorem row10872 : Covered 10872 10873 :=
  one (certified_pair (j:=10872) (d:=33) p1891728001 p1891728067 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p1334327 : Nat.Prime 1334327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (191, 1), (499, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p499 .nil)))) (by decide +kernel)
private theorem p1892075687 : Nat.Prime 1892075687 :=
  certified_prime (a:=5) (f:=[(2, 1), (709, 1), (1334327, 1)]) (.cons p2 (.cons p709 (.cons p1334327 .nil))) (by decide +kernel)
private theorem p1915057 : Nat.Prime 1915057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p1892076317 : Nat.Prime 1892076317 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (19, 1), (1915057, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p1915057 .nil)))) (by decide +kernel)
private theorem row10873 : Covered 10873 10874 :=
  one (certified_pair (j:=10873) (d:=315) p1892075687 p1892076317 (by decide +kernel))
private theorem p1892423993 : Nat.Prime 1892423993 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (109, 1), (157, 1), (601, 1)]) (.cons p2 (.cons p23 (.cons p109 (.cons p157 (.cons p601 .nil))))) (by decide +kernel)
private theorem p189242401 : Nat.Prime 189242401 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (29, 1), (2719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p2719 .nil))))) (by decide +kernel)
private theorem p1892424011 : Nat.Prime 1892424011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (189242401, 1)]) (.cons p2 (.cons p5 (.cons p189242401 .nil))) (by decide +kernel)
private theorem row10874 : Covered 10874 10875 :=
  one (certified_pair (j:=10874) (d:=9) p1892423993 p1892424011 (by decide +kernel))
private theorem p44683 : Nat.Prime 44683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p677 .nil)))) (by decide +kernel)
private theorem p31546199 : Nat.Prime 31546199 :=
  certified_prime (a:=11) (f:=[(2, 1), (353, 1), (44683, 1)]) (.cons p2 (.cons p353 (.cons p44683 .nil))) (by decide +kernel)
private theorem p1892771941 : Nat.Prime 1892771941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31546199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31546199 .nil)))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p10331 : Nat.Prime 10331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p1033 .nil))) (by decide +kernel)
private theorem p20663 : Nat.Prime 20663 :=
  certified_prime (a:=5) (f:=[(2, 1), (10331, 1)]) (.cons p2 (.cons p10331 .nil)) (by decide +kernel)
private theorem p1892772127 : Nat.Prime 1892772127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (727, 1), (20663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p727 (.cons p20663 .nil))))) (by decide +kernel)
private theorem row10875 : Covered 10875 10876 :=
  one (certified_pair (j:=10875) (d:=93) p1892771941 p1892772127 (by decide +kernel))
private theorem p29231 : Nat.Prime 29231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p79 .nil)))) (by decide +kernel)
private theorem p526159 : Nat.Prime 526159 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (29231, 1)]) (.cons p2 (.cons p3 (.cons p29231 .nil))) (by decide +kernel)
private theorem p1893120083 : Nat.Prime 1893120083 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (257, 1), (526159, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p526159 .nil)))) (by decide +kernel)
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p9101539 : Nat.Prime 9101539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (31, 1), (5437, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p5437 .nil)))) (by decide +kernel)
private theorem p1893120113 : Nat.Prime 1893120113 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (9101539, 1)]) (.cons p2 (.cons p13 (.cons p9101539 .nil))) (by decide +kernel)
private theorem row10876 : Covered 10876 10877 :=
  one (certified_pair (j:=10876) (d:=15) p1893120083 p1893120113 (by decide +kernel))
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p99877 : Nat.Prime 99877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1893468167 : Nat.Prime 1893468167 :=
  certified_prime (a:=5) (f:=[(2, 1), (9479, 1), (99877, 1)]) (.cons p2 (.cons p9479 (.cons p99877 .nil))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p436283 : Nat.Prime 436283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (2833, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2833 .nil)))) (by decide +kernel)
private theorem p1893468221 : Nat.Prime 1893468221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (31, 1), (436283, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p436283 .nil))))) (by decide +kernel)
private theorem row10877 : Covered 10877 10878 :=
  one (certified_pair (j:=10877) (d:=27) p1893468167 p1893468221 (by decide +kernel))
private theorem p14149 : Nat.Prime 14149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p1893815353 : Nat.Prime 1893815353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (13, 2), (14149, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p14149 .nil))))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p16067 : Nat.Prime 16067 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (277, 1)]) (.cons p2 (.cons p29 (.cons p277 .nil))) (by decide +kernel)
private theorem p1893817291 : Nat.Prime 1893817291 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (3929, 1), (16067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3929 (.cons p16067 .nil))))) (by decide +kernel)
private theorem row10878 : Covered 10878 10879 :=
  one (certified_pair (j:=10878) (d:=969) p1893815353 p1893817291 (by decide +kernel))
private theorem p2810333 : Nat.Prime 2810333 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (29, 1), (3461, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p3461 .nil)))) (by decide +kernel)
private theorem p1894164443 : Nat.Prime 1894164443 :=
  certified_prime (a:=2) (f:=[(2, 1), (337, 1), (2810333, 1)]) (.cons p2 (.cons p337 (.cons p2810333 .nil))) (by decide +kernel)
private theorem p47354113 : Nat.Prime 47354113 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 3), (13, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p1894164521 : Nat.Prime 1894164521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (47354113, 1)]) (.cons p2 (.cons p5 (.cons p47354113 .nil))) (by decide +kernel)
private theorem row10879 : Covered 10879 10880 :=
  one (certified_pair (j:=10879) (d:=39) p1894164443 p1894164521 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p222779 : Nat.Prime 222779 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (29, 1), (167, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p167 .nil)))) (by decide +kernel)
private theorem p1894512617 : Nat.Prime 1894512617 :=
  certified_prime (a:=3) (f:=[(2, 3), (1063, 1), (222779, 1)]) (.cons p2 (.cons p1063 (.cons p222779 .nil))) (by decide +kernel)
private theorem p8747 : Nat.Prime 8747 :=
  certified_prime (a:=2) (f:=[(2, 1), (4373, 1)]) (.cons p2 (.cons p4373 .nil)) (by decide +kernel)
private theorem p1894512731 : Nat.Prime 1894512731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 2), (179, 1), (8747, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p179 (.cons p8747 .nil))))) (by decide +kernel)
private theorem row10880 : Covered 10880 10881 :=
  one (certified_pair (j:=10880) (d:=57) p1894512617 p1894512731 (by decide +kernel))
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p1894860757 : Nat.Prime 1894860757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (41, 1), (59, 1), (7253, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p59 (.cons p7253 .nil))))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p2653867 : Nat.Prime 2653867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (61, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2417 .nil)))) (by decide +kernel)
private theorem p1894861039 : Nat.Prime 1894861039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (2653867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2653867 .nil))))) (by decide +kernel)
private theorem row10881 : Covered 10881 10882 :=
  one (certified_pair (j:=10881) (d:=141) p1894860757 p1894861039 (by decide +kernel))
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p95621 : Nat.Prime 95621 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (683, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p683 .nil)))) (by decide +kernel)
private theorem p1895208221 : Nat.Prime 1895208221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (991, 1), (95621, 1)]) (.cons p2 (.cons p5 (.cons p991 (.cons p95621 .nil)))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1895210087 : Nat.Prime 1895210087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (73, 1), (263, 1), (641, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 (.cons p263 (.cons p641 .nil)))))) (by decide +kernel)
private theorem row10882 : Covered 10882 10883 :=
  one (certified_pair (j:=10882) (d:=933) p1895208221 p1895210087 (by decide +kernel))
private theorem p20269 : Nat.Prime 20269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p1895556881 : Nat.Prime 1895556881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (167, 1), (20269, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p167 (.cons p20269 .nil))))) (by decide +kernel)
private theorem p21169 : Nat.Prime 21169 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1778197 : Nat.Prime 1778197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (21169, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p21169 .nil)))) (by decide +kernel)
private theorem p1895558003 : Nat.Prime 1895558003 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (41, 1), (1778197, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p1778197 .nil)))) (by decide +kernel)
private theorem row10883 : Covered 10883 10884 :=
  one (certified_pair (j:=10883) (d:=561) p1895556881 p1895558003 (by decide +kernel))
private theorem p17477 : Nat.Prime 17477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (257, 1)]) (.cons p2 (.cons p17 (.cons p257 .nil))) (by decide +kernel)
private theorem p31598417 : Nat.Prime 31598417 :=
  certified_prime (a:=3) (f:=[(2, 4), (113, 1), (17477, 1)]) (.cons p2 (.cons p113 (.cons p17477 .nil))) (by decide +kernel)
private theorem p1895905021 : Nat.Prime 1895905021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31598417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31598417 .nil)))) (by decide +kernel)
private theorem p366997 : Nat.Prime 366997 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p257 .nil))))) (by decide +kernel)
private theorem p1895906503 : Nat.Prime 1895906503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (366997, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p366997 .nil))))) (by decide +kernel)
private theorem row10884 : Covered 10884 10885 :=
  one (certified_pair (j:=10884) (d:=741) p1895905021 p1895906503 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p37925057 : Nat.Prime 37925057 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (79, 1), (577, 1)]) (.cons p2 (.cons p13 (.cons p79 (.cons p577 .nil)))) (by decide +kernel)
private theorem p1896252851 : Nat.Prime 1896252851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (37925057, 1)]) (.cons p2 (.cons p5 (.cons p37925057 .nil))) (by decide +kernel)
private theorem p118515961 : Nat.Prime 118515961 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 5), (5, 1), (89, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p137 .nil))))) (by decide +kernel)
private theorem p1896255377 : Nat.Prime 1896255377 :=
  certified_prime (a:=3) (f:=[(2, 4), (118515961, 1)]) (.cons p2 (.cons p118515961 .nil)) (by decide +kernel)
private theorem row10885 : Covered 10885 10886 :=
  one (certified_pair (j:=10885) (d:=1263) p1896252851 p1896255377 (by decide +kernel))
private theorem p237075269 : Nat.Prime 237075269 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (601, 1), (5801, 1)]) (.cons p2 (.cons p17 (.cons p601 (.cons p5801 .nil)))) (by decide +kernel)
private theorem p1896602153 : Nat.Prime 1896602153 :=
  certified_prime (a:=3) (f:=[(2, 3), (237075269, 1)]) (.cons p2 (.cons p237075269 .nil)) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p104473 : Nat.Prime 104473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p1896602843 : Nat.Prime 1896602843 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (313, 1), (104473, 1)]) (.cons p2 (.cons p29 (.cons p313 (.cons p104473 .nil)))) (by decide +kernel)
private theorem row10886 : Covered 10886 10887 :=
  one (certified_pair (j:=10886) (d:=345) p1896602153 p1896602843 (by decide +kernel))
private theorem p48239 : Nat.Prime 48239 :=
  certified_prime (a:=7) (f:=[(2, 1), (89, 1), (271, 1)]) (.cons p2 (.cons p89 (.cons p271 .nil))) (by decide +kernel)
private theorem p1896950437 : Nat.Prime 1896950437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (113, 1), (48239, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p113 (.cons p48239 .nil))))) (by decide +kernel)
private theorem p7817 : Nat.Prime 7817 :=
  certified_prime (a:=3) (f:=[(2, 3), (977, 1)]) (.cons p2 (.cons p977 .nil)) (by decide +kernel)
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p1896951391 : Nat.Prime 1896951391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7817, 1), (8089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7817 (.cons p8089 .nil))))) (by decide +kernel)
private theorem row10887 : Covered 10887 10888 :=
  one (certified_pair (j:=10887) (d:=477) p1896950437 p1896951391 (by decide +kernel))
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p1897299197 : Nat.Prime 1897299197 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (47, 1), (181, 1), (4289, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p181 (.cons p4289 .nil))))) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p948649763 : Nat.Prime 948649763 :=
  certified_prime (a:=2) (f:=[(2, 1), (317, 1), (397, 1), (3769, 1)]) (.cons p2 (.cons p317 (.cons p397 (.cons p3769 .nil)))) (by decide +kernel)
private theorem p1897299527 : Nat.Prime 1897299527 :=
  certified_prime (a:=5) (f:=[(2, 1), (948649763, 1)]) (.cons p2 (.cons p948649763 .nil)) (by decide +kernel)
private theorem row10888 : Covered 10888 10889 :=
  one (certified_pair (j:=10888) (d:=165) p1897299197 p1897299527 (by decide +kernel))
private theorem p51803 : Nat.Prime 51803 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (439, 1)]) (.cons p2 (.cons p59 (.cons p439 .nil))) (by decide +kernel)
private theorem p1897647497 : Nat.Prime 1897647497 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (241, 1), (51803, 1)]) (.cons p2 (.cons p19 (.cons p241 (.cons p51803 .nil)))) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p2766251 : Nat.Prime 2766251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (2213, 1)]) (.cons p2 (.cons p5 (.cons p2213 .nil))) (by decide +kernel)
private theorem p1897648187 : Nat.Prime 1897648187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (2766251, 1)]) (.cons p2 (.cons p7 (.cons p2766251 .nil))) (by decide +kernel)
private theorem row10889 : Covered 10889 10890 :=
  one (certified_pair (j:=10889) (d:=345) p1897647497 p1897648187 (by decide +kernel))
private theorem p15063463 : Nat.Prime 15063463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (61, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p269 .nil))))) (by decide +kernel)
private theorem p1897996339 : Nat.Prime 1897996339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (15063463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p15063463 .nil)))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1897996369 : Nat.Prime 1897996369 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (67, 1), (331, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p331 (.cons p1783 .nil))))) (by decide +kernel)
private theorem row10890 : Covered 10890 10891 :=
  one (certified_pair (j:=10890) (d:=15) p1897996339 p1897996369 (by decide +kernel))
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p1898344703 : Nat.Prime 1898344703 :=
  certified_prime (a:=5) (f:=[(2, 1), (271, 1), (499, 1), (7019, 1)]) (.cons p2 (.cons p271 (.cons p499 (.cons p7019 .nil)))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p146749 : Nat.Prime 146749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p67798039 : Nat.Prime 67798039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (146749, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p146749 .nil))))) (by decide +kernel)
private theorem p1898345093 : Nat.Prime 1898345093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67798039, 1)]) (.cons p2 (.cons p7 (.cons p67798039 .nil))) (by decide +kernel)
private theorem row10891 : Covered 10891 10892 :=
  one (certified_pair (j:=10891) (d:=195) p1898344703 p1898345093 (by decide +kernel))
private theorem p792443 : Nat.Prime 792443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 2), (107, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1898693429 : Nat.Prime 1898693429 :=
  certified_prime (a:=2) (f:=[(2, 2), (599, 1), (792443, 1)]) (.cons p2 (.cons p599 (.cons p792443 .nil))) (by decide +kernel)
private theorem p1898693519 : Nat.Prime 1898693519 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (31, 1), (41, 1), (53, 1), (829, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p41 (.cons p53 (.cons p829 .nil)))))) (by decide +kernel)
private theorem row10892 : Covered 10892 10893 :=
  one (certified_pair (j:=10892) (d:=45) p1898693429 p1898693519 (by decide +kernel))
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p1899041257 : Nat.Prime 1899041257 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 2), (7, 2), (193, 1), (2789, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 (.cons p2789 .nil))))) (by decide +kernel)
private theorem p34781 : Nat.Prime 34781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p47 .nil)))) (by decide +kernel)
private theorem p6330143 : Nat.Prime 6330143 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (34781, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p34781 .nil)))) (by decide +kernel)
private theorem p316507151 : Nat.Prime 316507151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (6330143, 1)]) (.cons p2 (.cons p5 (.cons p6330143 .nil))) (by decide +kernel)
private theorem p1899042907 : Nat.Prime 1899042907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (316507151, 1)]) (.cons p2 (.cons p3 (.cons p316507151 .nil))) (by decide +kernel)
private theorem row10893 : Covered 10893 10894 :=
  one (certified_pair (j:=10893) (d:=825) p1899041257 p1899042907 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1899390221 : Nat.Prime 1899390221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (271, 1), (3851, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p271 (.cons p3851 .nil)))))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p455053 : Nat.Prime 455053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (2917, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2917 .nil)))) (by decide +kernel)
private theorem p1899391223 : Nat.Prime 1899391223 :=
  certified_prime (a:=5) (f:=[(2, 1), (2087, 1), (455053, 1)]) (.cons p2 (.cons p2087 (.cons p455053 .nil))) (by decide +kernel)
private theorem row10894 : Covered 10894 10895 :=
  one (certified_pair (j:=10894) (d:=501) p1899390221 p1899391223 (by decide +kernel))
private theorem p118733701 : Nat.Prime 118733701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (109, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p3631 .nil))))) (by decide +kernel)
private theorem p1899739217 : Nat.Prime 1899739217 :=
  certified_prime (a:=3) (f:=[(2, 4), (118733701, 1)]) (.cons p2 (.cons p118733701 .nil)) (by decide +kernel)
private theorem p1899739571 : Nat.Prime 1899739571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (149, 2), (199, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p149 (.cons p199 .nil))))) (by decide +kernel)
private theorem row10895 : Covered 10895 10896 :=
  one (certified_pair (j:=10895) (d:=177) p1899739217 p1899739571 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10613 : Nat.Prime 10613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p379 .nil))) (by decide +kernel)
private theorem p1900087843 : Nat.Prime 1900087843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (563, 1), (10613, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p563 (.cons p10613 .nil))))) (by decide +kernel)
private theorem p227501 : Nat.Prime 227501 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 4), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1900088353 : Nat.Prime 1900088353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1), (227501, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p227501 .nil)))) (by decide +kernel)
private theorem row10896 : Covered 10896 10897 :=
  one (certified_pair (j:=10896) (d:=255) p1900087843 p1900088353 (by decide +kernel))
private theorem p17029 : Nat.Prime 17029 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5278991 : Nat.Prime 5278991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (17029, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p17029 .nil)))) (by decide +kernel)
private theorem p190043677 : Nat.Prime 190043677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5278991, 1)]) (.cons p2 (.cons p3 (.cons p5278991 .nil))) (by decide +kernel)
private theorem p1900436771 : Nat.Prime 1900436771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (190043677, 1)]) (.cons p2 (.cons p5 (.cons p190043677 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p41647 : Nat.Prime 41647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p631 .nil)))) (by decide +kernel)
private theorem p1915763 : Nat.Prime 1915763 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (41647, 1)]) (.cons p2 (.cons p23 (.cons p41647 .nil))) (by decide +kernel)
private theorem p1900436897 : Nat.Prime 1900436897 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (1915763, 1)]) (.cons p2 (.cons p31 (.cons p1915763 .nil))) (by decide +kernel)
private theorem row10897 : Covered 10897 10898 :=
  one (certified_pair (j:=10897) (d:=63) p1900436771 p1900436897 (by decide +kernel))
private theorem p1555471 : Nat.Prime 1555471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p823 .nil))))) (by decide +kernel)
private theorem p1900785563 : Nat.Prime 1900785563 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (47, 1), (1555471, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p1555471 .nil)))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1900785641 : Nat.Prime 1900785641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (17, 1), (53, 1), (4057, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p53 (.cons p4057 .nil)))))) (by decide +kernel)
private theorem row10898 : Covered 10898 10899 :=
  one (certified_pair (j:=10898) (d:=39) p1900785563 p1900785641 (by decide +kernel))
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p1901133433 : Nat.Prime 1901133433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (409, 1), (5869, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p409 (.cons p5869 .nil))))) (by decide +kernel)
private theorem p63371179 : Nat.Prime 63371179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (107, 1), (2531, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 (.cons p2531 .nil))))) (by decide +kernel)
private theorem p1901135371 : Nat.Prime 1901135371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (63371179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p63371179 .nil)))) (by decide +kernel)
private theorem row10899 : Covered 10899 10900 :=
  one (certified_pair (j:=10899) (d:=969) p1901133433 p1901135371 (by decide +kernel))
private theorem p270097 : Nat.Prime 270097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p331 .nil)))) (by decide +kernel)
private theorem p237685361 : Nat.Prime 237685361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (270097, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p270097 .nil)))) (by decide +kernel)
private theorem p1901482889 : Nat.Prime 1901482889 :=
  certified_prime (a:=3) (f:=[(2, 3), (237685361, 1)]) (.cons p2 (.cons p237685361 .nil)) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p950741789 : Nat.Prime 950741789 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (89, 2), (811, 1)]) (.cons p2 (.cons p37 (.cons p89 (.cons p811 .nil)))) (by decide +kernel)
private theorem p1901483579 : Nat.Prime 1901483579 :=
  certified_prime (a:=2) (f:=[(2, 1), (950741789, 1)]) (.cons p2 (.cons p950741789 .nil)) (by decide +kernel)
private theorem row10900 : Covered 10900 10901 :=
  one (certified_pair (j:=10900) (d:=345) p1901482889 p1901483579 (by decide +kernel))
private theorem p4661353 : Nat.Prime 4661353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (101, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p641 .nil)))) (by decide +kernel)
private theorem p475458007 : Nat.Prime 475458007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (4661353, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4661353 .nil)))) (by decide +kernel)
private theorem p1901832029 : Nat.Prime 1901832029 :=
  certified_prime (a:=2) (f:=[(2, 2), (475458007, 1)]) (.cons p2 (.cons p475458007 .nil)) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1901832167 : Nat.Prime 1901832167 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (163, 1), (281, 1), (1597, 1)]) (.cons p2 (.cons p13 (.cons p163 (.cons p281 (.cons p1597 .nil))))) (by decide +kernel)
private theorem row10901 : Covered 10901 10902 :=
  one (certified_pair (j:=10901) (d:=69) p1901832029 p1901832167 (by decide +kernel))
private theorem p9511 : Nat.Prime 9511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p317 .nil)))) (by decide +kernel)
private theorem p1902180979 : Nat.Prime 1902180979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41, 1), (271, 1), (9511, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p271 (.cons p9511 .nil))))) (by decide +kernel)
private theorem p435481 : Nat.Prime 435481 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p191 .nil))))) (by decide +kernel)
private theorem p1902181009 : Nat.Prime 1902181009 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (435481, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p435481 .nil))))) (by decide +kernel)
private theorem row10902 : Covered 10902 10903 :=
  one (certified_pair (j:=10902) (d:=15) p1902180979 p1902181009 (by decide +kernel))
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p46279 : Nat.Prime 46279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p1902529691 : Nat.Prime 1902529691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (4111, 1), (46279, 1)]) (.cons p2 (.cons p5 (.cons p4111 (.cons p46279 .nil)))) (by decide +kernel)
private theorem p8200561 : Nat.Prime 8200561 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (47, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p727 .nil))))) (by decide +kernel)
private theorem p1902530153 : Nat.Prime 1902530153 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (8200561, 1)]) (.cons p2 (.cons p29 (.cons p8200561 .nil))) (by decide +kernel)
private theorem row10903 : Covered 10903 10904 :=
  one (certified_pair (j:=10903) (d:=231) p1902529691 p1902530153 (by decide +kernel))
private theorem p4509191 : Nat.Prime 4509191 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (1741, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p1741 .nil))))) (by decide +kernel)
private theorem p1902878603 : Nat.Prime 1902878603 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (4509191, 1)]) (.cons p2 (.cons p211 (.cons p4509191 .nil))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p40213 : Nat.Prime 40213 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p1902879161 : Nat.Prime 1902879161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (13, 2), (40213, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p40213 .nil))))) (by decide +kernel)
private theorem row10904 : Covered 10904 10905 :=
  one (certified_pair (j:=10904) (d:=279) p1902878603 p1902879161 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p35244959 : Nat.Prime 35244959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (1039, 1), (2423, 1)]) (.cons p2 (.cons p7 (.cons p1039 (.cons p2423 .nil)))) (by decide +kernel)
private theorem p1903227787 : Nat.Prime 1903227787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (35244959, 1)]) (.cons p2 (.cons p3 (.cons p35244959 .nil))) (by decide +kernel)
private theorem p15860233 : Nat.Prime 15860233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (101, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p727 .nil)))) (by decide +kernel)
private theorem p1903227961 : Nat.Prime 1903227961 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (15860233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15860233 .nil)))) (by decide +kernel)
private theorem row10905 : Covered 10905 10906 :=
  one (certified_pair (j:=10905) (d:=87) p1903227787 p1903227961 (by decide +kernel))
private theorem p1903576349 : Nat.Prime 1903576349 :=
  certified_prime (a:=2) (f:=[(2, 2), (269, 1), (463, 1), (3821, 1)]) (.cons p2 (.cons p269 (.cons p463 (.cons p3821 .nil)))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p3100289 : Nat.Prime 3100289 :=
  certified_prime (a:=3) (f:=[(2, 7), (53, 1), (457, 1)]) (.cons p2 (.cons p53 (.cons p457 .nil))) (by decide +kernel)
private theorem p1903577447 : Nat.Prime 1903577447 :=
  certified_prime (a:=5) (f:=[(2, 1), (307, 1), (3100289, 1)]) (.cons p2 (.cons p307 (.cons p3100289 .nil))) (by decide +kernel)
private theorem row10906 : Covered 10906 10907 :=
  one (certified_pair (j:=10906) (d:=549) p1903576349 p1903577447 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p6610853 : Nat.Prime 6610853 :=
  certified_prime (a:=2) (f:=[(2, 2), (467, 1), (3539, 1)]) (.cons p2 (.cons p467 (.cons p3539 .nil))) (by decide +kernel)
private theorem p475981417 : Nat.Prime 475981417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (6610853, 1)]) (.cons p2 (.cons p3 (.cons p6610853 .nil))) (by decide +kernel)
private theorem p1903925669 : Nat.Prime 1903925669 :=
  certified_prime (a:=2) (f:=[(2, 2), (475981417, 1)]) (.cons p2 (.cons p475981417 .nil)) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p229223 : Nat.Prime 229223 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (2339, 1)]) (.cons p2 (.cons p7 (.cons p2339 .nil))) (by decide +kernel)
private theorem p1903926239 : Nat.Prime 1903926239 :=
  certified_prime (a:=13) (f:=[(2, 1), (4153, 1), (229223, 1)]) (.cons p2 (.cons p4153 (.cons p229223 .nil))) (by decide +kernel)
private theorem row10907 : Covered 10907 10908 :=
  one (certified_pair (j:=10907) (d:=285) p1903925669 p1903926239 (by decide +kernel))
private theorem p1904274313 : Nat.Prime 1904274313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (53, 1), (83, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p83 (.cons p1061 .nil)))))) (by decide +kernel)
private theorem p30241 : Nat.Prime 30241 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1904275771 : Nat.Prime 1904275771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2099, 1), (30241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2099 (.cons p30241 .nil))))) (by decide +kernel)
private theorem row10908 : Covered 10908 10909 :=
  one (certified_pair (j:=10908) (d:=729) p1904274313 p1904275771 (by decide +kernel))
private theorem p16741 : Nat.Prime 16741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1904623571 : Nat.Prime 1904623571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (367, 1), (16741, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p367 (.cons p16741 .nil))))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p27479 : Nat.Prime 27479 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (1249, 1)]) (.cons p2 (.cons p11 (.cons p1249 .nil))) (by decide +kernel)
private theorem p6265213 : Nat.Prime 6265213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (27479, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p27479 .nil)))) (by decide +kernel)
private theorem p1904624753 : Nat.Prime 1904624753 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (6265213, 1)]) (.cons p2 (.cons p19 (.cons p6265213 .nil))) (by decide +kernel)
private theorem row10909 : Covered 10909 10910 :=
  one (certified_pair (j:=10909) (d:=591) p1904623571 p1904624753 (by decide +kernel))
private theorem p1904973251 : Nat.Prime 1904973251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (17, 1), (19, 1), (31, 1), (761, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p31 (.cons p761 .nil)))))) (by decide +kernel)
private theorem p34651 : Nat.Prime 34651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1904973377 : Nat.Prime 1904973377 :=
  certified_prime (a:=3) (f:=[(2, 6), (859, 1), (34651, 1)]) (.cons p2 (.cons p859 (.cons p34651 .nil))) (by decide +kernel)
private theorem row10910 : Covered 10910 10911 :=
  one (certified_pair (j:=10910) (d:=63) p1904973251 p1904973377 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p513841 : Nat.Prime 513841 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2141 .nil)))) (by decide +kernel)
private theorem p1905322429 : Nat.Prime 1905322429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (103, 1), (513841, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p513841 .nil)))) (by decide +kernel)
private theorem p8111 : Nat.Prime 8111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p1905322567 : Nat.Prime 1905322567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (17, 1), (47, 1), (8111, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p47 (.cons p8111 .nil)))))) (by decide +kernel)
private theorem row10911 : Covered 10911 10912 :=
  one (certified_pair (j:=10911) (d:=69) p1905322429 p1905322567 (by decide +kernel))
private theorem p60923 : Nat.Prime 60923 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (367, 1)]) (.cons p2 (.cons p83 (.cons p367 .nil))) (by decide +kernel)
private theorem p1905671441 : Nat.Prime 1905671441 :=
  certified_prime (a:=13) (f:=[(2, 4), (5, 1), (17, 1), (23, 1), (60923, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p60923 .nil))))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p7006147 : Nat.Prime 7006147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (107, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p952835993 : Nat.Prime 952835993 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (7006147, 1)]) (.cons p2 (.cons p17 (.cons p7006147 .nil))) (by decide +kernel)
private theorem p1905671987 : Nat.Prime 1905671987 :=
  certified_prime (a:=2) (f:=[(2, 1), (952835993, 1)]) (.cons p2 (.cons p952835993 .nil)) (by decide +kernel)
private theorem row10912 : Covered 10912 10913 :=
  one (certified_pair (j:=10912) (d:=273) p1905671441 p1905671987 (by decide +kernel))
private theorem p24281 : Nat.Prime 24281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p607 .nil))) (by decide +kernel)
private theorem p48563 : Nat.Prime 48563 :=
  certified_prime (a:=2) (f:=[(2, 1), (24281, 1)]) (.cons p2 (.cons p24281 .nil)) (by decide +kernel)
private theorem p97127 : Nat.Prime 97127 :=
  certified_prime (a:=5) (f:=[(2, 1), (48563, 1)]) (.cons p2 (.cons p48563 .nil)) (by decide +kernel)
private theorem p43318643 : Nat.Prime 43318643 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (97127, 1)]) (.cons p2 (.cons p223 (.cons p97127 .nil))) (by decide +kernel)
private theorem p1906020293 : Nat.Prime 1906020293 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (43318643, 1)]) (.cons p2 (.cons p11 (.cons p43318643 .nil))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p30341 : Nat.Prime 30341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p190602163 : Nat.Prime 190602163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (349, 1), (30341, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p30341 .nil)))) (by decide +kernel)
private theorem p1906021631 : Nat.Prime 1906021631 :=
  certified_prime (a:=37) (f:=[(2, 1), (5, 1), (190602163, 1)]) (.cons p2 (.cons p5 (.cons p190602163 .nil))) (by decide +kernel)
private theorem row10913 : Covered 10913 10914 :=
  one (certified_pair (j:=10913) (d:=669) p1906020293 p1906021631 (by decide +kernel))
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p52954721 : Nat.Prime 52954721 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (13, 1), (3637, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p3637 .nil))))) (by decide +kernel)
private theorem p1906369957 : Nat.Prime 1906369957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (52954721, 1)]) (.cons p2 (.cons p3 (.cons p52954721 .nil))) (by decide +kernel)
private theorem p72211 : Nat.Prime 72211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p83 .nil))))) (by decide +kernel)
private theorem p15886421 : Nat.Prime 15886421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (72211, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p72211 .nil)))) (by decide +kernel)
private theorem p317728421 : Nat.Prime 317728421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (15886421, 1)]) (.cons p2 (.cons p5 (.cons p15886421 .nil))) (by decide +kernel)
private theorem p1906370527 : Nat.Prime 1906370527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (317728421, 1)]) (.cons p2 (.cons p3 (.cons p317728421 .nil))) (by decide +kernel)
private theorem row10914 : Covered 10914 10915 :=
  one (certified_pair (j:=10914) (d:=285) p1906369957 p1906370527 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p44483 : Nat.Prime 44483 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (967, 1)]) (.cons p2 (.cons p23 (.cons p967 .nil))) (by decide +kernel)
private theorem p476679829 : Nat.Prime 476679829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (47, 1), (44483, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 (.cons p44483 .nil))))) (by decide +kernel)
private theorem p1906719317 : Nat.Prime 1906719317 :=
  certified_prime (a:=2) (f:=[(2, 2), (476679829, 1)]) (.cons p2 (.cons p476679829 .nil)) (by decide +kernel)
private theorem p7331 : Nat.Prime 7331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p733 .nil))) (by decide +kernel)
private theorem p1906719791 : Nat.Prime 1906719791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (839, 1), (7331, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p839 (.cons p7331 .nil))))) (by decide +kernel)
private theorem row10915 : Covered 10915 10916 :=
  one (certified_pair (j:=10915) (d:=237) p1906719317 p1906719791 (by decide +kernel))
private theorem p1907068829 : Nat.Prime 1907068829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (23, 1), (433, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p433 (.cons p977 .nil))))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p376891 : Nat.Prime 376891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p739 .nil))))) (by decide +kernel)
private theorem p3768911 : Nat.Prime 3768911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (376891, 1)]) (.cons p2 (.cons p5 (.cons p376891 .nil))) (by decide +kernel)
private theorem p1907068967 : Nat.Prime 1907068967 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (23, 1), (3768911, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p3768911 .nil)))) (by decide +kernel)
private theorem row10916 : Covered 10916 10917 :=
  one (certified_pair (j:=10916) (d:=69) p1907068829 p1907068967 (by decide +kernel))
private theorem p79475749 : Nat.Prime 79475749 :=
  certified_prime (a:=31) (f:=[(2, 2), (3, 1), (11, 1), (17, 1), (107, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p107 (.cons p331 .nil)))))) (by decide +kernel)
private theorem p1907417977 : Nat.Prime 1907417977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (79475749, 1)]) (.cons p2 (.cons p3 (.cons p79475749 .nil))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p31790309 : Nat.Prime 31790309 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (617, 1), (1171, 1)]) (.cons p2 (.cons p11 (.cons p617 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p63580619 : Nat.Prime 63580619 :=
  certified_prime (a:=2) (f:=[(2, 1), (31790309, 1)]) (.cons p2 (.cons p31790309 .nil)) (by decide +kernel)
private theorem p1907418571 : Nat.Prime 1907418571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (63580619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p63580619 .nil)))) (by decide +kernel)
private theorem row10917 : Covered 10917 10918 :=
  one (certified_pair (j:=10917) (d:=297) p1907417977 p1907418571 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p190776709 : Nat.Prime 190776709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (599, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p983 .nil)))) (by decide +kernel)
private theorem p1907767091 : Nat.Prime 1907767091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (190776709, 1)]) (.cons p2 (.cons p5 (.cons p190776709 .nil))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p89449 : Nat.Prime 89449 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (3727, 1)]) (.cons p2 (.cons p3 (.cons p3727 .nil))) (by decide +kernel)
private theorem p1907768273 : Nat.Prime 1907768273 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (43, 1), (89449, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p89449 .nil)))) (by decide +kernel)
private theorem row10918 : Covered 10918 10919 :=
  one (certified_pair (j:=10918) (d:=591) p1907767091 p1907768273 (by decide +kernel))
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p10559 : Nat.Prime 10559 :=
  certified_prime (a:=23) (f:=[(2, 1), (5279, 1)]) (.cons p2 (.cons p5279 .nil)) (by decide +kernel)
private theorem p1908116891 : Nat.Prime 1908116891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (1063, 1), (10559, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1063 (.cons p10559 .nil))))) (by decide +kernel)
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p10370203 : Nat.Prime 10370203 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (467, 1), (3701, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p3701 .nil)))) (by decide +kernel)
private theorem p1908117353 : Nat.Prime 1908117353 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (10370203, 1)]) (.cons p2 (.cons p23 (.cons p10370203 .nil))) (by decide +kernel)
private theorem row10919 : Covered 10919 10920 :=
  one (certified_pair (j:=10919) (d:=231) p1908116891 p1908117353 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p13829467 : Nat.Prime 13829467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (17, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2767 .nil))))) (by decide +kernel)
private theorem p1908466447 : Nat.Prime 1908466447 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (23, 1), (13829467, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p13829467 .nil)))) (by decide +kernel)
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1908466741 : Nat.Prime 1908466741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (61, 1), (73, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p73 (.cons p2381 .nil)))))) (by decide +kernel)
private theorem row10920 : Covered 10920 10921 :=
  one (certified_pair (j:=10920) (d:=147) p1908466447 p1908466741 (by decide +kernel))
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p722489 : Nat.Prime 722489 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (6947, 1)]) (.cons p2 (.cons p13 (.cons p6947 .nil))) (by decide +kernel)
private theorem p1908815939 : Nat.Prime 1908815939 :=
  certified_prime (a:=2) (f:=[(2, 1), (1321, 1), (722489, 1)]) (.cons p2 (.cons p1321 (.cons p722489 .nil))) (by decide +kernel)
private theorem p210037 : Nat.Prime 210037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p761 .nil)))) (by decide +kernel)
private theorem p1908816257 : Nat.Prime 1908816257 :=
  certified_prime (a:=3) (f:=[(2, 7), (71, 1), (210037, 1)]) (.cons p2 (.cons p71 (.cons p210037 .nil))) (by decide +kernel)
private theorem row10921 : Covered 10921 10922 :=
  one (certified_pair (j:=10921) (d:=159) p1908815939 p1908816257 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p47729131 : Nat.Prime 47729131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (353, 1), (4507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 (.cons p4507 .nil))))) (by decide +kernel)
private theorem p1909165241 : Nat.Prime 1909165241 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (47729131, 1)]) (.cons p2 (.cons p5 (.cons p47729131 .nil))) (by decide +kernel)
private theorem p183151 : Nat.Prime 183151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p954583013 : Nat.Prime 954583013 :=
  certified_prime (a:=2) (f:=[(2, 2), (1303, 1), (183151, 1)]) (.cons p2 (.cons p1303 (.cons p183151 .nil))) (by decide +kernel)
private theorem p1909166027 : Nat.Prime 1909166027 :=
  certified_prime (a:=2) (f:=[(2, 1), (954583013, 1)]) (.cons p2 (.cons p954583013 .nil)) (by decide +kernel)
private theorem row10922 : Covered 10922 10923 :=
  one (certified_pair (j:=10922) (d:=393) p1909165241 p1909166027 (by decide +kernel))
private theorem p217981 : Nat.Prime 217981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p173 .nil))))) (by decide +kernel)
private theorem p2179811 : Nat.Prime 2179811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (217981, 1)]) (.cons p2 (.cons p5 (.cons p217981 .nil))) (by decide +kernel)
private theorem p1909514437 : Nat.Prime 1909514437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (2179811, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p2179811 .nil)))) (by decide +kernel)
private theorem p318252661 : Nat.Prime 318252661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19, 1), (41, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p41 (.cons p619 .nil))))))) (by decide +kernel)
private theorem p1909515967 : Nat.Prime 1909515967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (318252661, 1)]) (.cons p2 (.cons p3 (.cons p318252661 .nil))) (by decide +kernel)
private theorem row10923 : Covered 10923 10924 :=
  one (certified_pair (j:=10923) (d:=765) p1909514437 p1909515967 (by decide +kernel))
private theorem p21703009 : Nat.Prime 21703009 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (331, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p683 .nil)))) (by decide +kernel)
private theorem p1909864793 : Nat.Prime 1909864793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (21703009, 1)]) (.cons p2 (.cons p11 (.cons p21703009 .nil))) (by decide +kernel)
private theorem p8893 : Nat.Prime 8893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p462437 : Nat.Prime 462437 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (8893, 1)]) (.cons p2 (.cons p13 (.cons p8893 .nil))) (by decide +kernel)
private theorem p1909864811 : Nat.Prime 1909864811 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (59, 1), (462437, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p462437 .nil))))) (by decide +kernel)
private theorem row10924 : Covered 10924 10925 :=
  one (certified_pair (j:=10924) (d:=9) p1909864793 p1909864811 (by decide +kernel))
private theorem p8641 : Nat.Prime 8641 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7828747 : Nat.Prime 7828747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (8641, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p8641 .nil)))) (by decide +kernel)
private theorem p1910214269 : Nat.Prime 1910214269 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (7828747, 1)]) (.cons p2 (.cons p61 (.cons p7828747 .nil))) (by decide +kernel)
private theorem p9846467 : Nat.Prime 9846467 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (337, 1), (2087, 1)]) (.cons p2 (.cons p7 (.cons p337 (.cons p2087 .nil)))) (by decide +kernel)
private theorem p1910214599 : Nat.Prime 1910214599 :=
  certified_prime (a:=13) (f:=[(2, 1), (97, 1), (9846467, 1)]) (.cons p2 (.cons p97 (.cons p9846467 .nil))) (by decide +kernel)
private theorem row10925 : Covered 10925 10926 :=
  one (certified_pair (j:=10925) (d:=165) p1910214269 p1910214599 (by decide +kernel))
private theorem p6133 : Nat.Prime 6133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p245321 : Nat.Prime 245321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (6133, 1)]) (.cons p2 (.cons p5 (.cons p6133 .nil))) (by decide +kernel)
private theorem p490643 : Nat.Prime 490643 :=
  certified_prime (a:=2) (f:=[(2, 1), (245321, 1)]) (.cons p2 (.cons p245321 .nil)) (by decide +kernel)
private theorem p1910563843 : Nat.Prime 1910563843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (59, 1), (490643, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p490643 .nil))))) (by decide +kernel)
private theorem p1910564353 : Nat.Prime 1910564353 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 2), (53, 1), (7823, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p7823 .nil)))) (by decide +kernel)
private theorem row10926 : Covered 10926 10927 :=
  one (certified_pair (j:=10926) (d:=255) p1910563843 p1910564353 (by decide +kernel))
private theorem p7705297 : Nat.Prime 7705297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (73, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p733 .nil)))) (by decide +kernel)
private theorem p955456829 : Nat.Prime 955456829 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (7705297, 1)]) (.cons p2 (.cons p31 (.cons p7705297 .nil))) (by decide +kernel)
private theorem p1910913659 : Nat.Prime 1910913659 :=
  certified_prime (a:=2) (f:=[(2, 1), (955456829, 1)]) (.cons p2 (.cons p955456829 .nil)) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p1910913929 : Nat.Prime 1910913929 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (1217, 1), (2549, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1217 (.cons p2549 .nil))))) (by decide +kernel)
private theorem row10927 : Covered 10927 10928 :=
  one (certified_pair (j:=10927) (d:=135) p1910913659 p1910913929 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p13033 : Nat.Prime 13033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p20774603 : Nat.Prime 20774603 :=
  certified_prime (a:=2) (f:=[(2, 1), (797, 1), (13033, 1)]) (.cons p2 (.cons p797 (.cons p13033 .nil))) (by decide +kernel)
private theorem p1911263477 : Nat.Prime 1911263477 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (20774603, 1)]) (.cons p2 (.cons p23 (.cons p20774603 .nil))) (by decide +kernel)
private theorem p11047 : Nat.Prime 11047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p955631783 : Nat.Prime 955631783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (167, 1), (11047, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p167 (.cons p11047 .nil))))) (by decide +kernel)
private theorem p1911263567 : Nat.Prime 1911263567 :=
  certified_prime (a:=5) (f:=[(2, 1), (955631783, 1)]) (.cons p2 (.cons p955631783 .nil)) (by decide +kernel)
private theorem row10928 : Covered 10928 10929 :=
  one (certified_pair (j:=10928) (d:=45) p1911263477 p1911263567 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p829693 : Nat.Prime 829693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p4978159 : Nat.Prime 4978159 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (829693, 1)]) (.cons p2 (.cons p3 (.cons p829693 .nil))) (by decide +kernel)
private theorem p1911613057 : Nat.Prime 1911613057 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 1), (4978159, 1)]) (.cons p2 (.cons p3 (.cons p4978159 .nil))) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p28963841 : Nat.Prime 28963841 :=
  certified_prime (a:=6) (f:=[(2, 10), (5, 1), (5657, 1)]) (.cons p2 (.cons p5 (.cons p5657 .nil))) (by decide +kernel)
private theorem p1911613507 : Nat.Prime 1911613507 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (28963841, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p28963841 .nil)))) (by decide +kernel)
private theorem row10929 : Covered 10929 10930 :=
  one (certified_pair (j:=10929) (d:=225) p1911613057 p1911613507 (by decide +kernel))
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p63331 : Nat.Prime 63331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2111 .nil)))) (by decide +kernel)
private theorem p1911962891 : Nat.Prime 1911962891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3019, 1), (63331, 1)]) (.cons p2 (.cons p5 (.cons p3019 (.cons p63331 .nil)))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p37643 : Nat.Prime 37643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1911963257 : Nat.Prime 1911963257 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (907, 1), (37643, 1)]) (.cons p2 (.cons p7 (.cons p907 (.cons p37643 .nil)))) (by decide +kernel)
private theorem row10930 : Covered 10930 10931 :=
  one (certified_pair (j:=10930) (d:=183) p1911962891 p1911963257 (by decide +kernel))
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p9311 : Nat.Prime 9311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1912311803 : Nat.Prime 1912311803 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (997, 1), (9311, 1)]) (.cons p2 (.cons p103 (.cons p997 (.cons p9311 .nil)))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p11491 : Nat.Prime 11491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p68947 : Nat.Prime 68947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11491, 1)]) (.cons p2 (.cons p3 (.cons p11491 .nil))) (by decide +kernel)
private theorem p1912313993 : Nat.Prime 1912313993 :=
  certified_prime (a:=3) (f:=[(2, 3), (3467, 1), (68947, 1)]) (.cons p2 (.cons p3467 (.cons p68947 .nil))) (by decide +kernel)
private theorem row10931 : Covered 10931 10932 :=
  one (certified_pair (j:=10931) (d:=1095) p1912311803 p1912313993 (by decide +kernel))
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p218191 : Nat.Prime 218191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1039 .nil))))) (by decide +kernel)
private theorem p1912662307 : Nat.Prime 1912662307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (487, 1), (218191, 1)]) (.cons p2 (.cons p3 (.cons p487 (.cons p218191 .nil)))) (by decide +kernel)
private theorem p1912663201 : Nat.Prime 1912663201 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (5, 2), (7, 1), (17, 1), (37, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p37 (.cons p181 .nil))))))) (by decide +kernel)
private theorem row10932 : Covered 10932 10933 :=
  one (certified_pair (j:=10932) (d:=447) p1912662307 p1912663201 (by decide +kernel))
private theorem p1347191 : Nat.Prime 1347191 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (13, 1), (43, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 (.cons p241 .nil))))) (by decide +kernel)
private theorem p2694383 : Nat.Prime 2694383 :=
  certified_prime (a:=5) (f:=[(2, 1), (1347191, 1)]) (.cons p2 (.cons p1347191 .nil)) (by decide +kernel)
private theorem p1913011931 : Nat.Prime 1913011931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (2694383, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p2694383 .nil)))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p666091 : Nat.Prime 666091 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (2467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2467 .nil)))) (by decide +kernel)
private theorem p1913013353 : Nat.Prime 1913013353 :=
  certified_prime (a:=3) (f:=[(2, 3), (359, 1), (666091, 1)]) (.cons p2 (.cons p359 (.cons p666091 .nil))) (by decide +kernel)
private theorem row10933 : Covered 10933 10934 :=
  one (certified_pair (j:=10933) (d:=711) p1913011931 p1913013353 (by decide +kernel))
private theorem p1913362331 : Nat.Prime 1913362331 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (59, 1), (113, 1), (2609, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 (.cons p113 (.cons p2609 .nil)))))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p21089 : Nat.Prime 21089 :=
  certified_prime (a:=3) (f:=[(2, 5), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p1913362793 : Nat.Prime 1913362793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1031, 1), (21089, 1)]) (.cons p2 (.cons p11 (.cons p1031 (.cons p21089 .nil)))) (by decide +kernel)
private theorem row10934 : Covered 10934 10935 :=
  one (certified_pair (j:=10934) (d:=231) p1913362331 p1913362793 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p55441 : Nat.Prime 55441 :=
  certified_prime (a:=38) (f:=[(2, 4), (3, 2), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1913712439 : Nat.Prime 1913712439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (523, 1), (55441, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p523 (.cons p55441 .nil))))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p17719561 : Nat.Prime 17719561 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1823 .nil)))) (by decide +kernel)
private theorem p1913712589 : Nat.Prime 1913712589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (17719561, 1)]) (.cons p2 (.cons p3 (.cons p17719561 .nil))) (by decide +kernel)
private theorem row10935 : Covered 10935 10936 :=
  one (certified_pair (j:=10935) (d:=75) p1913712439 p1913712589 (by decide +kernel))
private theorem p5258413 : Nat.Prime 5258413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (181, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p269 .nil)))) (by decide +kernel)
private theorem p1914062333 : Nat.Prime 1914062333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (5258413, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p5258413 .nil)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p957031331 : Nat.Prime 957031331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (59, 2), (1447, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p59 (.cons p1447 .nil))))) (by decide +kernel)
private theorem p1914062663 : Nat.Prime 1914062663 :=
  certified_prime (a:=5) (f:=[(2, 1), (957031331, 1)]) (.cons p2 (.cons p957031331 .nil)) (by decide +kernel)
private theorem row10936 : Covered 10936 10937 :=
  one (certified_pair (j:=10936) (d:=165) p1914062333 p1914062663 (by decide +kernel))
private theorem p3625781 : Nat.Prime 3625781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (199, 1), (911, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p911 .nil)))) (by decide +kernel)
private theorem p21754687 : Nat.Prime 21754687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3625781, 1)]) (.cons p2 (.cons p3 (.cons p3625781 .nil))) (by decide +kernel)
private theorem p1914412457 : Nat.Prime 1914412457 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (21754687, 1)]) (.cons p2 (.cons p11 (.cons p21754687 .nil))) (by decide +kernel)
private theorem p27348751 : Nat.Prime 27348751 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 4), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p1914412571 : Nat.Prime 1914412571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (27348751, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p27348751 .nil)))) (by decide +kernel)
private theorem row10937 : Covered 10937 10938 :=
  one (certified_pair (j:=10937) (d:=57) p1914412457 p1914412571 (by decide +kernel))
private theorem p319127071 : Nat.Prime 319127071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (317, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p317 (.cons p1459 .nil)))))) (by decide +kernel)
private theorem p1914762427 : Nat.Prime 1914762427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (319127071, 1)]) (.cons p2 (.cons p3 (.cons p319127071 .nil))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1914762697 : Nat.Prime 1914762697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (19, 1), (23, 1), (2371, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p23 (.cons p2371 .nil))))))) (by decide +kernel)
private theorem row10938 : Covered 10938 10939 :=
  one (certified_pair (j:=10938) (d:=135) p1914762427 p1914762697 (by decide +kernel))
private theorem p2841413 : Nat.Prime 2841413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (19, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1915112363 : Nat.Prime 1915112363 :=
  certified_prime (a:=2) (f:=[(2, 1), (337, 1), (2841413, 1)]) (.cons p2 (.cons p337 (.cons p2841413 .nil))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6839689 : Nat.Prime 6839689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (521, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p521 (.cons p547 .nil)))) (by decide +kernel)
private theorem p1915112921 : Nat.Prime 1915112921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (6839689, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6839689 .nil)))) (by decide +kernel)
private theorem row10939 : Covered 10939 10940 :=
  one (certified_pair (j:=10939) (d:=279) p1915112363 p1915112921 (by decide +kernel))
private theorem p457151 : Nat.Prime 457151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (41, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p223 .nil)))) (by decide +kernel)
private theorem p1915462691 : Nat.Prime 1915462691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (419, 1), (457151, 1)]) (.cons p2 (.cons p5 (.cons p419 (.cons p457151 .nil)))) (by decide +kernel)
private theorem p55373 : Nat.Prime 55373 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (127, 1)]) (.cons p2 (.cons p109 (.cons p127 .nil))) (by decide +kernel)
private theorem p1915462817 : Nat.Prime 1915462817 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (47, 1), (55373, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p55373 .nil)))) (by decide +kernel)
private theorem row10940 : Covered 10940 10941 :=
  one (certified_pair (j:=10940) (d:=63) p1915462691 p1915462817 (by decide +kernel))
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p39912767 : Nat.Prime 39912767 :=
  certified_prime (a:=5) (f:=[(2, 1), (4057, 1), (4919, 1)]) (.cons p2 (.cons p4057 (.cons p4919 .nil))) (by decide +kernel)
private theorem p1915812817 : Nat.Prime 1915812817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (39912767, 1)]) (.cons p2 (.cons p3 (.cons p39912767 .nil))) (by decide +kernel)
private theorem p1915812979 : Nat.Prime 1915812979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (103, 1), (167, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 (.cons p167 (.cons p977 .nil)))))) (by decide +kernel)
private theorem row10941 : Covered 10941 10942 :=
  one (certified_pair (j:=10941) (d:=81) p1915812817 p1915812979 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p128861 : Nat.Prime 128861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p379 .nil)))) (by decide +kernel)
private theorem p1916163071 : Nat.Prime 1916163071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1487, 1), (128861, 1)]) (.cons p2 (.cons p5 (.cons p1487 (.cons p128861 .nil)))) (by decide +kernel)
private theorem p1916163077 : Nat.Prime 1916163077 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 2), (509, 2)]) (.cons p2 (.cons p43 (.cons p509 .nil))) (by decide +kernel)
private theorem row10942 : Covered 10942 10943 :=
  one (certified_pair (j:=10942) (d:=3) p1916163071 p1916163077 (by decide +kernel))
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p1916513171 : Nat.Prime 1916513171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (331, 1), (4049, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p331 (.cons p4049 .nil)))))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p119782087 : Nat.Prime 119782087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (167, 1), (173, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p173 (.cons p691 .nil))))) (by decide +kernel)
private theorem p1916513393 : Nat.Prime 1916513393 :=
  certified_prime (a:=3) (f:=[(2, 4), (119782087, 1)]) (.cons p2 (.cons p119782087 .nil)) (by decide +kernel)
private theorem row10943 : Covered 10943 10944 :=
  one (certified_pair (j:=10943) (d:=111) p1916513171 p1916513393 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p97879 : Nat.Prime 97879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1483 .nil)))) (by decide +kernel)
private theorem p2349097 : Nat.Prime 2349097 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (97879, 1)]) (.cons p2 (.cons p3 (.cons p97879 .nil))) (by decide +kernel)
private theorem p1916863153 : Nat.Prime 1916863153 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (2349097, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2349097 .nil)))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1916863891 : Nat.Prime 1916863891 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (1151, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p1151 (.cons p1291 .nil)))))) (by decide +kernel)
private theorem row10944 : Covered 10944 10945 :=
  one (certified_pair (j:=10944) (d:=369) p1916863153 p1916863891 (by decide +kernel))
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p47930339 : Nat.Prime 47930339 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (211, 1), (2143, 1)]) (.cons p2 (.cons p53 (.cons p211 (.cons p2143 .nil)))) (by decide +kernel)
private theorem p95860679 : Nat.Prime 95860679 :=
  certified_prime (a:=13) (f:=[(2, 1), (47930339, 1)]) (.cons p2 (.cons p47930339 .nil)) (by decide +kernel)
private theorem p1917213581 : Nat.Prime 1917213581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (95860679, 1)]) (.cons p2 (.cons p5 (.cons p95860679 .nil))) (by decide +kernel)
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p456697 : Nat.Prime 456697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (6343, 1)]) (.cons p2 (.cons p3 (.cons p6343 .nil))) (by decide +kernel)
private theorem p1917214007 : Nat.Prime 1917214007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2099, 1), (456697, 1)]) (.cons p2 (.cons p2099 (.cons p456697 .nil))) (by decide +kernel)
private theorem row10945 : Covered 10945 10946 :=
  one (certified_pair (j:=10945) (d:=213) p1917213581 p1917214007 (by decide +kernel))
private theorem p8537 : Nat.Prime 8537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p97 .nil))) (by decide +kernel)
private theorem p1917563867 : Nat.Prime 1917563867 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (23, 1), (257, 1), (8537, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p257 (.cons p8537 .nil))))) (by decide +kernel)
private theorem p239695541 : Nat.Prime 239695541 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (641, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p641 (.cons p2671 .nil))))) (by decide +kernel)
private theorem p1917564329 : Nat.Prime 1917564329 :=
  certified_prime (a:=3) (f:=[(2, 3), (239695541, 1)]) (.cons p2 (.cons p239695541 .nil)) (by decide +kernel)
private theorem row10946 : Covered 10946 10947 :=
  one (certified_pair (j:=10946) (d:=231) p1917563867 p1917564329 (by decide +kernel))
private theorem p8609 : Nat.Prime 8609 :=
  certified_prime (a:=3) (f:=[(2, 5), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p1360223 : Nat.Prime 1360223 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (8609, 1)]) (.cons p2 (.cons p79 (.cons p8609 .nil))) (by decide +kernel)
private theorem p1917914431 : Nat.Prime 1917914431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (1360223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p1360223 .nil))))) (by decide +kernel)
private theorem p1917914437 : Nat.Prime 1917914437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 6), (811, 2)]) (.cons p2 (.cons p3 (.cons p811 .nil))) (by decide +kernel)
private theorem row10947 : Covered 10947 10948 :=
  one (certified_pair (j:=10947) (d:=3) p1917914431 p1917914437 (by decide +kernel))
private theorem p1918264631 : Nat.Prime 1918264631 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (23, 1), (37, 1), (431, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p37 (.cons p431 (.cons p523 .nil)))))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p74827 : Nat.Prime 74827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4157, 1)]) (.cons p2 (.cons p3 (.cons p4157 .nil))) (by decide +kernel)
private theorem p1918264973 : Nat.Prime 1918264973 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (29, 1), (74827, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p29 (.cons p74827 .nil))))) (by decide +kernel)
private theorem row10948 : Covered 10948 10949 :=
  one (certified_pair (j:=10948) (d:=171) p1918264631 p1918264973 (by decide +kernel))
private theorem p7553603 : Nat.Prime 7553603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (73, 1), (389, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p73 (.cons p389 .nil))))) (by decide +kernel)
private theorem p1918615163 : Nat.Prime 1918615163 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (7553603, 1)]) (.cons p2 (.cons p127 (.cons p7553603 .nil))) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p2821493 : Nat.Prime 2821493 :=
  certified_prime (a:=2) (f:=[(2, 2), (211, 1), (3343, 1)]) (.cons p2 (.cons p211 (.cons p3343 .nil))) (by decide +kernel)
private theorem p1918615241 : Nat.Prime 1918615241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (2821493, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2821493 .nil)))) (by decide +kernel)
private theorem row10949 : Covered 10949 10950 :=
  one (certified_pair (j:=10949) (d:=39) p1918615163 p1918615241 (by decide +kernel))
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1918965577 : Nat.Prime 1918965577 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (17, 1), (137, 1), (3121, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p137 (.cons p3121 .nil)))))) (by decide +kernel)
private theorem p21321841 : Nat.Prime 21321841 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (73, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p1217 .nil))))) (by decide +kernel)
private theorem p1918965691 : Nat.Prime 1918965691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (21321841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21321841 .nil)))) (by decide +kernel)
private theorem row10950 : Covered 10950 10951 :=
  one (certified_pair (j:=10950) (d:=57) p1918965577 p1918965691 (by decide +kernel))
private theorem p173851 : Nat.Prime 173851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p61 .nil))))) (by decide +kernel)
private theorem p2086213 : Nat.Prime 2086213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (173851, 1)]) (.cons p2 (.cons p3 (.cons p173851 .nil))) (by decide +kernel)
private theorem p20862131 : Nat.Prime 20862131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2086213, 1)]) (.cons p2 (.cons p5 (.cons p2086213 .nil))) (by decide +kernel)
private theorem p1919316053 : Nat.Prime 1919316053 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (20862131, 1)]) (.cons p2 (.cons p23 (.cons p20862131 .nil))) (by decide +kernel)
private theorem p52127 : Nat.Prime 52127 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (389, 1)]) (.cons p2 (.cons p67 (.cons p389 .nil))) (by decide +kernel)
private theorem p959658071 : Nat.Prime 959658071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (263, 1), (52127, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p263 (.cons p52127 .nil))))) (by decide +kernel)
private theorem p1919316143 : Nat.Prime 1919316143 :=
  certified_prime (a:=5) (f:=[(2, 1), (959658071, 1)]) (.cons p2 (.cons p959658071 .nil)) (by decide +kernel)
private theorem row10951 : Covered 10951 10952 :=
  one (certified_pair (j:=10951) (d:=45) p1919316053 p1919316143 (by decide +kernel))
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p4032911 : Nat.Prime 4032911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (3389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p3389 .nil))))) (by decide +kernel)
private theorem p1919665637 : Nat.Prime 1919665637 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (4032911, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p4032911 .nil)))) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p19699 : Nat.Prime 19699 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1919667551 : Nat.Prime 1919667551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (1949, 1), (19699, 1)]) (.cons p2 (.cons p5 (.cons p1949 (.cons p19699 .nil)))) (by decide +kernel)
private theorem row10952 : Covered 10952 10953 :=
  one (certified_pair (j:=10952) (d:=957) p1919665637 p1919667551 (by decide +kernel))
private theorem p192889 : Nat.Prime 192889 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1920017107 : Nat.Prime 1920017107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (79, 1), (192889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p192889 .nil))))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p120847 : Nat.Prime 120847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1831 .nil)))) (by decide +kernel)
private theorem p1920017137 : Nat.Prime 1920017137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (331, 1), (120847, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p120847 .nil)))) (by decide +kernel)
private theorem row10953 : Covered 10953 10954 :=
  one (certified_pair (j:=10953) (d:=15) p1920017107 p1920017137 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p256049 : Nat.Prime 256049 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (1231, 1)]) (.cons p2 (.cons p13 (.cons p1231 .nil))) (by decide +kernel)
private theorem p192036751 : Nat.Prime 192036751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (256049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p256049 .nil)))) (by decide +kernel)
private theorem p1920367511 : Nat.Prime 1920367511 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (192036751, 1)]) (.cons p2 (.cons p5 (.cons p192036751 .nil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p82067 : Nat.Prime 82067 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1109, 1)]) (.cons p2 (.cons p37 (.cons p1109 .nil))) (by decide +kernel)
private theorem p36930151 : Nat.Prime 36930151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (82067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p82067 .nil)))) (by decide +kernel)
private theorem p1920367853 : Nat.Prime 1920367853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (36930151, 1)]) (.cons p2 (.cons p13 (.cons p36930151 .nil))) (by decide +kernel)
private theorem row10954 : Covered 10954 10955 :=
  one (certified_pair (j:=10954) (d:=171) p1920367511 p1920367853 (by decide +kernel))
private theorem p53377 : Nat.Prime 53377 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p240089747 : Nat.Prime 240089747 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (173, 1), (53377, 1)]) (.cons p2 (.cons p13 (.cons p173 (.cons p53377 .nil)))) (by decide +kernel)
private theorem p1920717977 : Nat.Prime 1920717977 :=
  certified_prime (a:=3) (f:=[(2, 3), (240089747, 1)]) (.cons p2 (.cons p240089747 .nil)) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p192071857 : Nat.Prime 192071857 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1733, 1), (2309, 1)]) (.cons p2 (.cons p3 (.cons p1733 (.cons p2309 .nil)))) (by decide +kernel)
private theorem p1920718571 : Nat.Prime 1920718571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (192071857, 1)]) (.cons p2 (.cons p5 (.cons p192071857 .nil))) (by decide +kernel)
private theorem row10955 : Covered 10955 10956 :=
  one (certified_pair (j:=10955) (d:=297) p1920717977 p1920718571 (by decide +kernel))
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p1921068337 : Nat.Prime 1921068337 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (1433, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1433 (.cons p2539 .nil))))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p1386053 : Nat.Prime 1386053 :=
  certified_prime (a:=2) (f:=[(2, 2), (419, 1), (827, 1)]) (.cons p2 (.cons p419 (.cons p827 .nil))) (by decide +kernel)
private theorem p1921069459 : Nat.Prime 1921069459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (1386053, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1386053 .nil))))) (by decide +kernel)
private theorem row10956 : Covered 10956 10957 :=
  one (certified_pair (j:=10956) (d:=561) p1921068337 p1921069459 (by decide +kernel))
private theorem p1921419551 : Nat.Prime 1921419551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (163, 1), (431, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p431 (.cons p547 .nil))))) (by decide +kernel)
private theorem p1921419557 : Nat.Prime 1921419557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (31, 2), (101, 2)]) (.cons p2 (.cons p7 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem row10957 : Covered 10957 10958 :=
  one (certified_pair (j:=10957) (d:=3) p1921419551 p1921419557 (by decide +kernel))
private theorem p31147 : Nat.Prime 31147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p179 .nil)))) (by decide +kernel)
private theorem p38435399 : Nat.Prime 38435399 :=
  certified_prime (a:=7) (f:=[(2, 1), (617, 1), (31147, 1)]) (.cons p2 (.cons p617 (.cons p31147 .nil))) (by decide +kernel)
private theorem p1921769951 : Nat.Prime 1921769951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (38435399, 1)]) (.cons p2 (.cons p5 (.cons p38435399 .nil))) (by decide +kernel)
private theorem p1065283 : Nat.Prime 1065283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (4129, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p4129 .nil)))) (by decide +kernel)
private theorem p1921770533 : Nat.Prime 1921770533 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (41, 1), (1065283, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p1065283 .nil)))) (by decide +kernel)
private theorem row10958 : Covered 10958 10959 :=
  one (certified_pair (j:=10958) (d:=291) p1921769951 p1921770533 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p1922120017 : Nat.Prime 1922120017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (41, 1), (827, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p827 (.cons p1181 .nil))))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p145417 : Nat.Prime 145417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1922121907 : Nat.Prime 1922121907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2203, 1), (145417, 1)]) (.cons p2 (.cons p3 (.cons p2203 (.cons p145417 .nil)))) (by decide +kernel)
private theorem row10959 : Covered 10959 10960 :=
  one (certified_pair (j:=10959) (d:=945) p1922120017 p1922121907 (by decide +kernel))
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p1922471489 : Nat.Prime 1922471489 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2), (229, 1), (2677, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p2677 .nil)))) (by decide +kernel)
private theorem p8506513 : Nat.Prime 8506513 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 3), (7, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p97 .nil))))) (by decide +kernel)
private theorem p1922471939 : Nat.Prime 1922471939 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (8506513, 1)]) (.cons p2 (.cons p113 (.cons p8506513 .nil))) (by decide +kernel)
private theorem row10960 : Covered 10960 10961 :=
  one (certified_pair (j:=10960) (d:=225) p1922471489 p1922471939 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p435619 : Nat.Prime 435619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (2689, 1)]) (.cons p2 (.cons p3 (.cons p2689 .nil))) (by decide +kernel)
private theorem p1922822267 : Nat.Prime 1922822267 :=
  certified_prime (a:=2) (f:=[(2, 1), (2207, 1), (435619, 1)]) (.cons p2 (.cons p2207 (.cons p435619 .nil))) (by decide +kernel)
private theorem p8288029 : Nat.Prime 8288029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (19, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p577 .nil))))) (by decide +kernel)
private theorem p1922822729 : Nat.Prime 1922822729 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (8288029, 1)]) (.cons p2 (.cons p29 (.cons p8288029 .nil))) (by decide +kernel)
private theorem row10961 : Covered 10961 10962 :=
  one (certified_pair (j:=10961) (d:=231) p1922822267 p1922822729 (by decide +kernel))
private theorem p488611 : Nat.Prime 488611 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p89 .nil))))) (by decide +kernel)
private theorem p1923172897 : Nat.Prime 1923172897 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (41, 1), (488611, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p488611 .nil)))) (by decide +kernel)
private theorem p23929 : Nat.Prime 23929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p997 .nil))) (by decide +kernel)
private theorem p1923173731 : Nat.Prime 1923173731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (47, 1), (23929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p47 (.cons p23929 .nil)))))) (by decide +kernel)
private theorem row10962 : Covered 10962 10963 :=
  one (certified_pair (j:=10962) (d:=417) p1923172897 p1923173731 (by decide +kernel))
private theorem p41609 : Nat.Prime 41609 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (743, 1)]) (.cons p2 (.cons p7 (.cons p743 .nil))) (by decide +kernel)
private theorem p83219 : Nat.Prime 83219 :=
  certified_prime (a:=2) (f:=[(2, 1), (41609, 1)]) (.cons p2 (.cons p41609 .nil)) (by decide +kernel)
private theorem p1923523967 : Nat.Prime 1923523967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (127, 1), (83219, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p127 (.cons p83219 .nil))))) (by decide +kernel)
private theorem p20071 : Nat.Prime 20071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p1923524357 : Nat.Prime 1923524357 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (97, 1), (20071, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p97 (.cons p20071 .nil))))) (by decide +kernel)
private theorem row10963 : Covered 10963 10964 :=
  one (certified_pair (j:=10963) (d:=195) p1923523967 p1923524357 (by decide +kernel))
private theorem p62987 : Nat.Prime 62987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (409, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p409 .nil)))) (by decide +kernel)
private theorem p240484367 : Nat.Prime 240484367 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (83, 1), (62987, 1)]) (.cons p2 (.cons p23 (.cons p83 (.cons p62987 .nil)))) (by decide +kernel)
private theorem p1923874937 : Nat.Prime 1923874937 :=
  certified_prime (a:=3) (f:=[(2, 3), (240484367, 1)]) (.cons p2 (.cons p240484367 .nil)) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p208121 : Nat.Prime 208121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 2), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p416243 : Nat.Prime 416243 :=
  certified_prime (a:=2) (f:=[(2, 1), (208121, 1)]) (.cons p2 (.cons p208121 .nil)) (by decide +kernel)
private theorem p1923875147 : Nat.Prime 1923875147 :=
  certified_prime (a:=2) (f:=[(2, 1), (2311, 1), (416243, 1)]) (.cons p2 (.cons p2311 (.cons p416243 .nil))) (by decide +kernel)
private theorem row10964 : Covered 10964 10965 :=
  one (certified_pair (j:=10964) (d:=105) p1923874937 p1923875147 (by decide +kernel))
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1924225507 : Nat.Prime 1924225507 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (3209, 1), (4759, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3209 (.cons p4759 .nil))))) (by decide +kernel)
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p801761 : Nat.Prime 801761 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (5011, 1)]) (.cons p2 (.cons p5 (.cons p5011 .nil))) (by decide +kernel)
private theorem p1924226401 : Nat.Prime 1924226401 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (801761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p801761 .nil)))) (by decide +kernel)
private theorem row10965 : Covered 10965 10966 :=
  one (certified_pair (j:=10965) (d:=447) p1924225507 p1924226401 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p393413 : Nat.Prime 393413 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (1667, 1)]) (.cons p2 (.cons p59 (.cons p1667 .nil))) (by decide +kernel)
private theorem p1924576397 : Nat.Prime 1924576397 :=
  certified_prime (a:=2) (f:=[(2, 2), (1223, 1), (393413, 1)]) (.cons p2 (.cons p1223 (.cons p393413 .nil))) (by decide +kernel)
private theorem p267451 : Nat.Prime 267451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (1783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p962288699 : Nat.Prime 962288699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (257, 1), (267451, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p267451 .nil)))) (by decide +kernel)
private theorem p1924577399 : Nat.Prime 1924577399 :=
  certified_prime (a:=19) (f:=[(2, 1), (962288699, 1)]) (.cons p2 (.cons p962288699 .nil)) (by decide +kernel)
private theorem row10966 : Covered 10966 10967 :=
  one (certified_pair (j:=10966) (d:=501) p1924576397 p1924577399 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p2532799 : Nat.Prime 2532799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (3803, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p3803 .nil)))) (by decide +kernel)
private theorem p1924927241 : Nat.Prime 1924927241 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (2532799, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2532799 .nil)))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8719 : Nat.Prime 8719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p1453 .nil))) (by decide +kernel)
private theorem p1924928507 : Nat.Prime 1924928507 :=
  certified_prime (a:=2) (f:=[(2, 1), (167, 1), (661, 1), (8719, 1)]) (.cons p2 (.cons p167 (.cons p661 (.cons p8719 .nil)))) (by decide +kernel)
private theorem row10967 : Covered 10967 10968 :=
  one (certified_pair (j:=10967) (d:=633) p1924927241 p1924928507 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p18671 : Nat.Prime 18671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1867, 1)]) (.cons p2 (.cons p5 (.cons p1867 .nil))) (by decide +kernel)
private theorem p320879807 : Nat.Prime 320879807 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (661, 1), (18671, 1)]) (.cons p2 (.cons p13 (.cons p661 (.cons p18671 .nil)))) (by decide +kernel)
private theorem p1925278843 : Nat.Prime 1925278843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (320879807, 1)]) (.cons p2 (.cons p3 (.cons p320879807 .nil))) (by decide +kernel)
private theorem p5347997 : Nat.Prime 5347997 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (31, 1), (43, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p43 (.cons p59 .nil))))) (by decide +kernel)
private theorem p1925278921 : Nat.Prime 1925278921 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (5347997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5347997 .nil)))) (by decide +kernel)
private theorem row10968 : Covered 10968 10969 :=
  one (certified_pair (j:=10968) (d:=39) p1925278843 p1925278921 (by decide +kernel))
private theorem p42499 : Nat.Prime 42499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p1925629691 : Nat.Prime 1925629691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (23, 1), (197, 1), (42499, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p197 (.cons p42499 .nil))))) (by decide +kernel)
private theorem p71809 : Nat.Prime 71809 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p240703769 : Nat.Prime 240703769 :=
  certified_prime (a:=3) (f:=[(2, 3), (419, 1), (71809, 1)]) (.cons p2 (.cons p419 (.cons p71809 .nil))) (by decide +kernel)
private theorem p1925630153 : Nat.Prime 1925630153 :=
  certified_prime (a:=3) (f:=[(2, 3), (240703769, 1)]) (.cons p2 (.cons p240703769 .nil)) (by decide +kernel)
private theorem row10969 : Covered 10969 10970 :=
  one (certified_pair (j:=10969) (d:=231) p1925629691 p1925630153 (by decide +kernel))
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p1925980967 : Nat.Prime 1925980967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (13, 1), (17, 2), (5231, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p5231 .nil))))) (by decide +kernel)
private theorem p3106421 : Nat.Prime 3106421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (127, 1), (1223, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p1925981021 : Nat.Prime 1925981021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (3106421, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p3106421 .nil)))) (by decide +kernel)
private theorem row10970 : Covered 10970 10971 :=
  one (certified_pair (j:=10970) (d:=27) p1925980967 p1925981021 (by decide +kernel))
private theorem p729671 : Nat.Prime 729671 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (131, 1), (557, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p557 .nil)))) (by decide +kernel)
private theorem p14593421 : Nat.Prime 14593421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (729671, 1)]) (.cons p2 (.cons p5 (.cons p729671 .nil))) (by decide +kernel)
private theorem p1926331573 : Nat.Prime 1926331573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (14593421, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14593421 .nil)))) (by decide +kernel)
private theorem p1926332623 : Nat.Prime 1926332623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (31, 1), (401, 1), (8609, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p401 (.cons p8609 .nil))))) (by decide +kernel)
private theorem row10971 : Covered 10971 10972 :=
  one (certified_pair (j:=10971) (d:=525) p1926331573 p1926332623 (by decide +kernel))
private theorem p5413 : Nat.Prime 5413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1926681569 : Nat.Prime 1926681569 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 2), (227, 1), (5413, 1)]) (.cons p2 (.cons p7 (.cons p227 (.cons p5413 .nil)))) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p1252721 : Nat.Prime 1252721 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (2237, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p1926684899 : Nat.Prime 1926684899 :=
  certified_prime (a:=2) (f:=[(2, 1), (769, 1), (1252721, 1)]) (.cons p2 (.cons p769 (.cons p1252721 .nil))) (by decide +kernel)
private theorem row10972 : Covered 10972 10973 :=
  one (certified_pair (j:=10972) (d:=1665) p1926681569 p1926684899 (by decide +kernel))
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p36277 : Nat.Prime 36277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p3023 .nil))) (by decide +kernel)
private theorem p60219821 : Nat.Prime 60219821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (83, 1), (36277, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p36277 .nil)))) (by decide +kernel)
private theorem p1927034273 : Nat.Prime 1927034273 :=
  certified_prime (a:=3) (f:=[(2, 5), (60219821, 1)]) (.cons p2 (.cons p60219821 .nil)) (by decide +kernel)
private theorem p7229 : Nat.Prime 7229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (139, 1)]) (.cons p2 (.cons p13 (.cons p139 .nil))) (by decide +kernel)
private theorem p1927034531 : Nat.Prime 1927034531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (23, 1), (61, 1), (7229, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p61 (.cons p7229 .nil)))))) (by decide +kernel)
private theorem row10973 : Covered 10973 10974 :=
  one (certified_pair (j:=10973) (d:=129) p1927034273 p1927034531 (by decide +kernel))
private theorem p263953 : Nat.Prime 263953 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1927384807 : Nat.Prime 1927384807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1217, 1), (263953, 1)]) (.cons p2 (.cons p3 (.cons p1217 (.cons p263953 .nil)))) (by decide +kernel)
private theorem p37783 : Nat.Prime 37783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2099, 1)]) (.cons p2 (.cons p3 (.cons p2099 .nil))) (by decide +kernel)
private theorem p1927386397 : Nat.Prime 1927386397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (109, 1), (37783, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 (.cons p37783 .nil))))) (by decide +kernel)
private theorem row10974 : Covered 10974 10975 :=
  one (certified_pair (j:=10974) (d:=795) p1927384807 p1927386397 (by decide +kernel))
private theorem p76159 : Nat.Prime 76159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4231, 1)]) (.cons p2 (.cons p3 (.cons p4231 .nil))) (by decide +kernel)
private theorem p1927736609 : Nat.Prime 1927736609 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (113, 1), (76159, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p76159 .nil)))) (by decide +kernel)
private theorem p83873 : Nat.Prime 83873 :=
  certified_prime (a:=3) (f:=[(2, 5), (2621, 1)]) (.cons p2 (.cons p2621 .nil)) (by decide +kernel)
private theorem p74143733 : Nat.Prime 74143733 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (83873, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p83873 .nil)))) (by decide +kernel)
private theorem p1927737059 : Nat.Prime 1927737059 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (74143733, 1)]) (.cons p2 (.cons p13 (.cons p74143733 .nil))) (by decide +kernel)
private theorem row10975 : Covered 10975 10976 :=
  one (certified_pair (j:=10975) (d:=225) p1927736609 p1927737059 (by decide +kernel))
private theorem p6709 : Nat.Prime 6709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1086859 : Nat.Prime 1086859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (6709, 1)]) (.cons p2 (.cons p3 (.cons p6709 .nil))) (by decide +kernel)
private theorem p1928087867 : Nat.Prime 1928087867 :=
  certified_prime (a:=2) (f:=[(2, 1), (887, 1), (1086859, 1)]) (.cons p2 (.cons p887 (.cons p1086859 .nil))) (by decide +kernel)
private theorem p270191 : Nat.Prime 270191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (41, 1), (659, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p659 .nil)))) (by decide +kernel)
private theorem p540383 : Nat.Prime 540383 :=
  certified_prime (a:=5) (f:=[(2, 1), (270191, 1)]) (.cons p2 (.cons p270191 .nil)) (by decide +kernel)
private theorem p1080767 : Nat.Prime 1080767 :=
  certified_prime (a:=5) (f:=[(2, 1), (540383, 1)]) (.cons p2 (.cons p540383 .nil)) (by decide +kernel)
private theorem p1928088329 : Nat.Prime 1928088329 :=
  certified_prime (a:=3) (f:=[(2, 3), (223, 1), (1080767, 1)]) (.cons p2 (.cons p223 (.cons p1080767 .nil))) (by decide +kernel)
private theorem row10976 : Covered 10976 10977 :=
  one (certified_pair (j:=10976) (d:=231) p1928087867 p1928088329 (by decide +kernel))
private theorem p183871 : Nat.Prime 183871 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 4), (5, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p227 .nil)))) (by decide +kernel)
private theorem p1928439049 : Nat.Prime 1928439049 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (19, 1), (23, 1), (183871, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p183871 .nil))))) (by decide +kernel)
private theorem p1928439739 : Nat.Prime 1928439739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 7), (23, 1), (29, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p661 .nil))))) (by decide +kernel)
private theorem row10977 : Covered 10977 10978 :=
  one (certified_pair (j:=10977) (d:=345) p1928439049 p1928439739 (by decide +kernel))
private theorem p264871 : Nat.Prime 264871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1928790623 : Nat.Prime 1928790623 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (331, 1), (264871, 1)]) (.cons p2 (.cons p11 (.cons p331 (.cons p264871 .nil)))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p797021 : Nat.Prime 797021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (5693, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5693 .nil)))) (by decide +kernel)
private theorem p1928790821 : Nat.Prime 1928790821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (797021, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p797021 .nil)))) (by decide +kernel)
private theorem row10978 : Covered 10978 10979 :=
  one (certified_pair (j:=10978) (d:=99) p1928790623 p1928790821 (by decide +kernel))
private theorem p68897929 : Nat.Prime 68897929 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (11, 1), (499, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p499 (.cons p523 .nil))))) (by decide +kernel)
private theorem p1929142013 : Nat.Prime 1929142013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (68897929, 1)]) (.cons p2 (.cons p7 (.cons p68897929 .nil))) (by decide +kernel)
private theorem p174583 : Nat.Prime 174583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (53, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1929142151 : Nat.Prime 1929142151 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 2), (13, 1), (17, 1), (174583, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p174583 .nil))))) (by decide +kernel)
private theorem row10979 : Covered 10979 10980 :=
  one (certified_pair (j:=10979) (d:=69) p1929142013 p1929142151 (by decide +kernel))
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p6184273 : Nat.Prime 6184273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (6781, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6781 .nil)))) (by decide +kernel)
private theorem p1929493177 : Nat.Prime 1929493177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (6184273, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6184273 .nil)))) (by decide +kernel)
private theorem p13933 : Nat.Prime 13933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p55733 : Nat.Prime 55733 :=
  certified_prime (a:=2) (f:=[(2, 2), (13933, 1)]) (.cons p2 (.cons p13933 .nil)) (by decide +kernel)
private theorem p111467 : Nat.Prime 111467 :=
  certified_prime (a:=2) (f:=[(2, 1), (55733, 1)]) (.cons p2 (.cons p55733 .nil)) (by decide +kernel)
private theorem p1929493771 : Nat.Prime 1929493771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (577, 1), (111467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p577 (.cons p111467 .nil))))) (by decide +kernel)
private theorem row10980 : Covered 10980 10981 :=
  one (certified_pair (j:=10980) (d:=297) p1929493177 p1929493771 (by decide +kernel))
private theorem p16427 : Nat.Prime 16427 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (191, 1)]) (.cons p2 (.cons p43 (.cons p191 .nil))) (by decide +kernel)
private theorem p10841821 : Nat.Prime 10841821 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (16427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p16427 .nil))))) (by decide +kernel)
private theorem p1929844139 : Nat.Prime 1929844139 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (10841821, 1)]) (.cons p2 (.cons p89 (.cons p10841821 .nil))) (by decide +kernel)
private theorem p9227 : Nat.Prime 9227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (659, 1)]) (.cons p2 (.cons p7 (.cons p659 .nil))) (by decide +kernel)
private theorem p12696353 : Nat.Prime 12696353 :=
  certified_prime (a:=3) (f:=[(2, 5), (43, 1), (9227, 1)]) (.cons p2 (.cons p43 (.cons p9227 .nil))) (by decide +kernel)
private theorem p1929845657 : Nat.Prime 1929845657 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (12696353, 1)]) (.cons p2 (.cons p19 (.cons p12696353 .nil))) (by decide +kernel)
private theorem row10981 : Covered 10981 10982 :=
  one (certified_pair (j:=10981) (d:=759) p1929844139 p1929845657 (by decide +kernel))
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p182957 : Nat.Prime 182957 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (863, 1)]) (.cons p2 (.cons p53 (.cons p863 .nil))) (by decide +kernel)
private theorem p1930196351 : Nat.Prime 1930196351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (211, 1), (182957, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p182957 .nil)))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p1930196357 : Nat.Prime 1930196357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (1997, 2)]) (.cons p2 (.cons p11 (.cons p1997 .nil))) (by decide +kernel)
private theorem row10982 : Covered 10982 10983 :=
  one (certified_pair (j:=10982) (d:=3) p1930196351 p1930196357 (by decide +kernel))
private theorem p350881 : Nat.Prime 350881 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p1930547263 : Nat.Prime 1930547263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1), (350881, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 (.cons p350881 .nil))))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p116579 : Nat.Prime 116579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (757, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p757 .nil)))) (by decide +kernel)
private theorem p10725269 : Nat.Prime 10725269 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (116579, 1)]) (.cons p2 (.cons p23 (.cons p116579 .nil))) (by decide +kernel)
private theorem p1930548421 : Nat.Prime 1930548421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (10725269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10725269 .nil)))) (by decide +kernel)
private theorem row10983 : Covered 10983 10984 :=
  one (certified_pair (j:=10983) (d:=579) p1930547263 p1930548421 (by decide +kernel))
private theorem p6299 : Nat.Prime 6299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p566911 : Nat.Prime 566911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (6299, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6299 .nil)))) (by decide +kernel)
private theorem p1930898867 : Nat.Prime 1930898867 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (131, 1), (566911, 1)]) (.cons p2 (.cons p13 (.cons p131 (.cons p566911 .nil)))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p22229 : Nat.Prime 22229 :=
  certified_prime (a:=2) (f:=[(2, 2), (5557, 1)]) (.cons p2 (.cons p5557 .nil)) (by decide +kernel)
private theorem p1930899857 : Nat.Prime 1930899857 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (89, 1), (22229, 1)]) (.cons p2 (.cons p61 (.cons p89 (.cons p22229 .nil)))) (by decide +kernel)
private theorem row10984 : Covered 10984 10985 :=
  one (certified_pair (j:=10984) (d:=495) p1930898867 p1930899857 (by decide +kernel))
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p9907 : Nat.Prime 9907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p1931250767 : Nat.Prime 1931250767 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (3361, 1), (9907, 1)]) (.cons p2 (.cons p29 (.cons p3361 (.cons p9907 .nil)))) (by decide +kernel)
private theorem p9829 : Nat.Prime 9829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p39317 : Nat.Prime 39317 :=
  certified_prime (a:=2) (f:=[(2, 2), (9829, 1)]) (.cons p2 (.cons p9829 .nil)) (by decide +kernel)
private theorem p96562553 : Nat.Prime 96562553 :=
  certified_prime (a:=3) (f:=[(2, 3), (307, 1), (39317, 1)]) (.cons p2 (.cons p307 (.cons p39317 .nil))) (by decide +kernel)
private theorem p1931251061 : Nat.Prime 1931251061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (96562553, 1)]) (.cons p2 (.cons p5 (.cons p96562553 .nil))) (by decide +kernel)
private theorem row10985 : Covered 10985 10986 :=
  one (certified_pair (j:=10985) (d:=147) p1931250767 p1931251061 (by decide +kernel))
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p51427 : Nat.Prime 51427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2857, 1)]) (.cons p2 (.cons p3 (.cons p2857 .nil))) (by decide +kernel)
private theorem p514271 : Nat.Prime 514271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (51427, 1)]) (.cons p2 (.cons p5 (.cons p51427 .nil))) (by decide +kernel)
private theorem p1931601877 : Nat.Prime 1931601877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (313, 1), (514271, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p514271 .nil)))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1931603119 : Nat.Prime 1931603119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (31, 1), (619, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p619 (.cons p883 .nil)))))) (by decide +kernel)
private theorem row10986 : Covered 10986 10987 :=
  one (certified_pair (j:=10986) (d:=621) p1931601877 p1931603119 (by decide +kernel))
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p241253 : Nat.Prime 241253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (5483, 1)]) (.cons p2 (.cons p11 (.cons p5483 .nil))) (by decide +kernel)
private theorem p965977013 : Nat.Prime 965977013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (13, 1), (241253, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p241253 .nil))))) (by decide +kernel)
private theorem p1931954027 : Nat.Prime 1931954027 :=
  certified_prime (a:=2) (f:=[(2, 1), (965977013, 1)]) (.cons p2 (.cons p965977013 .nil)) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p46219 : Nat.Prime 46219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7703, 1)]) (.cons p2 (.cons p3 (.cons p7703 .nil))) (by decide +kernel)
private theorem p1931954201 : Nat.Prime 1931954201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (11, 1), (19, 1), (46219, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p46219 .nil))))) (by decide +kernel)
private theorem row10987 : Covered 10987 10988 :=
  one (certified_pair (j:=10987) (d:=87) p1931954027 p1931954201 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p60384551 : Nat.Prime 60384551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (821, 1), (1471, 1)]) (.cons p2 (.cons p5 (.cons p821 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p1932305633 : Nat.Prime 1932305633 :=
  certified_prime (a:=3) (f:=[(2, 5), (60384551, 1)]) (.cons p2 (.cons p60384551 .nil)) (by decide +kernel)
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p1932305891 : Nat.Prime 1932305891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (1907, 1), (5333, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1907 (.cons p5333 .nil))))) (by decide +kernel)
private theorem row10988 : Covered 10988 10989 :=
  one (certified_pair (j:=10988) (d:=129) p1932305633 p1932305891 (by decide +kernel))
private theorem p53684927 : Nat.Prime 53684927 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (601, 1), (757, 1)]) (.cons p2 (.cons p59 (.cons p601 (.cons p757 .nil)))) (by decide +kernel)
private theorem p1932657373 : Nat.Prime 1932657373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (53684927, 1)]) (.cons p2 (.cons p3 (.cons p53684927 .nil))) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1932657511 : Nat.Prime 1932657511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 3), (61, 1), (3079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 (.cons p3079 .nil)))))) (by decide +kernel)
private theorem row10989 : Covered 10989 10990 :=
  one (certified_pair (j:=10989) (d:=69) p1932657373 p1932657511 (by decide +kernel))
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p315851 : Nat.Prime 315851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (6317, 1)]) (.cons p2 (.cons p5 (.cons p6317 .nil))) (by decide +kernel)
private theorem p5685319 : Nat.Prime 5685319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (315851, 1)]) (.cons p2 (.cons p3 (.cons p315851 .nil))) (by decide +kernel)
private theorem p1933008461 : Nat.Prime 1933008461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (5685319, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p5685319 .nil)))) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1933009847 : Nat.Prime 1933009847 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (2971, 1), (5333, 1)]) (.cons p2 (.cons p61 (.cons p2971 (.cons p5333 .nil)))) (by decide +kernel)
private theorem row10990 : Covered 10990 10991 :=
  one (certified_pair (j:=10990) (d:=693) p1933008461 p1933009847 (by decide +kernel))
private theorem p21991 : Nat.Prime 21991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p733 .nil)))) (by decide +kernel)
private theorem p1933360757 : Nat.Prime 1933360757 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (709, 1), (21991, 1)]) (.cons p2 (.cons p31 (.cons p709 (.cons p21991 .nil)))) (by decide +kernel)
private theorem p4761973 : Nat.Prime 4761973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (31, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p251 .nil))))) (by decide +kernel)
private theorem p1933361039 : Nat.Prime 1933361039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (4761973, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p4761973 .nil)))) (by decide +kernel)
private theorem row10991 : Covered 10991 10992 :=
  one (certified_pair (j:=10991) (d:=141) p1933360757 p1933361039 (by decide +kernel))
private theorem p64457083 : Nat.Prime 64457083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (29, 1), (67, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p67 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p1933712491 : Nat.Prime 1933712491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (64457083, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p64457083 .nil)))) (by decide +kernel)
private theorem p11677 : Nat.Prime 11677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1167701 : Nat.Prime 1167701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11677, 1)]) (.cons p2 (.cons p5 (.cons p11677 .nil))) (by decide +kernel)
private theorem p1933712857 : Nat.Prime 1933712857 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (23, 1), (1167701, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1167701 .nil)))) (by decide +kernel)
private theorem row10992 : Covered 10992 10993 :=
  one (certified_pair (j:=10992) (d:=183) p1933712491 p1933712857 (by decide +kernel))
private theorem p1391413 : Nat.Prime 1391413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (83, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p127 .nil))))) (by decide +kernel)
private theorem p1934064071 : Nat.Prime 1934064071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (139, 1), (1391413, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p1391413 .nil)))) (by decide +kernel)
private theorem p858821 : Nat.Prime 858821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (1867, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1867 .nil)))) (by decide +kernel)
private theorem p1934064893 : Nat.Prime 1934064893 :=
  certified_prime (a:=2) (f:=[(2, 2), (563, 1), (858821, 1)]) (.cons p2 (.cons p563 (.cons p858821 .nil))) (by decide +kernel)
private theorem row10993 : Covered 10993 10994 :=
  one (certified_pair (j:=10993) (d:=411) p1934064071 p1934064893 (by decide +kernel))
private theorem p1079473 : Nat.Prime 1079473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (43, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p523 .nil)))) (by decide +kernel)
private theorem p4317893 : Nat.Prime 4317893 :=
  certified_prime (a:=2) (f:=[(2, 2), (1079473, 1)]) (.cons p2 (.cons p1079473 .nil)) (by decide +kernel)
private theorem p241802009 : Nat.Prime 241802009 :=
  certified_prime (a:=13) (f:=[(2, 3), (7, 1), (4317893, 1)]) (.cons p2 (.cons p7 (.cons p4317893 .nil))) (by decide +kernel)
private theorem p1934416073 : Nat.Prime 1934416073 :=
  certified_prime (a:=3) (f:=[(2, 3), (241802009, 1)]) (.cons p2 (.cons p241802009 .nil)) (by decide +kernel)
private theorem p40639 : Nat.Prime 40639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p521 .nil)))) (by decide +kernel)
private theorem p11378921 : Nat.Prime 11378921 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (40639, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p40639 .nil)))) (by decide +kernel)
private theorem p1934416571 : Nat.Prime 1934416571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (11378921, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p11378921 .nil)))) (by decide +kernel)
private theorem row10994 : Covered 10994 10995 :=
  one (certified_pair (j:=10994) (d:=249) p1934416073 p1934416571 (by decide +kernel))
private theorem p72823 : Nat.Prime 72823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (53, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p229 .nil)))) (by decide +kernel)
private theorem p291293 : Nat.Prime 291293 :=
  certified_prime (a:=2) (f:=[(2, 2), (72823, 1)]) (.cons p2 (.cons p72823 .nil)) (by decide +kernel)
private theorem p1934768107 : Nat.Prime 1934768107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (41, 1), (291293, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p291293 .nil)))) (by decide +kernel)
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p22613 : Nat.Prime 22613 :=
  certified_prime (a:=2) (f:=[(2, 2), (5653, 1)]) (.cons p2 (.cons p5653 .nil)) (by decide +kernel)
private theorem p1934768281 : Nat.Prime 1934768281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (31, 1), (22613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 (.cons p22613 .nil)))))) (by decide +kernel)
private theorem row10995 : Covered 10995 10996 :=
  one (certified_pair (j:=10995) (d:=87) p1934768107 p1934768281 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p241889951 : Nat.Prime 241889951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (19, 1), (101, 1), (2521, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p101 (.cons p2521 .nil))))) (by decide +kernel)
private theorem p1935119609 : Nat.Prime 1935119609 :=
  certified_prime (a:=3) (f:=[(2, 3), (241889951, 1)]) (.cons p2 (.cons p241889951 .nil)) (by decide +kernel)
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1935120587 : Nat.Prime 1935120587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1), (241, 1), (9721, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p241 (.cons p9721 .nil))))) (by decide +kernel)
private theorem row10996 : Covered 10996 10997 :=
  one (certified_pair (j:=10996) (d:=489) p1935119609 p1935120587 (by decide +kernel))
private theorem p56659 : Nat.Prime 56659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p71 .nil))))) (by decide +kernel)
private theorem p34561991 : Nat.Prime 34561991 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (61, 1), (56659, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p56659 .nil)))) (by decide +kernel)
private theorem p1935471497 : Nat.Prime 1935471497 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (34561991, 1)]) (.cons p2 (.cons p7 (.cons p34561991 .nil))) (by decide +kernel)
private theorem p4501099 : Nat.Prime 4501099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (139, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p257 .nil))))) (by decide +kernel)
private theorem p1935472571 : Nat.Prime 1935472571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (4501099, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p4501099 .nil)))) (by decide +kernel)
private theorem row10997 : Covered 10997 10998 :=
  one (certified_pair (j:=10997) (d:=537) p1935471497 p1935472571 (by decide +kernel))
private theorem p12757 : Nat.Prime 12757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p1935823723 : Nat.Prime 1935823723 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (3613, 1), (12757, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3613 (.cons p12757 .nil))))) (by decide +kernel)
private theorem p1935824281 : Nat.Prime 1935824281 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (887, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p887 (.cons p1399 .nil)))))) (by decide +kernel)
private theorem row10998 : Covered 10998 10999 :=
  one (certified_pair (j:=10998) (d:=279) p1935823723 p1935824281 (by decide +kernel))
private theorem p3445153 : Nat.Prime 3445153 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (17, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2111 .nil)))) (by decide +kernel)
private theorem p1936175987 : Nat.Prime 1936175987 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1), (3445153, 1)]) (.cons p2 (.cons p281 (.cons p3445153 .nil))) (by decide +kernel)
private theorem p13879 : Nat.Prime 13879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p1936176017 : Nat.Prime 1936176017 :=
  certified_prime (a:=3) (f:=[(2, 4), (8719, 1), (13879, 1)]) (.cons p2 (.cons p8719 (.cons p13879 .nil))) (by decide +kernel)
private theorem row10999 : Covered 10999 11000 :=
  one (certified_pair (j:=10999) (d:=15) p1936175987 p1936176017 (by decide +kernel))
private theorem p18287 : Nat.Prime 18287 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (223, 1)]) (.cons p2 (.cons p41 (.cons p223 .nil))) (by decide +kernel)
private theorem p256019 : Nat.Prime 256019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (18287, 1)]) (.cons p2 (.cons p7 (.cons p18287 .nil))) (by decide +kernel)
private theorem p31234319 : Nat.Prime 31234319 :=
  certified_prime (a:=7) (f:=[(2, 1), (61, 1), (256019, 1)]) (.cons p2 (.cons p61 (.cons p256019 .nil))) (by decide +kernel)
private theorem p1936527779 : Nat.Prime 1936527779 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (31234319, 1)]) (.cons p2 (.cons p31 (.cons p31234319 .nil))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p60516509 : Nat.Prime 60516509 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (877, 1), (1327, 1)]) (.cons p2 (.cons p13 (.cons p877 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p1936528289 : Nat.Prime 1936528289 :=
  certified_prime (a:=3) (f:=[(2, 5), (60516509, 1)]) (.cons p2 (.cons p60516509 .nil)) (by decide +kernel)
private theorem row11000 : Covered 11000 11001 :=
  one (certified_pair (j:=11000) (d:=255) p1936527779 p1936528289 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1936879363 : Nat.Prime 1936879363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (73, 1), (103, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p103 (.cons p1301 .nil)))))) (by decide +kernel)
private theorem p14011 : Nat.Prime 14011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 .nil)))) (by decide +kernel)
private theorem p10087921 : Nat.Prime 10087921 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (14011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14011 .nil)))) (by decide +kernel)
private theorem p1936880833 : Nat.Prime 1936880833 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (10087921, 1)]) (.cons p2 (.cons p3 (.cons p10087921 .nil))) (by decide +kernel)
private theorem row11001 : Covered 11001 11002 :=
  one (certified_pair (j:=11001) (d:=735) p1936879363 p1936880833 (by decide +kernel))
private theorem p7393 : Nat.Prime 7393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1937232149 : Nat.Prime 1937232149 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (601, 1), (7393, 1)]) (.cons p2 (.cons p109 (.cons p601 (.cons p7393 .nil)))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3614239 : Nat.Prime 3614239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p14456957 : Nat.Prime 14456957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3614239, 1)]) (.cons p2 (.cons p3614239 .nil)) (by decide +kernel)
private theorem p1937232239 : Nat.Prime 1937232239 :=
  certified_prime (a:=13) (f:=[(2, 1), (67, 1), (14456957, 1)]) (.cons p2 (.cons p67 (.cons p14456957 .nil))) (by decide +kernel)
private theorem row11002 : Covered 11002 11003 :=
  one (certified_pair (j:=11002) (d:=45) p1937232149 p1937232239 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p7559 : Nat.Prime 7559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p1937583353 : Nat.Prime 1937583353 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 2), (7559, 1)]) (.cons p2 (.cons p179 (.cons p7559 .nil))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p5236717 : Nat.Prime 5236717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (281, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p1553 .nil)))) (by decide +kernel)
private theorem p1937585291 : Nat.Prime 1937585291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (5236717, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p5236717 .nil)))) (by decide +kernel)
private theorem row11003 : Covered 11003 11004 :=
  one (certified_pair (j:=11003) (d:=969) p1937583353 p1937585291 (by decide +kernel))
private theorem p807473 : Nat.Prime 807473 :=
  certified_prime (a:=3) (f:=[(2, 4), (109, 1), (463, 1)]) (.cons p2 (.cons p109 (.cons p463 .nil))) (by decide +kernel)
private theorem p1614947 : Nat.Prime 1614947 :=
  certified_prime (a:=2) (f:=[(2, 1), (807473, 1)]) (.cons p2 (.cons p807473 .nil)) (by decide +kernel)
private theorem p1937936401 : Nat.Prime 1937936401 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 2), (1614947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1614947 .nil)))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p11149 : Nat.Prime 11149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p929 .nil))) (by decide +kernel)
private theorem p111491 : Nat.Prime 111491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11149, 1)]) (.cons p2 (.cons p5 (.cons p11149 .nil))) (by decide +kernel)
private theorem p1937936563 : Nat.Prime 1937936563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2897, 1), (111491, 1)]) (.cons p2 (.cons p3 (.cons p2897 (.cons p111491 .nil)))) (by decide +kernel)
private theorem row11004 : Covered 11004 11005 :=
  one (certified_pair (j:=11004) (d:=81) p1937936401 p1937936563 (by decide +kernel))
private theorem p131713 : Nat.Prime 131713 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1938288509 : Nat.Prime 1938288509 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (283, 1), (131713, 1)]) (.cons p2 (.cons p13 (.cons p283 (.cons p131713 .nil)))) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p1938288839 : Nat.Prime 1938288839 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (131, 1), (401, 1), (971, 1)]) (.cons p2 (.cons p19 (.cons p131 (.cons p401 (.cons p971 .nil))))) (by decide +kernel)
private theorem row11005 : Covered 11005 11006 :=
  one (certified_pair (j:=11005) (d:=165) p1938288509 p1938288839 (by decide +kernel))
private theorem p16447 : Nat.Prime 16447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2741, 1)]) (.cons p2 (.cons p3 (.cons p2741 .nil))) (by decide +kernel)
private theorem p969320393 : Nat.Prime 969320393 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (139, 1), (16447, 1)]) (.cons p2 (.cons p53 (.cons p139 (.cons p16447 .nil)))) (by decide +kernel)
private theorem p1938640787 : Nat.Prime 1938640787 :=
  certified_prime (a:=2) (f:=[(2, 1), (969320393, 1)]) (.cons p2 (.cons p969320393 .nil)) (by decide +kernel)
private theorem p1938641009 : Nat.Prime 1938641009 :=
  certified_prime (a:=3) (f:=[(2, 4), (277, 1), (421, 1), (1039, 1)]) (.cons p2 (.cons p277 (.cons p421 (.cons p1039 .nil)))) (by decide +kernel)
private theorem row11006 : Covered 11006 11007 :=
  one (certified_pair (j:=11006) (d:=111) p1938640787 p1938641009 (by decide +kernel))
private theorem p92333 : Nat.Prime 92333 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (563, 1)]) (.cons p2 (.cons p41 (.cons p563 .nil))) (by decide +kernel)
private theorem p32316551 : Nat.Prime 32316551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (7, 1), (92333, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p92333 .nil)))) (by decide +kernel)
private theorem p1938993061 : Nat.Prime 1938993061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (32316551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32316551 .nil)))) (by decide +kernel)
private theorem p645041 : Nat.Prime 645041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p733 .nil)))) (by decide +kernel)
private theorem p1938993247 : Nat.Prime 1938993247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (167, 1), (645041, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p645041 .nil)))) (by decide +kernel)
private theorem row11007 : Covered 11007 11008 :=
  one (certified_pair (j:=11007) (d:=93) p1938993061 p1938993247 (by decide +kernel))
private theorem p644729 : Nat.Prime 644729 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p397 .nil)))) (by decide +kernel)
private theorem p1939344833 : Nat.Prime 1939344833 :=
  certified_prime (a:=3) (f:=[(2, 6), (47, 1), (644729, 1)]) (.cons p2 (.cons p47 (.cons p644729 .nil))) (by decide +kernel)
private theorem p40361 : Nat.Prime 40361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p1939346051 : Nat.Prime 1939346051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (31, 2), (40361, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p40361 .nil)))) (by decide +kernel)
private theorem row11008 : Covered 11008 11009 :=
  one (certified_pair (j:=11008) (d:=609) p1939344833 p1939346051 (by decide +kernel))
private theorem p1939697237 : Nat.Prime 1939697237 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (1847, 1), (2549, 1)]) (.cons p2 (.cons p103 (.cons p1847 (.cons p2549 .nil)))) (by decide +kernel)
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p26212139 : Nat.Prime 26212139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2731, 1), (4799, 1)]) (.cons p2 (.cons p2731 (.cons p4799 .nil))) (by decide +kernel)
private theorem p1939698287 : Nat.Prime 1939698287 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (26212139, 1)]) (.cons p2 (.cons p37 (.cons p26212139 .nil))) (by decide +kernel)
private theorem row11009 : Covered 11009 11010 :=
  one (certified_pair (j:=11009) (d:=525) p1939697237 p1939698287 (by decide +kernel))
private theorem p19469 : Nat.Prime 19469 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (157, 1)]) (.cons p2 (.cons p31 (.cons p157 .nil))) (by decide +kernel)
private theorem p623009 : Nat.Prime 623009 :=
  certified_prime (a:=3) (f:=[(2, 5), (19469, 1)]) (.cons p2 (.cons p19469 .nil)) (by decide +kernel)
private theorem p1940050027 : Nat.Prime 1940050027 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (173, 1), (623009, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p623009 .nil)))) (by decide +kernel)
private theorem p17291 : Nat.Prime 17291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p1940050201 : Nat.Prime 1940050201 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 2), (11, 1), (17, 1), (17291, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p17291 .nil)))))) (by decide +kernel)
private theorem row11010 : Covered 11010 11011 :=
  one (certified_pair (j:=11010) (d:=87) p1940050027 p1940050201 (by decide +kernel))
private theorem p9319 : Nat.Prime 9319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p970201091 : Nat.Prime 970201091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (359, 1), (9319, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p359 (.cons p9319 .nil))))) (by decide +kernel)
private theorem p1940402183 : Nat.Prime 1940402183 :=
  certified_prime (a:=5) (f:=[(2, 1), (970201091, 1)]) (.cons p2 (.cons p970201091 .nil)) (by decide +kernel)
private theorem p7240309 : Nat.Prime 7240309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (37, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p709 .nil))))) (by decide +kernel)
private theorem p1940402813 : Nat.Prime 1940402813 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (7240309, 1)]) (.cons p2 (.cons p67 (.cons p7240309 .nil))) (by decide +kernel)
private theorem row11011 : Covered 11011 11012 :=
  one (certified_pair (j:=11011) (d:=315) p1940402183 p1940402813 (by decide +kernel))
private theorem p48518861 : Nat.Prime 48518861 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (181, 1), (1031, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p181 (.cons p1031 .nil))))) (by decide +kernel)
private theorem p97037723 : Nat.Prime 97037723 :=
  certified_prime (a:=2) (f:=[(2, 1), (48518861, 1)]) (.cons p2 (.cons p48518861 .nil)) (by decide +kernel)
private theorem p1940754461 : Nat.Prime 1940754461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (97037723, 1)]) (.cons p2 (.cons p5 (.cons p97037723 .nil))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1940755367 : Nat.Prime 1940755367 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (67, 1), (337, 1), (3907, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p337 (.cons p3907 .nil))))) (by decide +kernel)
private theorem row11012 : Covered 11012 11013 :=
  one (certified_pair (j:=11012) (d:=453) p1940754461 p1940755367 (by decide +kernel))
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p1941107221 : Nat.Prime 1941107221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (13, 1), (113, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p113 (.cons p2447 .nil)))))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p127219 : Nat.Prime 127219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p233 .nil))))) (by decide +kernel)
private theorem p1941107503 : Nat.Prime 1941107503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2543, 1), (127219, 1)]) (.cons p2 (.cons p3 (.cons p2543 (.cons p127219 .nil)))) (by decide +kernel)
private theorem row11013 : Covered 11013 11014 :=
  one (certified_pair (j:=11013) (d:=141) p1941107221 p1941107503 (by decide +kernel))
private theorem p26893 : Nat.Prime 26893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p121341217 : Nat.Prime 121341217 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (47, 1), (26893, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p26893 .nil)))) (by decide +kernel)
private theorem p1941459473 : Nat.Prime 1941459473 :=
  certified_prime (a:=3) (f:=[(2, 4), (121341217, 1)]) (.cons p2 (.cons p121341217 .nil)) (by decide +kernel)
private theorem p3217 : Nat.Prime 3217 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p2734451 : Nat.Prime 2734451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (17, 1), (3217, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p3217 .nil)))) (by decide +kernel)
private theorem p1941460211 : Nat.Prime 1941460211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (2734451, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p2734451 .nil)))) (by decide +kernel)
private theorem row11014 : Covered 11014 11015 :=
  one (certified_pair (j:=11014) (d:=369) p1941459473 p1941460211 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p47491 : Nat.Prime 47491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1583 .nil)))) (by decide +kernel)
private theorem p1941812009 : Nat.Prime 1941812009 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (269, 1), (47491, 1)]) (.cons p2 (.cons p19 (.cons p269 (.cons p47491 .nil)))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p1941812699 : Nat.Prime 1941812699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3413, 1), (40639, 1)]) (.cons p2 (.cons p7 (.cons p3413 (.cons p40639 .nil)))) (by decide +kernel)
private theorem row11015 : Covered 11015 11016 :=
  one (certified_pair (j:=11015) (d:=345) p1941812009 p1941812699 (by decide +kernel))
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p11161867 : Nat.Prime 11161867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (523, 1), (3557, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p3557 .nil)))) (by decide +kernel)
private theorem p1942164859 : Nat.Prime 1942164859 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (29, 1), (11161867, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p11161867 .nil)))) (by decide +kernel)
private theorem p1942164937 : Nat.Prime 1942164937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (149, 1), (269, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p269 (.cons p673 .nil))))) (by decide +kernel)
private theorem row11016 : Covered 11016 11017 :=
  one (certified_pair (j:=11016) (d:=39) p1942164859 p1942164937 (by decide +kernel))
private theorem p373561 : Nat.Prime 373561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p283 .nil))))) (by decide +kernel)
private theorem p1942517201 : Nat.Prime 1942517201 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (13, 1), (373561, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p373561 .nil)))) (by decide +kernel)
private theorem p67369 : Nat.Prime 67369 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 .nil)))) (by decide +kernel)
private theorem p1942517747 : Nat.Prime 1942517747 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1109, 1), (67369, 1)]) (.cons p2 (.cons p13 (.cons p1109 (.cons p67369 .nil)))) (by decide +kernel)
private theorem row11017 : Covered 11017 11018 :=
  one (certified_pair (j:=11017) (d:=273) p1942517201 p1942517747 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p4336763 : Nat.Prime 4336763 :=
  certified_prime (a:=2) (f:=[(2, 1), (331, 1), (6551, 1)]) (.cons p2 (.cons p331 (.cons p6551 .nil))) (by decide +kernel)
private theorem p971434913 : Nat.Prime 971434913 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (4336763, 1)]) (.cons p2 (.cons p7 (.cons p4336763 .nil))) (by decide +kernel)
private theorem p1942869827 : Nat.Prime 1942869827 :=
  certified_prime (a:=2) (f:=[(2, 1), (971434913, 1)]) (.cons p2 (.cons p971434913 .nil)) (by decide +kernel)
private theorem p14449 : Nat.Prime 14449 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1942870337 : Nat.Prime 1942870337 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (191, 1), (14449, 1)]) (.cons p2 (.cons p11 (.cons p191 (.cons p14449 .nil)))) (by decide +kernel)
private theorem row11018 : Covered 11018 11019 :=
  one (certified_pair (j:=11018) (d:=255) p1942869827 p1942870337 (by decide +kernel))
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p44293 : Nat.Prime 44293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p3691 .nil))) (by decide +kernel)
private theorem p1943222497 : Nat.Prime 1943222497 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (457, 1), (44293, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p44293 .nil)))) (by decide +kernel)
private theorem p65257 : Nat.Prime 65257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2719, 1)]) (.cons p2 (.cons p3 (.cons p2719 .nil))) (by decide +kernel)
private theorem p1943222947 : Nat.Prime 1943222947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (709, 1), (65257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p709 (.cons p65257 .nil))))) (by decide +kernel)
private theorem row11019 : Covered 11019 11020 :=
  one (certified_pair (j:=11019) (d:=225) p1943222497 p1943222947 (by decide +kernel))
private theorem p2107999 : Nat.Prime 2107999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (103, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p379 .nil)))) (by decide +kernel)
private theorem p1943575079 : Nat.Prime 1943575079 :=
  certified_prime (a:=17) (f:=[(2, 1), (461, 1), (2107999, 1)]) (.cons p2 (.cons p461 (.cons p2107999 .nil))) (by decide +kernel)
private theorem p122299 : Nat.Prime 122299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p109 .nil))))) (by decide +kernel)
private theorem p1943575709 : Nat.Prime 1943575709 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (137, 1), (122299, 1)]) (.cons p2 (.cons p29 (.cons p137 (.cons p122299 .nil)))) (by decide +kernel)
private theorem row11020 : Covered 11020 11021 :=
  one (certified_pair (j:=11020) (d:=315) p1943575079 p1943575709 (by decide +kernel))
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p1943928059 : Nat.Prime 1943928059 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (3023, 1), (11087, 1)]) (.cons p2 (.cons p29 (.cons p3023 (.cons p11087 .nil)))) (by decide +kernel)
private theorem p30373877 : Nat.Prime 30373877 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (53, 1), (103, 1), (107, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p103 (.cons p107 .nil))))) (by decide +kernel)
private theorem p242991017 : Nat.Prime 242991017 :=
  certified_prime (a:=3) (f:=[(2, 3), (30373877, 1)]) (.cons p2 (.cons p30373877 .nil)) (by decide +kernel)
private theorem p1943928137 : Nat.Prime 1943928137 :=
  certified_prime (a:=3) (f:=[(2, 3), (242991017, 1)]) (.cons p2 (.cons p242991017 .nil)) (by decide +kernel)
private theorem row11021 : Covered 11021 11022 :=
  one (certified_pair (j:=11021) (d:=39) p1943928059 p1943928137 (by decide +kernel))
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p1218221 : Nat.Prime 1218221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (3583, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p3583 .nil)))) (by decide +kernel)
private theorem p1944280717 : Nat.Prime 1944280717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (1218221, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1218221 .nil))))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p121139 : Nat.Prime 121139 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1637, 1)]) (.cons p2 (.cons p37 (.cons p1637 .nil))) (by decide +kernel)
private theorem p1944280951 : Nat.Prime 1944280951 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 2), (107, 1), (121139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p121139 .nil))))) (by decide +kernel)
private theorem row11022 : Covered 11022 11023 :=
  one (certified_pair (j:=11022) (d:=117) p1944280717 p1944280951 (by decide +kernel))
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p1131917 : Nat.Prime 1131917 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (4639, 1)]) (.cons p2 (.cons p61 (.cons p4639 .nil))) (by decide +kernel)
private theorem p1944633407 : Nat.Prime 1944633407 :=
  certified_prime (a:=5) (f:=[(2, 1), (859, 1), (1131917, 1)]) (.cons p2 (.cons p859 (.cons p1131917 .nil))) (by decide +kernel)
private theorem p9921601 : Nat.Prime 9921601 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (5, 2), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1944633797 : Nat.Prime 1944633797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (9921601, 1)]) (.cons p2 (.cons p7 (.cons p9921601 .nil))) (by decide +kernel)
private theorem row11023 : Covered 11023 11024 :=
  one (certified_pair (j:=11023) (d:=195) p1944633407 p1944633797 (by decide +kernel))
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p1944986261 : Nat.Prime 1944986261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (23, 1), (137, 1), (4409, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p137 (.cons p4409 .nil)))))) (by decide +kernel)
private theorem p32173 : Nat.Prime 32173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 .nil)))) (by decide +kernel)
private theorem p1944986543 : Nat.Prime 1944986543 :=
  certified_prime (a:=5) (f:=[(2, 1), (167, 1), (181, 1), (32173, 1)]) (.cons p2 (.cons p167 (.cons p181 (.cons p32173 .nil)))) (by decide +kernel)
private theorem row11024 : Covered 11024 11025 :=
  one (certified_pair (j:=11024) (d:=141) p1944986261 p1944986543 (by decide +kernel))
private theorem p91433 : Nat.Prime 91433 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1039, 1)]) (.cons p2 (.cons p11 (.cons p1039 .nil))) (by decide +kernel)
private theorem p182867 : Nat.Prime 182867 :=
  certified_prime (a:=2) (f:=[(2, 1), (91433, 1)]) (.cons p2 (.cons p91433 .nil)) (by decide +kernel)
private theorem p1945339147 : Nat.Prime 1945339147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (197, 1), (182867, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p182867 .nil)))) (by decide +kernel)
private theorem p1945339321 : Nat.Prime 1945339321 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (457, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p457 (.cons p1867 .nil)))))) (by decide +kernel)
private theorem row11025 : Covered 11025 11026 :=
  one (certified_pair (j:=11025) (d:=87) p1945339147 p1945339321 (by decide +kernel))
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p1945691819 : Nat.Prime 1945691819 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (41, 1), (499, 1), (6793, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p499 (.cons p6793 .nil))))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p243211547 : Nat.Prime 243211547 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (607, 1), (2251, 1)]) (.cons p2 (.cons p89 (.cons p607 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p1945692377 : Nat.Prime 1945692377 :=
  certified_prime (a:=3) (f:=[(2, 3), (243211547, 1)]) (.cons p2 (.cons p243211547 .nil)) (by decide +kernel)
private theorem row11026 : Covered 11026 11027 :=
  one (certified_pair (j:=11026) (d:=279) p1945691819 p1945692377 (by decide +kernel))
private theorem p794953 : Nat.Prime 794953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (61, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p181 .nil)))) (by decide +kernel)
private theorem p57236617 : Nat.Prime 57236617 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (794953, 1)]) (.cons p2 (.cons p3 (.cons p794953 .nil))) (by decide +kernel)
private theorem p1946044979 : Nat.Prime 1946044979 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (57236617, 1)]) (.cons p2 (.cons p17 (.cons p57236617 .nil))) (by decide +kernel)
private theorem p121627813 : Nat.Prime 121627813 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (41, 1), (269, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p269 (.cons p919 .nil))))) (by decide +kernel)
private theorem p1946045009 : Nat.Prime 1946045009 :=
  certified_prime (a:=3) (f:=[(2, 4), (121627813, 1)]) (.cons p2 (.cons p121627813 .nil)) (by decide +kernel)
private theorem row11027 : Covered 11027 11028 :=
  one (certified_pair (j:=11027) (d:=15) p1946044979 p1946045009 (by decide +kernel))
private theorem p39089 : Nat.Prime 39089 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p349 .nil))) (by decide +kernel)
private theorem p1946397667 : Nat.Prime 1946397667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (193, 1), (39089, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p193 (.cons p39089 .nil))))) (by decide +kernel)
private theorem p62003 : Nat.Prime 62003 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1069, 1)]) (.cons p2 (.cons p29 (.cons p1069 .nil))) (by decide +kernel)
private theorem p1946398177 : Nat.Prime 1946398177 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (109, 1), (62003, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p62003 .nil)))) (by decide +kernel)
private theorem row11028 : Covered 11028 11029 :=
  one (certified_pair (j:=11028) (d:=255) p1946397667 p1946398177 (by decide +kernel))
private theorem p88488661 : Nat.Prime 88488661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (41, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 (.cons p2767 .nil)))))) (by decide +kernel)
private theorem p1946750543 : Nat.Prime 1946750543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (88488661, 1)]) (.cons p2 (.cons p11 (.cons p88488661 .nil))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p82003 : Nat.Prime 82003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p173 .nil)))) (by decide +kernel)
private theorem p1946751221 : Nat.Prime 1946751221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1187, 1), (82003, 1)]) (.cons p2 (.cons p5 (.cons p1187 (.cons p82003 .nil)))) (by decide +kernel)
private theorem row11029 : Covered 11029 11030 :=
  one (certified_pair (j:=11029) (d:=339) p1946750543 p1946751221 (by decide +kernel))
private theorem p4346213 : Nat.Prime 4346213 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (53, 1), (83, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p53 (.cons p83 .nil))))) (by decide +kernel)
private theorem p8692427 : Nat.Prime 8692427 :=
  certified_prime (a:=2) (f:=[(2, 1), (4346213, 1)]) (.cons p2 (.cons p4346213 .nil)) (by decide +kernel)
private theorem p1947103649 : Nat.Prime 1947103649 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (8692427, 1)]) (.cons p2 (.cons p7 (.cons p8692427 .nil))) (by decide +kernel)
private theorem p14543 : Nat.Prime 14543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (661, 1)]) (.cons p2 (.cons p11 (.cons p661 .nil))) (by decide +kernel)
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p66943 : Nat.Prime 66943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3719, 1)]) (.cons p2 (.cons p3 (.cons p3719 .nil))) (by decide +kernel)
private theorem p1947104099 : Nat.Prime 1947104099 :=
  certified_prime (a:=2) (f:=[(2, 1), (14543, 1), (66943, 1)]) (.cons p2 (.cons p14543 (.cons p66943 .nil))) (by decide +kernel)
private theorem row11030 : Covered 11030 11031 :=
  one (certified_pair (j:=11030) (d:=225) p1947103649 p1947104099 (by decide +kernel))
private theorem p1947456829 : Nat.Prime 1947456829 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (17, 1), (23, 1), (31, 1), (4463, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p31 (.cons p4463 .nil)))))) (by decide +kernel)
private theorem p1947456967 : Nat.Prime 1947456967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 2), (23, 1), (79, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 (.cons p79 (.cons p151 .nil))))))) (by decide +kernel)
private theorem row11031 : Covered 11031 11032 :=
  one (certified_pair (j:=11031) (d:=69) p1947456829 p1947456967 (by decide +kernel))
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1947809741 : Nat.Prime 1947809741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 2), (71, 1), (2593, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p71 (.cons p2593 .nil))))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11959 : Nat.Prime 11959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p1993 .nil))) (by decide +kernel)
private theorem p1947810167 : Nat.Prime 1947810167 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (37, 1), (71, 1), (11959, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p71 (.cons p11959 .nil))))) (by decide +kernel)
private theorem row11032 : Covered 11032 11033 :=
  one (certified_pair (j:=11032) (d:=213) p1947809741 p1947810167 (by decide +kernel))
private theorem p443167 : Nat.Prime 443167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (233, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p317 .nil)))) (by decide +kernel)
private theorem p1948162133 : Nat.Prime 1948162133 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1), (443167, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p443167 .nil)))) (by decide +kernel)
private theorem p9209 : Nat.Prime 9209 :=
  certified_prime (a:=3) (f:=[(2, 3), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p1948163951 : Nat.Prime 1948163951 :=
  certified_prime (a:=26) (f:=[(2, 1), (5, 2), (4231, 1), (9209, 1)]) (.cons p2 (.cons p5 (.cons p4231 (.cons p9209 .nil)))) (by decide +kernel)
private theorem row11033 : Covered 11033 11034 :=
  one (certified_pair (j:=11033) (d:=909) p1948162133 p1948163951 (by decide +kernel))
private theorem p129901 : Nat.Prime 129901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p433 .nil)))) (by decide +kernel)
private theorem p1948515001 : Nat.Prime 1948515001 :=
  certified_prime (a:=28) (f:=[(2, 3), (3, 1), (5, 4), (129901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p129901 .nil)))) (by decide +kernel)
private theorem p1948517323 : Nat.Prime 1948517323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (163, 2), (719, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p163 (.cons p719 .nil))))) (by decide +kernel)
private theorem row11034 : Covered 11034 11035 :=
  one (certified_pair (j:=11034) (d:=1161) p1948515001 p1948517323 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p327211 : Nat.Prime 327211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p839 .nil))))) (by decide +kernel)
private theorem p1948868717 : Nat.Prime 1948868717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1489, 1), (327211, 1)]) (.cons p2 (.cons p1489 (.cons p327211 .nil))) (by decide +kernel)
private theorem p66041 : Nat.Prime 66041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p1948869911 : Nat.Prime 1948869911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (227, 1), (66041, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p227 (.cons p66041 .nil))))) (by decide +kernel)
private theorem row11035 : Covered 11035 11036 :=
  one (certified_pair (j:=11035) (d:=597) p1948868717 p1948869911 (by decide +kernel))
private theorem p1400303 : Nat.Prime 1400303 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (127, 1), (149, 1)]) (.cons p2 (.cons p37 (.cons p127 (.cons p149 .nil)))) (by decide +kernel)
private theorem p2800607 : Nat.Prime 2800607 :=
  certified_prime (a:=5) (f:=[(2, 1), (1400303, 1)]) (.cons p2 (.cons p1400303 .nil)) (by decide +kernel)
private theorem p487305619 : Nat.Prime 487305619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (2800607, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2800607 .nil)))) (by decide +kernel)
private theorem p1949222477 : Nat.Prime 1949222477 :=
  certified_prime (a:=2) (f:=[(2, 2), (487305619, 1)]) (.cons p2 (.cons p487305619 .nil)) (by decide +kernel)
private theorem p23041 : Nat.Prime 23041 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p21149 : Nat.Prime 21149 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (311, 1)]) (.cons p2 (.cons p17 (.cons p311 .nil))) (by decide +kernel)
private theorem p42299 : Nat.Prime 42299 :=
  certified_prime (a:=2) (f:=[(2, 1), (21149, 1)]) (.cons p2 (.cons p21149 .nil)) (by decide +kernel)
private theorem p1949222519 : Nat.Prime 1949222519 :=
  certified_prime (a:=17) (f:=[(2, 1), (23041, 1), (42299, 1)]) (.cons p2 (.cons p23041 (.cons p42299 .nil))) (by decide +kernel)
private theorem row11036 : Covered 11036 11037 :=
  one (certified_pair (j:=11036) (d:=21) p1949222477 p1949222519 (by decide +kernel))
private theorem p1279249 : Nat.Prime 1279249 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (29, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p919 .nil)))) (by decide +kernel)
private theorem p1949575477 : Nat.Prime 1949575477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (127, 1), (1279249, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p1279249 .nil)))) (by decide +kernel)
private theorem p618913 : Nat.Prime 618913 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (7, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 .nil)))) (by decide +kernel)
private theorem p1949575951 : Nat.Prime 1949575951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (618913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p618913 .nil))))) (by decide +kernel)
private theorem row11037 : Covered 11037 11038 :=
  one (certified_pair (j:=11037) (d:=237) p1949575477 p1949575951 (by decide +kernel))
private theorem p22158277 : Nat.Prime 22158277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (59, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p59 (.cons p263 .nil)))))) (by decide +kernel)
private theorem p1949928377 : Nat.Prime 1949928377 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (22158277, 1)]) (.cons p2 (.cons p11 (.cons p22158277 .nil))) (by decide +kernel)
private theorem p1949929547 : Nat.Prime 1949929547 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (227, 1), (467, 1), (541, 1)]) (.cons p2 (.cons p17 (.cons p227 (.cons p467 (.cons p541 .nil))))) (by decide +kernel)
private theorem row11038 : Covered 11038 11039 :=
  one (certified_pair (j:=11038) (d:=585) p1949928377 p1949929547 (by decide +kernel))
private theorem p738743 : Nat.Prime 738743 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (67, 1), (149, 1)]) (.cons p2 (.cons p37 (.cons p67 (.cons p149 .nil)))) (by decide +kernel)
private theorem p8864917 : Nat.Prime 8864917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (738743, 1)]) (.cons p2 (.cons p3 (.cons p738743 .nil))) (by decide +kernel)
private theorem p1950281741 : Nat.Prime 1950281741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (8864917, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p8864917 .nil)))) (by decide +kernel)
private theorem p61099 : Nat.Prime 61099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p599 .nil)))) (by decide +kernel)
private theorem p733189 : Nat.Prime 733189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61099, 1)]) (.cons p2 (.cons p3 (.cons p61099 .nil))) (by decide +kernel)
private theorem p975141371 : Nat.Prime 975141371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (733189, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p733189 .nil))))) (by decide +kernel)
private theorem p1950282743 : Nat.Prime 1950282743 :=
  certified_prime (a:=5) (f:=[(2, 1), (975141371, 1)]) (.cons p2 (.cons p975141371 .nil)) (by decide +kernel)
private theorem row11039 : Covered 11039 11040 :=
  one (certified_pair (j:=11039) (d:=501) p1950281741 p1950282743 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p1950635017 : Nat.Prime 1950635017 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (11, 1), (1019, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1019 (.cons p2417 .nil))))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p1950636091 : Nat.Prime 1950636091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1), (43, 1), (2837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 (.cons p43 (.cons p2837 .nil))))))) (by decide +kernel)
private theorem row11040 : Covered 11040 11041 :=
  one (certified_pair (j:=11040) (d:=537) p1950635017 p1950636091 (by decide +kernel))
private theorem p22697 : Nat.Prime 22697 :=
  certified_prime (a:=3) (f:=[(2, 3), (2837, 1)]) (.cons p2 (.cons p2837 .nil)) (by decide +kernel)
private theorem p42979 : Nat.Prime 42979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p1950988727 : Nat.Prime 1950988727 :=
  certified_prime (a:=5) (f:=[(2, 1), (22697, 1), (42979, 1)]) (.cons p2 (.cons p22697 (.cons p42979 .nil))) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p69678181 : Nat.Prime 69678181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (13, 1), (2707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p2707 .nil)))))) (by decide +kernel)
private theorem p1950989069 : Nat.Prime 1950989069 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (69678181, 1)]) (.cons p2 (.cons p7 (.cons p69678181 .nil))) (by decide +kernel)
private theorem row11041 : Covered 11041 11042 :=
  one (certified_pair (j:=11041) (d:=171) p1950988727 p1950989069 (by decide +kernel))
private theorem p195134227 : Nat.Prime 195134227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (199, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p199 (.cons p631 .nil)))))) (by decide +kernel)
private theorem p1951342271 : Nat.Prime 1951342271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (195134227, 1)]) (.cons p2 (.cons p5 (.cons p195134227 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p1951342277 : Nat.Prime 1951342277 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 2), (1699, 2)]) (.cons p2 (.cons p13 (.cons p1699 .nil))) (by decide +kernel)
private theorem row11042 : Covered 11042 11043 :=
  one (certified_pair (j:=11042) (d:=3) p1951342271 p1951342277 (by decide +kernel))
private theorem p842701 : Nat.Prime 842701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (53, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1951695517 : Nat.Prime 1951695517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (193, 1), (842701, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p842701 .nil)))) (by decide +kernel)
private theorem p335689 : Nat.Prime 335689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (71, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p197 .nil)))) (by decide +kernel)
private theorem p1951695847 : Nat.Prime 1951695847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (19, 1), (335689, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p335689 .nil))))) (by decide +kernel)
private theorem row11043 : Covered 11043 11044 :=
  one (certified_pair (j:=11043) (d:=165) p1951695517 p1951695847 (by decide +kernel))
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p12263 : Nat.Prime 12263 :=
  certified_prime (a:=5) (f:=[(2, 1), (6131, 1)]) (.cons p2 (.cons p6131 .nil)) (by decide +kernel)
private theorem p1952048867 : Nat.Prime 1952048867 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1), (71, 1), (12263, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p71 (.cons p12263 .nil))))) (by decide +kernel)
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p1952049377 : Nat.Prime 1952049377 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (443, 1), (5987, 1)]) (.cons p2 (.cons p23 (.cons p443 (.cons p5987 .nil)))) (by decide +kernel)
private theorem row11044 : Covered 11044 11045 :=
  one (certified_pair (j:=11044) (d:=255) p1952048867 p1952049377 (by decide +kernel))
private theorem p8272883 : Nat.Prime 8272883 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (137, 1), (277, 1)]) (.cons p2 (.cons p109 (.cons p137 (.cons p277 .nil)))) (by decide +kernel)
private theorem p1952400389 : Nat.Prime 1952400389 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (8272883, 1)]) (.cons p2 (.cons p59 (.cons p8272883 .nil))) (by decide +kernel)
private theorem p10039 : Nat.Prime 10039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p97241 : Nat.Prime 97241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p1952404799 : Nat.Prime 1952404799 :=
  certified_prime (a:=7) (f:=[(2, 1), (10039, 1), (97241, 1)]) (.cons p2 (.cons p10039 (.cons p97241 .nil))) (by decide +kernel)
private theorem row11045 : Covered 11045 11046 :=
  one (certified_pair (j:=11045) (d:=2205) p1952400389 p1952404799 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p1952755963 : Nat.Prime 1952755963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1777, 1), (183151, 1)]) (.cons p2 (.cons p3 (.cons p1777 (.cons p183151 .nil)))) (by decide +kernel)
private theorem p1660507 : Nat.Prime 1660507 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (109, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p2539 .nil)))) (by decide +kernel)
private theorem p1952756233 : Nat.Prime 1952756233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (1660507, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1660507 .nil)))) (by decide +kernel)
private theorem row11046 : Covered 11046 11047 :=
  one (certified_pair (j:=11046) (d:=135) p1952755963 p1952756233 (by decide +kernel))
private theorem p1953109601 : Nat.Prime 1953109601 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (13, 1), (17, 1), (11047, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p11047 .nil))))) (by decide +kernel)
private theorem p5548607 : Nat.Prime 5548607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (251, 1), (1579, 1)]) (.cons p2 (.cons p7 (.cons p251 (.cons p1579 .nil)))) (by decide +kernel)
private theorem p976554833 : Nat.Prime 976554833 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (5548607, 1)]) (.cons p2 (.cons p11 (.cons p5548607 .nil))) (by decide +kernel)
private theorem p1953109667 : Nat.Prime 1953109667 :=
  certified_prime (a:=2) (f:=[(2, 1), (976554833, 1)]) (.cons p2 (.cons p976554833 .nil)) (by decide +kernel)
private theorem row11047 : Covered 11047 11048 :=
  one (certified_pair (j:=11047) (d:=33) p1953109601 p1953109667 (by decide +kernel))
private theorem p687839 : Nat.Prime 687839 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (23, 1), (787, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p787 .nil)))) (by decide +kernel)
private theorem p1953462761 : Nat.Prime 1953462761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (71, 1), (687839, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p687839 .nil)))) (by decide +kernel)
private theorem p4419601 : Nat.Prime 4419601 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 2), (29, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p127 .nil))))) (by decide +kernel)
private theorem p1953463643 : Nat.Prime 1953463643 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (4419601, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p4419601 .nil)))) (by decide +kernel)
private theorem row11048 : Covered 11048 11049 :=
  one (certified_pair (j:=11048) (d:=441) p1953462761 p1953463643 (by decide +kernel))
private theorem p162818053 : Nat.Prime 162818053 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (41, 1), (59, 1), (71, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p59 (.cons p71 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p1953816637 : Nat.Prime 1953816637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (162818053, 1)]) (.cons p2 (.cons p3 (.cons p162818053 .nil))) (by decide +kernel)
private theorem p190097 : Nat.Prime 190097 :=
  certified_prime (a:=3) (f:=[(2, 4), (109, 2)]) (.cons p2 (.cons p109 .nil)) (by decide +kernel)
private theorem p1953816967 : Nat.Prime 1953816967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (571, 1), (190097, 1)]) (.cons p2 (.cons p3 (.cons p571 (.cons p190097 .nil)))) (by decide +kernel)
private theorem row11049 : Covered 11049 11050 :=
  one (certified_pair (j:=11049) (d:=165) p1953816637 p1953816967 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p19429 : Nat.Prime 19429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p1619 .nil))) (by decide +kernel)
private theorem p4157807 : Nat.Prime 4157807 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (19429, 1)]) (.cons p2 (.cons p107 (.cons p19429 .nil))) (by decide +kernel)
private theorem p1954169291 : Nat.Prime 1954169291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (4157807, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p4157807 .nil)))) (by decide +kernel)
private theorem p10597 : Nat.Prime 10597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p1954171577 : Nat.Prime 1954171577 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (37, 1), (89, 1), (10597, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p89 (.cons p10597 .nil))))) (by decide +kernel)
private theorem row11050 : Covered 11050 11051 :=
  one (certified_pair (j:=11050) (d:=1143) p1954169291 p1954171577 (by decide +kernel))
private theorem p139608863 : Nat.Prime 139608863 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (71, 1), (151, 1), (383, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p151 (.cons p383 .nil))))) (by decide +kernel)
private theorem p1954524083 : Nat.Prime 1954524083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (139608863, 1)]) (.cons p2 (.cons p7 (.cons p139608863 .nil))) (by decide +kernel)
private theorem p3301561 : Nat.Prime 3301561 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 4), (5, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p1954524113 : Nat.Prime 1954524113 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (3301561, 1)]) (.cons p2 (.cons p37 (.cons p3301561 .nil))) (by decide +kernel)
private theorem row11051 : Covered 11051 11052 :=
  one (certified_pair (j:=11051) (d:=15) p1954524083 p1954524113 (by decide +kernel))
private theorem p1954877737 : Nat.Prime 1954877737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 3), (17, 1), (61, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p61 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p4344173 : Nat.Prime 4344173 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (113, 1), (1373, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p1373 .nil)))) (by decide +kernel)
private theorem p1954877851 : Nat.Prime 1954877851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (4344173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4344173 .nil)))) (by decide +kernel)
private theorem row11052 : Covered 11052 11053 :=
  one (certified_pair (j:=11052) (d:=57) p1954877737 p1954877851 (by decide +kernel))
private theorem p27931873 : Nat.Prime 27931873 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (29, 1), (79, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p79 (.cons p127 .nil))))) (by decide +kernel)
private theorem p1955231111 : Nat.Prime 1955231111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (27931873, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p27931873 .nil)))) (by decide +kernel)
private theorem p210421 : Nat.Prime 210421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p167 .nil))))) (by decide +kernel)
private theorem p1955231933 : Nat.Prime 1955231933 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (101, 1), (210421, 1)]) (.cons p2 (.cons p23 (.cons p101 (.cons p210421 .nil)))) (by decide +kernel)
private theorem row11053 : Covered 11053 11054 :=
  one (certified_pair (j:=11053) (d:=411) p1955231111 p1955231933 (by decide +kernel))
private theorem p135241 : Nat.Prime 135241 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p195558487 : Nat.Prime 195558487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1), (135241, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p135241 .nil)))) (by decide +kernel)
private theorem p1955584871 : Nat.Prime 1955584871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (195558487, 1)]) (.cons p2 (.cons p5 (.cons p195558487 .nil))) (by decide +kernel)
private theorem p35279 : Nat.Prime 35279 :=
  certified_prime (a:=29) (f:=[(2, 1), (31, 1), (569, 1)]) (.cons p2 (.cons p31 (.cons p569 .nil))) (by decide +kernel)
private theorem p11924303 : Nat.Prime 11924303 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (35279, 1)]) (.cons p2 (.cons p13 (.cons p35279 .nil))) (by decide +kernel)
private theorem p1955585693 : Nat.Prime 1955585693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (11924303, 1)]) (.cons p2 (.cons p41 (.cons p11924303 .nil))) (by decide +kernel)
private theorem row11054 : Covered 11054 11055 :=
  one (certified_pair (j:=11054) (d:=411) p1955584871 p1955585693 (by decide +kernel))
private theorem p27551 : Nat.Prime 27551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (19, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p55103 : Nat.Prime 55103 :=
  certified_prime (a:=5) (f:=[(2, 1), (27551, 1)]) (.cons p2 (.cons p27551 .nil)) (by decide +kernel)
private theorem p661237 : Nat.Prime 661237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (55103, 1)]) (.cons p2 (.cons p3 (.cons p55103 .nil))) (by decide +kernel)
private theorem p1955939047 : Nat.Prime 1955939047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (29, 1), (661237, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p661237 .nil))))) (by decide +kernel)
private theorem p31649 : Nat.Prime 31649 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (43, 1)]) (.cons p2 (.cons p23 (.cons p43 .nil))) (by decide +kernel)
private theorem p63299 : Nat.Prime 63299 :=
  certified_prime (a:=2) (f:=[(2, 1), (31649, 1)]) (.cons p2 (.cons p31649 .nil)) (by decide +kernel)
private theorem p1955939101 : Nat.Prime 1955939101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (103, 1), (63299, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p63299 .nil))))) (by decide +kernel)
private theorem row11055 : Covered 11055 11056 :=
  one (certified_pair (j:=11055) (d:=27) p1955939047 p1955939101 (by decide +kernel))
private theorem p1956292427 : Nat.Prime 1956292427 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (1429, 1), (5657, 1)]) (.cons p2 (.cons p11 (.cons p1429 (.cons p5657 .nil)))) (by decide +kernel)
private theorem p37813 : Nat.Prime 37813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1956293369 : Nat.Prime 1956293369 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (223, 1), (37813, 1)]) (.cons p2 (.cons p29 (.cons p223 (.cons p37813 .nil)))) (by decide +kernel)
private theorem row11056 : Covered 11056 11057 :=
  one (certified_pair (j:=11056) (d:=471) p1956292427 p1956293369 (by decide +kernel))
private theorem p165397 : Nat.Prime 165397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p179 .nil))))) (by decide +kernel)
private theorem p1956646511 : Nat.Prime 1956646511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 2), (165397, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p165397 .nil))))) (by decide +kernel)
private theorem p1956646997 : Nat.Prime 1956646997 :=
  certified_prime (a:=2) (f:=[(2, 2), (317, 1), (1103, 1), (1399, 1)]) (.cons p2 (.cons p317 (.cons p1103 (.cons p1399 .nil)))) (by decide +kernel)
private theorem row11057 : Covered 11057 11058 :=
  one (certified_pair (j:=11057) (d:=243) p1956646511 p1956646997 (by decide +kernel))
private theorem p14825761 : Nat.Prime 14825761 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (67, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p461 .nil))))) (by decide +kernel)
private theorem p1957000453 : Nat.Prime 1957000453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (14825761, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14825761 .nil)))) (by decide +kernel)
private theorem p14561 : Nat.Prime 14561 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p815417 : Nat.Prime 815417 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (14561, 1)]) (.cons p2 (.cons p7 (.cons p14561 .nil))) (by decide +kernel)
private theorem p65233361 : Nat.Prime 65233361 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (815417, 1)]) (.cons p2 (.cons p5 (.cons p815417 .nil))) (by decide +kernel)
private theorem p1957000831 : Nat.Prime 1957000831 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (65233361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p65233361 .nil)))) (by decide +kernel)
private theorem row11058 : Covered 11058 11059 :=
  one (certified_pair (j:=11058) (d:=189) p1957000453 p1957000831 (by decide +kernel))
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p19973 : Nat.Prime 19973 :=
  certified_prime (a:=2) (f:=[(2, 2), (4993, 1)]) (.cons p2 (.cons p4993 .nil)) (by decide +kernel)
private theorem p1957354001 : Nat.Prime 1957354001 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 3), (7, 2), (19973, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19973 .nil)))) (by decide +kernel)
private theorem p12497 : Nat.Prime 12497 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p1957355123 : Nat.Prime 1957355123 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (1103, 1), (12497, 1)]) (.cons p2 (.cons p71 (.cons p1103 (.cons p12497 .nil)))) (by decide +kernel)
private theorem row11059 : Covered 11059 11060 :=
  one (certified_pair (j:=11059) (d:=561) p1957354001 p1957355123 (by decide +kernel))
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p1386479 : Nat.Prime 1386479 :=
  certified_prime (a:=17) (f:=[(2, 1), (163, 1), (4253, 1)]) (.cons p2 (.cons p163 (.cons p4253 .nil))) (by decide +kernel)
private theorem p1957708349 : Nat.Prime 1957708349 :=
  certified_prime (a:=2) (f:=[(2, 2), (353, 1), (1386479, 1)]) (.cons p2 (.cons p353 (.cons p1386479 .nil))) (by decide +kernel)
private theorem p49939 : Nat.Prime 49939 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1957708679 : Nat.Prime 1957708679 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (1153, 1), (49939, 1)]) (.cons p2 (.cons p17 (.cons p1153 (.cons p49939 .nil)))) (by decide +kernel)
private theorem row11060 : Covered 11060 11061 :=
  one (certified_pair (j:=11060) (d:=165) p1957708349 p1957708679 (by decide +kernel))
private theorem p1958062177 : Nat.Prime 1958062177 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (17, 1), (19, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 (.cons p31 (.cons p97 .nil))))))) (by decide +kernel)
private theorem p1958062819 : Nat.Prime 1958062819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 2), (467, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p467 (.cons p1321 .nil))))) (by decide +kernel)
private theorem row11061 : Covered 11061 11062 :=
  one (certified_pair (j:=11061) (d:=321) p1958062177 p1958062819 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p1958416319 : Nat.Prime 1958416319 :=
  certified_prime (a:=13) (f:=[(2, 1), (499, 1), (587, 1), (3343, 1)]) (.cons p2 (.cons p499 (.cons p587 (.cons p3343 .nil)))) (by decide +kernel)
private theorem p3855151 : Nat.Prime 3855151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (13, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p659 .nil))))) (by decide +kernel)
private theorem p1958416709 : Nat.Prime 1958416709 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (3855151, 1)]) (.cons p2 (.cons p127 (.cons p3855151 .nil))) (by decide +kernel)
private theorem row11062 : Covered 11062 11063 :=
  one (certified_pair (j:=11062) (d:=195) p1958416319 p1958416709 (by decide +kernel))
private theorem p20521 : Nat.Prime 20521 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1958770493 : Nat.Prime 1958770493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (487, 1), (20521, 1)]) (.cons p2 (.cons p7 (.cons p487 (.cons p20521 .nil)))) (by decide +kernel)
private theorem p6857 : Nat.Prime 6857 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1)]) (.cons p2 (.cons p857 .nil)) (by decide +kernel)
private theorem p195877063 : Nat.Prime 195877063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (23, 2), (6857, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p6857 .nil)))) (by decide +kernel)
private theorem p1958770631 : Nat.Prime 1958770631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (195877063, 1)]) (.cons p2 (.cons p5 (.cons p195877063 .nil))) (by decide +kernel)
private theorem row11063 : Covered 11063 11064 :=
  one (certified_pair (j:=11063) (d:=69) p1958770493 p1958770631 (by decide +kernel))
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p326520767 : Nat.Prime 326520767 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (311, 1), (3671, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p311 (.cons p3671 .nil))))) (by decide +kernel)
private theorem p1959124603 : Nat.Prime 1959124603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (326520767, 1)]) (.cons p2 (.cons p3 (.cons p326520767 .nil))) (by decide +kernel)
private theorem p8233 : Nat.Prime 8233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1959124681 : Nat.Prime 1959124681 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (661, 1), (8233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p661 (.cons p8233 .nil))))) (by decide +kernel)
private theorem row11064 : Covered 11064 11065 :=
  one (certified_pair (j:=11064) (d:=39) p1959124603 p1959124681 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p1203611 : Nat.Prime 1203611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (3253, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p3253 .nil)))) (by decide +kernel)
private theorem p1959478709 : Nat.Prime 1959478709 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (1203611, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1203611 .nil)))) (by decide +kernel)
private theorem p8123 : Nat.Prime 8123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p131 .nil))) (by decide +kernel)
private theorem p1959478799 : Nat.Prime 1959478799 :=
  certified_prime (a:=11) (f:=[(2, 1), (103, 1), (1171, 1), (8123, 1)]) (.cons p2 (.cons p103 (.cons p1171 (.cons p8123 .nil)))) (by decide +kernel)
private theorem row11065 : Covered 11065 11066 :=
  one (certified_pair (j:=11065) (d:=45) p1959478709 p1959478799 (by decide +kernel))
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p979916429 : Nat.Prime 979916429 :=
  certified_prime (a:=2) (f:=[(2, 2), (269, 1), (431, 1), (2113, 1)]) (.cons p2 (.cons p269 (.cons p431 (.cons p2113 .nil)))) (by decide +kernel)
private theorem p1959832859 : Nat.Prime 1959832859 :=
  certified_prime (a:=2) (f:=[(2, 1), (979916429, 1)]) (.cons p2 (.cons p979916429 .nil)) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p726941 : Nat.Prime 726941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (1913, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p1959832937 : Nat.Prime 1959832937 :=
  certified_prime (a:=3) (f:=[(2, 3), (337, 1), (726941, 1)]) (.cons p2 (.cons p337 (.cons p726941 .nil))) (by decide +kernel)
private theorem row11066 : Covered 11066 11067 :=
  one (certified_pair (j:=11066) (d:=39) p1959832859 p1959832937 (by decide +kernel))
private theorem p1960186561 : Nat.Prime 1960186561 :=
  certified_prime (a:=23) (f:=[(2, 6), (3, 1), (5, 1), (29, 1), (181, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p181 (.cons p389 .nil)))))) (by decide +kernel)
private theorem p3889261 : Nat.Prime 3889261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p46671133 : Nat.Prime 46671133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3889261, 1)]) (.cons p2 (.cons p3 (.cons p3889261 .nil))) (by decide +kernel)
private theorem p1960187587 : Nat.Prime 1960187587 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (46671133, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p46671133 .nil)))) (by decide +kernel)
private theorem row11067 : Covered 11067 11068 :=
  one (certified_pair (j:=11067) (d:=513) p1960186561 p1960187587 (by decide +kernel))
private theorem p15881 : Nat.Prime 15881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p397 .nil))) (by decide +kernel)
private theorem p1960541213 : Nat.Prime 1960541213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4409, 1), (15881, 1)]) (.cons p2 (.cons p7 (.cons p4409 (.cons p15881 .nil)))) (by decide +kernel)
private theorem p194113 : Nat.Prime 194113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p39210827 : Nat.Prime 39210827 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (194113, 1)]) (.cons p2 (.cons p101 (.cons p194113 .nil))) (by decide +kernel)
private theorem p1960541351 : Nat.Prime 1960541351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (39210827, 1)]) (.cons p2 (.cons p5 (.cons p39210827 .nil))) (by decide +kernel)
private theorem row11068 : Covered 11068 11069 :=
  one (certified_pair (j:=11068) (d:=69) p1960541213 p1960541351 (by decide +kernel))
private theorem p12821 : Nat.Prime 12821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p641 .nil))) (by decide +kernel)
private theorem p245111879 : Nat.Prime 245111879 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (79, 1), (12821, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p12821 .nil)))) (by decide +kernel)
private theorem p1960895033 : Nat.Prime 1960895033 :=
  certified_prime (a:=3) (f:=[(2, 3), (245111879, 1)]) (.cons p2 (.cons p245111879 .nil)) (by decide +kernel)
private theorem p6325471 : Nat.Prime 6325471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (67, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p1049 .nil))))) (by decide +kernel)
private theorem p1960896011 : Nat.Prime 1960896011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (6325471, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p6325471 .nil)))) (by decide +kernel)
private theorem row11069 : Covered 11069 11070 :=
  one (certified_pair (j:=11069) (d:=489) p1960895033 p1960896011 (by decide +kernel))
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p586849 : Nat.Prime 586849 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (6113, 1)]) (.cons p2 (.cons p3 (.cons p6113 .nil))) (by decide +kernel)
private theorem p1961249359 : Nat.Prime 1961249359 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (557, 1), (586849, 1)]) (.cons p2 (.cons p3 (.cons p557 (.cons p586849 .nil)))) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p1297123 : Nat.Prime 1297123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (4079, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p4079 .nil)))) (by decide +kernel)
private theorem p7782739 : Nat.Prime 7782739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1297123, 1)]) (.cons p2 (.cons p3 (.cons p1297123 .nil))) (by decide +kernel)
private theorem p1961250229 : Nat.Prime 1961250229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (7782739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7782739 .nil)))) (by decide +kernel)
private theorem row11070 : Covered 11070 11071 :=
  one (certified_pair (j:=11070) (d:=435) p1961249359 p1961250229 (by decide +kernel))
private theorem p44501 : Nat.Prime 44501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p245200511 : Nat.Prime 245200511 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (29, 1), (44501, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p44501 .nil))))) (by decide +kernel)
private theorem p1961604089 : Nat.Prime 1961604089 :=
  certified_prime (a:=3) (f:=[(2, 3), (245200511, 1)]) (.cons p2 (.cons p245200511 .nil)) (by decide +kernel)
private theorem p12737689 : Nat.Prime 12737689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (269, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p1961604107 : Nat.Prime 1961604107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (12737689, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p12737689 .nil)))) (by decide +kernel)
private theorem row11071 : Covered 11071 11072 :=
  one (certified_pair (j:=11071) (d:=9) p1961604089 p1961604107 (by decide +kernel))
private theorem p29123 : Nat.Prime 29123 :=
  certified_prime (a:=2) (f:=[(2, 1), (14561, 1)]) (.cons p2 (.cons p14561 .nil)) (by decide +kernel)
private theorem p490489567 : Nat.Prime 490489567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (401, 1), (29123, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 (.cons p29123 .nil))))) (by decide +kernel)
private theorem p1961958269 : Nat.Prime 1961958269 :=
  certified_prime (a:=2) (f:=[(2, 2), (490489567, 1)]) (.cons p2 (.cons p490489567 .nil)) (by decide +kernel)
private theorem p1019729 : Nat.Prime 1019729 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p163 .nil)))) (by decide +kernel)
private theorem p980979299 : Nat.Prime 980979299 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (37, 1), (1019729, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p1019729 .nil)))) (by decide +kernel)
private theorem p1961958599 : Nat.Prime 1961958599 :=
  certified_prime (a:=17) (f:=[(2, 1), (980979299, 1)]) (.cons p2 (.cons p980979299 .nil)) (by decide +kernel)
private theorem row11072 : Covered 11072 11073 :=
  one (certified_pair (j:=11072) (d:=165) p1961958269 p1961958599 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p18731 : Nat.Prime 18731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p1873 .nil))) (by decide +kernel)
private theorem p37463 : Nat.Prime 37463 :=
  certified_prime (a:=5) (f:=[(2, 1), (18731, 1)]) (.cons p2 (.cons p18731 .nil)) (by decide +kernel)
private theorem p3371671 : Nat.Prime 3371671 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37463 .nil)))) (by decide +kernel)
private theorem p1962312523 : Nat.Prime 1962312523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (97, 1), (3371671, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p3371671 .nil)))) (by decide +kernel)
private theorem p1962313081 : Nat.Prime 1962313081 :=
  certified_prime (a:=62) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13, 2), (23, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p23 (.cons p601 .nil))))))) (by decide +kernel)
private theorem row11073 : Covered 11073 11074 :=
  one (certified_pair (j:=11073) (d:=279) p1962312523 p1962313081 (by decide +kernel))
private theorem p2630921 : Nat.Prime 2630921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (53, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 (.cons p73 .nil))))) (by decide +kernel)
private theorem p1962667067 : Nat.Prime 1962667067 :=
  certified_prime (a:=2) (f:=[(2, 1), (373, 1), (2630921, 1)]) (.cons p2 (.cons p373 (.cons p2630921 .nil))) (by decide +kernel)
private theorem p1962667337 : Nat.Prime 1962667337 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (149, 1), (8111, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p149 (.cons p8111 .nil))))) (by decide +kernel)
private theorem row11074 : Covered 11074 11075 :=
  one (certified_pair (j:=11074) (d:=135) p1962667067 p1962667337 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p13463 : Nat.Prime 13463 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (127, 1)]) (.cons p2 (.cons p53 (.cons p127 .nil))) (by decide +kernel)
private theorem p350039 : Nat.Prime 350039 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (13463, 1)]) (.cons p2 (.cons p13 (.cons p13463 .nil))) (by decide +kernel)
private theorem p700079 : Nat.Prime 700079 :=
  certified_prime (a:=7) (f:=[(2, 1), (350039, 1)]) (.cons p2 (.cons p350039 .nil)) (by decide +kernel)
private theorem p1963021517 : Nat.Prime 1963021517 :=
  certified_prime (a:=2) (f:=[(2, 2), (701, 1), (700079, 1)]) (.cons p2 (.cons p701 (.cons p700079 .nil))) (by decide +kernel)
private theorem p13219 : Nat.Prime 13219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p2203 .nil))) (by decide +kernel)
private theorem p7852087 : Nat.Prime 7852087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13219, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13219 .nil)))) (by decide +kernel)
private theorem p1963021751 : Nat.Prime 1963021751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (7852087, 1)]) (.cons p2 (.cons p5 (.cons p7852087 .nil))) (by decide +kernel)
private theorem row11075 : Covered 11075 11076 :=
  one (certified_pair (j:=11075) (d:=117) p1963021517 p1963021751 (by decide +kernel))
private theorem p745397 : Nat.Prime 745397 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1), (607, 1)]) (.cons p2 (.cons p307 (.cons p607 .nil))) (by decide +kernel)
private theorem p1963375699 : Nat.Prime 1963375699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (439, 1), (745397, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p745397 .nil)))) (by decide +kernel)
private theorem p32233 : Nat.Prime 32233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1963376497 : Nat.Prime 1963376497 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (47, 1), (32233, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p32233 .nil)))) (by decide +kernel)
private theorem row11076 : Covered 11076 11077 :=
  one (certified_pair (j:=11076) (d:=399) p1963375699 p1963376497 (by decide +kernel))
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p9811 : Nat.Prime 9811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p981865259 : Nat.Prime 981865259 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (4549, 1), (9811, 1)]) (.cons p2 (.cons p11 (.cons p4549 (.cons p9811 .nil)))) (by decide +kernel)
private theorem p1963730519 : Nat.Prime 1963730519 :=
  certified_prime (a:=7) (f:=[(2, 1), (981865259, 1)]) (.cons p2 (.cons p981865259 .nil)) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1963730669 : Nat.Prime 1963730669 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1), (571, 1), (1723, 1)]) (.cons p2 (.cons p499 (.cons p571 (.cons p1723 .nil)))) (by decide +kernel)
private theorem row11077 : Covered 11077 11078 :=
  one (certified_pair (j:=11077) (d:=75) p1963730519 p1963730669 (by decide +kernel))
private theorem p22961 : Nat.Prime 22961 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4178903 : Nat.Prime 4178903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (22961, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p22961 .nil)))) (by decide +kernel)
private theorem p1964084411 : Nat.Prime 1964084411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (4178903, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p4178903 .nil)))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p281549 : Nat.Prime 281549 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (1193, 1)]) (.cons p2 (.cons p59 (.cons p1193 .nil))) (by decide +kernel)
private theorem p245510729 : Nat.Prime 245510729 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (281549, 1)]) (.cons p2 (.cons p109 (.cons p281549 .nil))) (by decide +kernel)
private theorem p1964085833 : Nat.Prime 1964085833 :=
  certified_prime (a:=3) (f:=[(2, 3), (245510729, 1)]) (.cons p2 (.cons p245510729 .nil)) (by decide +kernel)
private theorem row11078 : Covered 11078 11079 :=
  one (certified_pair (j:=11078) (d:=711) p1964084411 p1964085833 (by decide +kernel))
private theorem p1964439151 : Nat.Prime 1964439151 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (37, 1), (41, 1), (89, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p41 (.cons p89 (.cons p97 .nil))))))) (by decide +kernel)
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p1964440213 : Nat.Prime 1964440213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (71, 1), (14321, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p71 (.cons p14321 .nil)))))) (by decide +kernel)
private theorem row11079 : Covered 11079 11080 :=
  one (certified_pair (j:=11079) (d:=531) p1964439151 p1964440213 (by decide +kernel))
private theorem p98239703 : Nat.Prime 98239703 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (17, 1), (193, 1), (1361, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p193 (.cons p1361 .nil))))) (by decide +kernel)
private theorem p1964794061 : Nat.Prime 1964794061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (98239703, 1)]) (.cons p2 (.cons p5 (.cons p98239703 .nil))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p1964794487 : Nat.Prime 1964794487 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (47, 1), (443, 1), (1627, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p443 (.cons p1627 .nil))))) (by decide +kernel)
private theorem row11080 : Covered 11080 11081 :=
  one (certified_pair (j:=11080) (d:=213) p1964794061 p1964794487 (by decide +kernel))
private theorem p8101 : Nat.Prime 8101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p243031 : Nat.Prime 243031 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (5, 1), (8101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8101 .nil)))) (by decide +kernel)
private theorem p1965148667 : Nat.Prime 1965148667 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (311, 1), (243031, 1)]) (.cons p2 (.cons p13 (.cons p311 (.cons p243031 .nil)))) (by decide +kernel)
private theorem p9803 : Nat.Prime 9803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (29, 1)]) (.cons p2 (.cons p13 (.cons p29 .nil))) (by decide +kernel)
private theorem p3666323 : Nat.Prime 3666323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (9803, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p9803 .nil)))) (by decide +kernel)
private theorem p1965149129 : Nat.Prime 1965149129 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (3666323, 1)]) (.cons p2 (.cons p67 (.cons p3666323 .nil))) (by decide +kernel)
private theorem row11081 : Covered 11081 11082 :=
  one (certified_pair (j:=11081) (d:=231) p1965148667 p1965149129 (by decide +kernel))
private theorem p74383 : Nat.Prime 74383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p297533 : Nat.Prime 297533 :=
  certified_prime (a:=2) (f:=[(2, 2), (74383, 1)]) (.cons p2 (.cons p74383 .nil)) (by decide +kernel)
private theorem p1965502999 : Nat.Prime 1965502999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (367, 1), (297533, 1)]) (.cons p2 (.cons p3 (.cons p367 (.cons p297533 .nil)))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p7577 : Nat.Prime 7577 :=
  certified_prime (a:=3) (f:=[(2, 3), (947, 1)]) (.cons p2 (.cons p947 .nil)) (by decide +kernel)
private theorem p21617 : Nat.Prime 21617 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (193, 1)]) (.cons p2 (.cons p7 (.cons p193 .nil))) (by decide +kernel)
private theorem p1965504109 : Nat.Prime 1965504109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7577, 1), (21617, 1)]) (.cons p2 (.cons p3 (.cons p7577 (.cons p21617 .nil)))) (by decide +kernel)
private theorem row11082 : Covered 11082 11083 :=
  one (certified_pair (j:=11082) (d:=555) p1965502999 p1965504109 (by decide +kernel))
private theorem p14821 : Nat.Prime 14821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p49146437 : Nat.Prime 49146437 :=
  certified_prime (a:=2) (f:=[(2, 2), (829, 1), (14821, 1)]) (.cons p2 (.cons p829 (.cons p14821 .nil))) (by decide +kernel)
private theorem p982928741 : Nat.Prime 982928741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (49146437, 1)]) (.cons p2 (.cons p5 (.cons p49146437 .nil))) (by decide +kernel)
private theorem p1965857483 : Nat.Prime 1965857483 :=
  certified_prime (a:=2) (f:=[(2, 1), (982928741, 1)]) (.cons p2 (.cons p982928741 .nil)) (by decide +kernel)
private theorem p280837 : Nat.Prime 280837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p269 .nil)))) (by decide +kernel)
private theorem p1965859001 : Nat.Prime 1965859001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (7, 1), (280837, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p280837 .nil)))) (by decide +kernel)
private theorem row11083 : Covered 11083 11084 :=
  one (certified_pair (j:=11083) (d:=759) p1965857483 p1965859001 (by decide +kernel))
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p437909 : Nat.Prime 437909 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (1319, 1)]) (.cons p2 (.cons p83 (.cons p1319 .nil))) (by decide +kernel)
private theorem p1966211411 : Nat.Prime 1966211411 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (449, 1), (437909, 1)]) (.cons p2 (.cons p5 (.cons p449 (.cons p437909 .nil)))) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p10453 : Nat.Prime 10453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p41813 : Nat.Prime 41813 :=
  certified_prime (a:=2) (f:=[(2, 2), (10453, 1)]) (.cons p2 (.cons p10453 .nil)) (by decide +kernel)
private theorem p1966214513 : Nat.Prime 1966214513 :=
  certified_prime (a:=3) (f:=[(2, 4), (2939, 1), (41813, 1)]) (.cons p2 (.cons p2939 (.cons p41813 .nil))) (by decide +kernel)
private theorem row11084 : Covered 11084 11085 :=
  one (certified_pair (j:=11084) (d:=1551) p1966211411 p1966214513 (by decide +kernel))
private theorem p100417 : Nat.Prime 100417 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p1966566529 : Nat.Prime 1966566529 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 2), (17, 1), (100417, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p100417 .nil)))) (by decide +kernel)
private theorem p1966568899 : Nat.Prime 1966568899 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (709, 1), (66041, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p709 (.cons p66041 .nil))))) (by decide +kernel)
private theorem row11085 : Covered 11085 11086 :=
  one (certified_pair (j:=11085) (d:=1185) p1966566529 p1966568899 (by decide +kernel))
private theorem p145289 : Nat.Prime 145289 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p1966922483 : Nat.Prime 1966922483 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (967, 1), (145289, 1)]) (.cons p2 (.cons p7 (.cons p967 (.cons p145289 .nil)))) (by decide +kernel)
private theorem p39163 : Nat.Prime 39163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1966922513 : Nat.Prime 1966922513 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (73, 1), (39163, 1)]) (.cons p2 (.cons p43 (.cons p73 (.cons p39163 .nil)))) (by decide +kernel)
private theorem row11086 : Covered 11086 11087 :=
  one (certified_pair (j:=11086) (d:=15) p1966922483 p1966922513 (by decide +kernel))
private theorem p26449 : Nat.Prime 26449 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1967276621 : Nat.Prime 1967276621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3719, 1), (26449, 1)]) (.cons p2 (.cons p5 (.cons p3719 (.cons p26449 .nil)))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p7745189 : Nat.Prime 7745189 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (103, 1), (1709, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p1709 .nil)))) (by decide +kernel)
private theorem p1967278007 : Nat.Prime 1967278007 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (7745189, 1)]) (.cons p2 (.cons p127 (.cons p7745189 .nil))) (by decide +kernel)
private theorem row11087 : Covered 11087 11088 :=
  one (certified_pair (j:=11087) (d:=693) p1967276621 p1967278007 (by decide +kernel))
private theorem p21862573 : Nat.Prime 21862573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (827, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p827 (.cons p2203 .nil)))) (by decide +kernel)
private theorem p1967631571 : Nat.Prime 1967631571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (21862573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21862573 .nil)))) (by decide +kernel)
private theorem p97369 : Nat.Prime 97369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (4057, 1)]) (.cons p2 (.cons p3 (.cons p4057 .nil))) (by decide +kernel)
private theorem p1967632753 : Nat.Prime 1967632753 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (421, 1), (97369, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p97369 .nil)))) (by decide +kernel)
private theorem row11088 : Covered 11088 11089 :=
  one (certified_pair (j:=11088) (d:=591) p1967631571 p1967632753 (by decide +kernel))
private theorem p115873 : Nat.Prime 115873 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1967987033 : Nat.Prime 1967987033 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (193, 1), (115873, 1)]) (.cons p2 (.cons p11 (.cons p193 (.cons p115873 .nil)))) (by decide +kernel)
private theorem p39359741 : Nat.Prime 39359741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (40163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p40163 .nil)))) (by decide +kernel)
private theorem p1967987051 : Nat.Prime 1967987051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (39359741, 1)]) (.cons p2 (.cons p5 (.cons p39359741 .nil))) (by decide +kernel)
private theorem row11089 : Covered 11089 11090 :=
  one (certified_pair (j:=11089) (d:=9) p1967987033 p1967987051 (by decide +kernel))
private theorem p9787 : Nat.Prime 9787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p100559 : Nat.Prime 100559 :=
  certified_prime (a:=7) (f:=[(2, 1), (137, 1), (367, 1)]) (.cons p2 (.cons p137 (.cons p367 .nil))) (by decide +kernel)
private theorem p1968341867 : Nat.Prime 1968341867 :=
  certified_prime (a:=2) (f:=[(2, 1), (9787, 1), (100559, 1)]) (.cons p2 (.cons p9787 (.cons p100559 .nil))) (by decide +kernel)
private theorem p65699 : Nat.Prime 65699 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (307, 1)]) (.cons p2 (.cons p107 (.cons p307 .nil))) (by decide +kernel)
private theorem p1968342041 : Nat.Prime 1968342041 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (107, 1), (65699, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 (.cons p65699 .nil))))) (by decide +kernel)
private theorem row11090 : Covered 11090 11091 :=
  one (certified_pair (j:=11090) (d:=87) p1968341867 p1968342041 (by decide +kernel))
private theorem p68903 : Nat.Prime 68903 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (733, 1)]) (.cons p2 (.cons p47 (.cons p733 .nil))) (by decide +kernel)
private theorem p1968696517 : Nat.Prime 1968696517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2381, 1), (68903, 1)]) (.cons p2 (.cons p3 (.cons p2381 (.cons p68903 .nil)))) (by decide +kernel)
private theorem p1968697279 : Nat.Prime 1968697279 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 3), (3719, 1), (9803, 1)]) (.cons p2 (.cons p3 (.cons p3719 (.cons p9803 .nil)))) (by decide +kernel)
private theorem row11091 : Covered 11091 11092 :=
  one (certified_pair (j:=11091) (d:=381) p1968696517 p1968697279 (by decide +kernel))
private theorem p14478313 : Nat.Prime 14478313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (163, 1), (3701, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p3701 .nil)))) (by decide +kernel)
private theorem p1969050569 : Nat.Prime 1969050569 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (14478313, 1)]) (.cons p2 (.cons p17 (.cons p14478313 .nil))) (by decide +kernel)
private theorem p21523 : Nat.Prime 21523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p211 .nil)))) (by decide +kernel)
private theorem p1969053179 : Nat.Prime 1969053179 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (307, 1), (21523, 1)]) (.cons p2 (.cons p149 (.cons p307 (.cons p21523 .nil)))) (by decide +kernel)
private theorem row11092 : Covered 11092 11093 :=
  one (certified_pair (j:=11092) (d:=1305) p1969050569 p1969053179 (by decide +kernel))
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p752831 : Nat.Prime 752831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (5791, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p5791 .nil)))) (by decide +kernel)
private theorem p4516987 : Nat.Prime 4516987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (752831, 1)]) (.cons p2 (.cons p3 (.cons p752831 .nil))) (by decide +kernel)
private theorem p1969406333 : Nat.Prime 1969406333 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (4516987, 1)]) (.cons p2 (.cons p109 (.cons p4516987 .nil))) (by decide +kernel)
private theorem p107033 : Nat.Prime 107033 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (787, 1)]) (.cons p2 (.cons p17 (.cons p787 .nil))) (by decide +kernel)
private theorem p8562641 : Nat.Prime 8562641 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 1), (107033, 1)]) (.cons p2 (.cons p5 (.cons p107033 .nil))) (by decide +kernel)
private theorem p1969407431 : Nat.Prime 1969407431 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (23, 1), (8562641, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p8562641 .nil)))) (by decide +kernel)
private theorem row11093 : Covered 11093 11094 :=
  one (certified_pair (j:=11093) (d:=549) p1969406333 p1969407431 (by decide +kernel))
private theorem p1969761853 : Nat.Prime 1969761853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (751, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p751 (.cons p1777 .nil))))) (by decide +kernel)
private theorem p12277 : Nat.Prime 12277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p49109 : Nat.Prime 49109 :=
  certified_prime (a:=2) (f:=[(2, 2), (12277, 1)]) (.cons p2 (.cons p12277 .nil)) (by decide +kernel)
private theorem p1969761991 : Nat.Prime 1969761991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (191, 1), (49109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p191 (.cons p49109 .nil)))))) (by decide +kernel)
private theorem row11094 : Covered 11094 11095 :=
  one (certified_pair (j:=11094) (d:=69) p1969761853 p1969761991 (by decide +kernel))
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2345377 : Nat.Prime 2345377 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (11, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2221 .nil)))) (by decide +kernel)
private theorem p197011669 : Nat.Prime 197011669 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (2345377, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2345377 .nil)))) (by decide +kernel)
private theorem p1970116691 : Nat.Prime 1970116691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (197011669, 1)]) (.cons p2 (.cons p5 (.cons p197011669 .nil))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p1970117297 : Nat.Prime 1970117297 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (331, 1), (2797, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p331 (.cons p2797 .nil))))) (by decide +kernel)
private theorem row11095 : Covered 11095 11096 :=
  one (certified_pair (j:=11095) (d:=303) p1970116691 p1970117297 (by decide +kernel))
private theorem p11093 : Nat.Prime 11093 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (59, 1)]) (.cons p2 (.cons p47 (.cons p59 .nil))) (by decide +kernel)
private theorem p1970471777 : Nat.Prime 1970471777 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (13, 1), (61, 1), (11093, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p61 (.cons p11093 .nil))))) (by decide +kernel)
private theorem p508903 : Nat.Prime 508903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p953 .nil)))) (by decide +kernel)
private theorem p985236209 : Nat.Prime 985236209 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (508903, 1)]) (.cons p2 (.cons p11 (.cons p508903 .nil))) (by decide +kernel)
private theorem p1970472419 : Nat.Prime 1970472419 :=
  certified_prime (a:=2) (f:=[(2, 1), (985236209, 1)]) (.cons p2 (.cons p985236209 .nil)) (by decide +kernel)
private theorem row11096 : Covered 11096 11097 :=
  one (certified_pair (j:=11096) (d:=321) p1970471777 p1970472419 (by decide +kernel))
private theorem p1970826919 : Nat.Prime 1970826919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (1483, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1483 (.cons p3631 .nil))))) (by decide +kernel)
private theorem p9649 : Nat.Prime 9649 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p17021 : Nat.Prime 17021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1970827549 : Nat.Prime 1970827549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (9649, 1), (17021, 1)]) (.cons p2 (.cons p3 (.cons p9649 (.cons p17021 .nil)))) (by decide +kernel)
private theorem row11097 : Covered 11097 11098 :=
  one (certified_pair (j:=11097) (d:=315) p1970826919 p1970827549 (by decide +kernel))
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p1971181451 : Nat.Prime 1971181451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (17, 1), (61, 1), (5431, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p61 (.cons p5431 .nil)))))) (by decide +kernel)
private theorem p135607 : Nat.Prime 135607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p233 .nil)))) (by decide +kernel)
private theorem p1971183353 : Nat.Prime 1971183353 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (79, 1), (135607, 1)]) (.cons p2 (.cons p23 (.cons p79 (.cons p135607 .nil)))) (by decide +kernel)
private theorem row11098 : Covered 11098 11099 :=
  one (certified_pair (j:=11098) (d:=951) p1971181451 p1971183353 (by decide +kernel))
private theorem p1971536381 : Nat.Prime 1971536381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (191, 1), (46919, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p191 (.cons p46919 .nil))))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p89615401 : Nat.Prime 89615401 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (19, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p1123 .nil)))))) (by decide +kernel)
private theorem p1971538823 : Nat.Prime 1971538823 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (89615401, 1)]) (.cons p2 (.cons p11 (.cons p89615401 .nil))) (by decide +kernel)
private theorem row11099 : Covered 11099 11100 :=
  one (certified_pair (j:=11099) (d:=1221) p1971536381 p1971538823 (by decide +kernel))
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1971892711 : Nat.Prime 1971892711 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (5, 1), (43, 1), (61, 1), (8353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p61 (.cons p8353 .nil)))))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p1971892957 : Nat.Prime 1971892957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 2), (647, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p647 (.cons p2099 .nil))))) (by decide +kernel)
private theorem row11100 : Covered 11100 11101 :=
  one (certified_pair (j:=11100) (d:=123) p1971892711 p1971892957 (by decide +kernel))
private theorem p2063021 : Nat.Prime 2063021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p61 (.cons p89 .nil))))) (by decide +kernel)
private theorem p1972248077 : Nat.Prime 1972248077 :=
  certified_prime (a:=2) (f:=[(2, 2), (239, 1), (2063021, 1)]) (.cons p2 (.cons p239 (.cons p2063021 .nil))) (by decide +kernel)
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p67349 : Nat.Prime 67349 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (149, 1)]) (.cons p2 (.cons p113 (.cons p149 .nil))) (by decide +kernel)
private theorem p986124059 : Nat.Prime 986124059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7321, 1), (67349, 1)]) (.cons p2 (.cons p7321 (.cons p67349 .nil))) (by decide +kernel)
private theorem p1972248119 : Nat.Prime 1972248119 :=
  certified_prime (a:=7) (f:=[(2, 1), (986124059, 1)]) (.cons p2 (.cons p986124059 .nil)) (by decide +kernel)
private theorem row11101 : Covered 11101 11102 :=
  one (certified_pair (j:=11101) (d:=21) p1972248077 p1972248119 (by decide +kernel))
private theorem p40763 : Nat.Prime 40763 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (229, 1)]) (.cons p2 (.cons p89 (.cons p229 .nil))) (by decide +kernel)
private theorem p1972603097 : Nat.Prime 1972603097 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (263, 1), (40763, 1)]) (.cons p2 (.cons p23 (.cons p263 (.cons p40763 .nil)))) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p445283 : Nat.Prime 445283 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (3323, 1)]) (.cons p2 (.cons p67 (.cons p3323 .nil))) (by decide +kernel)
private theorem p1972603691 : Nat.Prime 1972603691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (443, 1), (445283, 1)]) (.cons p2 (.cons p5 (.cons p443 (.cons p445283 .nil)))) (by decide +kernel)
private theorem row11102 : Covered 11102 11103 :=
  one (certified_pair (j:=11102) (d:=297) p1972603097 p1972603691 (by decide +kernel))
private theorem p3694679 : Nat.Prime 3694679 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 2), (17, 1), (643, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p643 .nil)))) (by decide +kernel)
private theorem p1972958587 : Nat.Prime 1972958587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (3694679, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p3694679 .nil)))) (by decide +kernel)
private theorem p1972958857 : Nat.Prime 1972958857 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (29, 1), (47, 1), (5483, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p47 (.cons p5483 .nil)))))) (by decide +kernel)
private theorem row11103 : Covered 11103 11104 :=
  one (certified_pair (j:=11103) (d:=135) p1972958587 p1972958857 (by decide +kernel))
private theorem p1622791 : Nat.Prime 1622791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p1973313857 : Nat.Prime 1973313857 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1), (1622791, 1)]) (.cons p2 (.cons p19 (.cons p1622791 .nil))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p986657153 : Nat.Prime 986657153 :=
  certified_prime (a:=3) (f:=[(2, 7), (13, 2), (17, 1), (2683, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p2683 .nil)))) (by decide +kernel)
private theorem p1973314307 : Nat.Prime 1973314307 :=
  certified_prime (a:=2) (f:=[(2, 1), (986657153, 1)]) (.cons p2 (.cons p986657153 .nil)) (by decide +kernel)
private theorem row11104 : Covered 11104 11105 :=
  one (certified_pair (j:=11104) (d:=225) p1973313857 p1973314307 (by decide +kernel))
private theorem p6569 : Nat.Prime 6569 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1)]) (.cons p2 (.cons p821 .nil)) (by decide +kernel)
private theorem p1973669189 : Nat.Prime 1973669189 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (2423, 1), (6569, 1)]) (.cons p2 (.cons p31 (.cons p2423 (.cons p6569 .nil)))) (by decide +kernel)
private theorem p24469 : Nat.Prime 24469 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p2039 .nil))) (by decide +kernel)
private theorem p9053531 : Nat.Prime 9053531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (24469, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p24469 .nil)))) (by decide +kernel)
private theorem p1973669759 : Nat.Prime 1973669759 :=
  certified_prime (a:=29) (f:=[(2, 1), (109, 1), (9053531, 1)]) (.cons p2 (.cons p109 (.cons p9053531 .nil))) (by decide +kernel)
private theorem row11105 : Covered 11105 11106 :=
  one (certified_pair (j:=11105) (d:=285) p1973669189 p1973669759 (by decide +kernel))
private theorem p4218001 : Nat.Prime 4218001 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 3), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p1974024469 : Nat.Prime 1974024469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (4218001, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4218001 .nil)))) (by decide +kernel)
private theorem p3615431 : Nat.Prime 3615431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (29, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p29 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p1974025327 : Nat.Prime 1974025327 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (3615431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p3615431 .nil))))) (by decide +kernel)
private theorem row11106 : Covered 11106 11107 :=
  one (certified_pair (j:=11106) (d:=429) p1974024469 p1974025327 (by decide +kernel))
private theorem p7309 : Nat.Prime 7309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1974380171 : Nat.Prime 1974380171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (227, 1), (7309, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p227 (.cons p7309 .nil)))))) (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p10730329 : Nat.Prime 10730329 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (23, 1), (2777, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p2777 .nil))))) (by decide +kernel)
private theorem p1974380537 : Nat.Prime 1974380537 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (10730329, 1)]) (.cons p2 (.cons p23 (.cons p10730329 .nil))) (by decide +kernel)
private theorem row11107 : Covered 11107 11108 :=
  one (certified_pair (j:=11107) (d:=183) p1974380171 p1974380537 (by decide +kernel))
private theorem p2170039 : Nat.Prime 2170039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (43, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p647 .nil))))) (by decide +kernel)
private theorem p1974735491 : Nat.Prime 1974735491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (2170039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p2170039 .nil))))) (by decide +kernel)
private theorem p21577 : Nat.Prime 21577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p215771 : Nat.Prime 215771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (21577, 1)]) (.cons p2 (.cons p5 (.cons p21577 .nil))) (by decide +kernel)
private theorem p1974736193 : Nat.Prime 1974736193 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (13, 1), (215771, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p215771 .nil)))) (by decide +kernel)
private theorem row11108 : Covered 11108 11109 :=
  one (certified_pair (j:=11108) (d:=351) p1974735491 p1974736193 (by decide +kernel))
private theorem p1975089871 : Nat.Prime 1975089871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (1087, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1087 (.cons p1553 .nil)))))) (by decide +kernel)
private theorem p92623 : Nat.Prime 92623 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (43, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p359 .nil)))) (by decide +kernel)
private theorem p1975092853 : Nat.Prime 1975092853 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (1777, 1), (92623, 1)]) (.cons p2 (.cons p3 (.cons p1777 (.cons p92623 .nil)))) (by decide +kernel)
private theorem row11109 : Covered 11109 11110 :=
  one (certified_pair (j:=11109) (d:=1491) p1975089871 p1975092853 (by decide +kernel))
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p1975446749 : Nat.Prime 1975446749 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (41, 1), (719, 1), (1523, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p719 (.cons p1523 .nil))))) (by decide +kernel)
private theorem p7589 : Nat.Prime 7589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p89793049 : Nat.Prime 89793049 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (17, 1), (29, 1), (7589, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p7589 .nil))))) (by decide +kernel)
private theorem p1975447079 : Nat.Prime 1975447079 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (89793049, 1)]) (.cons p2 (.cons p11 (.cons p89793049 .nil))) (by decide +kernel)
private theorem row11110 : Covered 11110 11111 :=
  one (certified_pair (j:=11110) (d:=165) p1975446749 p1975447079 (by decide +kernel))
private theorem p987901151 : Nat.Prime 987901151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (41, 1), (223, 1), (2161, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p223 (.cons p2161 .nil))))) (by decide +kernel)
private theorem p1975802303 : Nat.Prime 1975802303 :=
  certified_prime (a:=5) (f:=[(2, 1), (987901151, 1)]) (.cons p2 (.cons p987901151 .nil)) (by decide +kernel)
private theorem p1465729 : Nat.Prime 1465729 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (11, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p347 .nil)))) (by decide +kernel)
private theorem p1975802693 : Nat.Prime 1975802693 :=
  certified_prime (a:=2) (f:=[(2, 2), (337, 1), (1465729, 1)]) (.cons p2 (.cons p337 (.cons p1465729 .nil))) (by decide +kernel)
private theorem row11111 : Covered 11111 11112 :=
  one (certified_pair (j:=11111) (d:=195) p1975802303 p1975802693 (by decide +kernel))
private theorem p65871937 : Nat.Prime 65871937 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (13, 1), (19, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p463 .nil))))) (by decide +kernel)
private theorem p1976158111 : Nat.Prime 1976158111 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (65871937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p65871937 .nil)))) (by decide +kernel)
private theorem p1976158117 : Nat.Prime 1976158117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 2), (239, 2)]) (.cons p2 (.cons p3 (.cons p31 (.cons p239 .nil)))) (by decide +kernel)
private theorem row11112 : Covered 11112 11113 :=
  one (certified_pair (j:=11112) (d:=3) p1976158111 p1976158117 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p1976513657 : Nat.Prime 1976513657 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (37, 1), (229, 1), (2243, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p229 (.cons p2243 .nil))))) (by decide +kernel)
private theorem p14653 : Nat.Prime 14653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p988256933 : Nat.Prime 988256933 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1297, 1), (14653, 1)]) (.cons p2 (.cons p13 (.cons p1297 (.cons p14653 .nil)))) (by decide +kernel)
private theorem p1976513867 : Nat.Prime 1976513867 :=
  certified_prime (a:=2) (f:=[(2, 1), (988256933, 1)]) (.cons p2 (.cons p988256933 .nil)) (by decide +kernel)
private theorem row11113 : Covered 11113 11114 :=
  one (certified_pair (j:=11113) (d:=105) p1976513657 p1976513867 (by decide +kernel))
private theorem p180701 : Nat.Prime 180701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p139 .nil)))) (by decide +kernel)
private theorem p1976868941 : Nat.Prime 1976868941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (547, 1), (180701, 1)]) (.cons p2 (.cons p5 (.cons p547 (.cons p180701 .nil)))) (by decide +kernel)
private theorem p23327 : Nat.Prime 23327 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (109, 1)]) (.cons p2 (.cons p107 (.cons p109 .nil))) (by decide +kernel)
private theorem p42373 : Nat.Prime 42373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1976869943 : Nat.Prime 1976869943 :=
  certified_prime (a:=5) (f:=[(2, 1), (23327, 1), (42373, 1)]) (.cons p2 (.cons p23327 (.cons p42373 .nil))) (by decide +kernel)
private theorem row11114 : Covered 11114 11115 :=
  one (certified_pair (j:=11114) (d:=501) p1976868941 p1976869943 (by decide +kernel))
private theorem p1977225067 : Nat.Prime 1977225067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (443, 1), (27551, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p27551 .nil)))) (by decide +kernel)
private theorem p445321 : Nat.Prime 445321 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (1237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1237 .nil)))) (by decide +kernel)
private theorem p1977225241 : Nat.Prime 1977225241 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (445321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p445321 .nil))))) (by decide +kernel)
private theorem row11115 : Covered 11115 11116 :=
  one (certified_pair (j:=11115) (d:=87) p1977225067 p1977225241 (by decide +kernel))
private theorem p89890039 : Nat.Prime 89890039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1), (47, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p47 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p1977580859 : Nat.Prime 1977580859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (89890039, 1)]) (.cons p2 (.cons p11 (.cons p89890039 .nil))) (by decide +kernel)
private theorem p8209 : Nat.Prime 8209 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p30113 : Nat.Prime 30113 :=
  certified_prime (a:=3) (f:=[(2, 5), (941, 1)]) (.cons p2 (.cons p941 .nil)) (by decide +kernel)
private theorem p1977580937 : Nat.Prime 1977580937 :=
  certified_prime (a:=3) (f:=[(2, 3), (8209, 1), (30113, 1)]) (.cons p2 (.cons p8209 (.cons p30113 .nil))) (by decide +kernel)
private theorem row11116 : Covered 11116 11117 :=
  one (certified_pair (j:=11116) (d:=39) p1977580859 p1977580937 (by decide +kernel))
private theorem p30905257 : Nat.Prime 30905257 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1031, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p1031 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p1977936449 : Nat.Prime 1977936449 :=
  certified_prime (a:=3) (f:=[(2, 6), (30905257, 1)]) (.cons p2 (.cons p30905257 .nil)) (by decide +kernel)
private theorem p1977936899 : Nat.Prime 1977936899 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (37, 1), (73, 1), (2753, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p37 (.cons p73 (.cons p2753 .nil)))))) (by decide +kernel)
private theorem row11117 : Covered 11117 11118 :=
  one (certified_pair (j:=11117) (d:=225) p1977936449 p1977936899 (by decide +kernel))
private theorem p63419 : Nat.Prime 63419 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (857, 1)]) (.cons p2 (.cons p37 (.cons p857 .nil))) (by decide +kernel)
private theorem p1978292287 : Nat.Prime 1978292287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1733, 1), (63419, 1)]) (.cons p2 (.cons p3 (.cons p1733 (.cons p63419 .nil)))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p1978292677 : Nat.Prime 1978292677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (151, 1), (457, 1), (2389, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p457 (.cons p2389 .nil))))) (by decide +kernel)
private theorem row11118 : Covered 11118 11119 :=
  one (certified_pair (j:=11118) (d:=195) p1978292287 p1978292677 (by decide +kernel))
private theorem p35201 : Nat.Prime 35201 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p1978648211 : Nat.Prime 1978648211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (73, 1), (35201, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p73 (.cons p35201 .nil)))))) (by decide +kernel)
private theorem p818977 : Nat.Prime 818977 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p449 .nil)))) (by decide +kernel)
private theorem p1978648433 : Nat.Prime 1978648433 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1), (818977, 1)]) (.cons p2 (.cons p151 (.cons p818977 .nil))) (by decide +kernel)
private theorem row11119 : Covered 11119 11120 :=
  one (certified_pair (j:=11119) (d:=111) p1978648211 p1978648433 (by decide +kernel))
private theorem p838561 : Nat.Prime 838561 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p98950199 : Nat.Prime 98950199 :=
  certified_prime (a:=19) (f:=[(2, 1), (59, 1), (838561, 1)]) (.cons p2 (.cons p59 (.cons p838561 .nil))) (by decide +kernel)
private theorem p1979003981 : Nat.Prime 1979003981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (98950199, 1)]) (.cons p2 (.cons p5 (.cons p98950199 .nil))) (by decide +kernel)
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1979004407 : Nat.Prime 1979004407 :=
  certified_prime (a:=5) (f:=[(2, 1), (181, 1), (1283, 1), (4261, 1)]) (.cons p2 (.cons p181 (.cons p1283 (.cons p4261 .nil)))) (by decide +kernel)
private theorem row11120 : Covered 11120 11121 :=
  one (certified_pair (j:=11120) (d:=213) p1979003981 p1979004407 (by decide +kernel))
private theorem p299903 : Nat.Prime 299903 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (1327, 1)]) (.cons p2 (.cons p113 (.cons p1327 .nil))) (by decide +kernel)
private theorem p14995151 : Nat.Prime 14995151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (299903, 1)]) (.cons p2 (.cons p5 (.cons p299903 .nil))) (by decide +kernel)
private theorem p1979359933 : Nat.Prime 1979359933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (14995151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p14995151 .nil)))) (by decide +kernel)
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1979360263 : Nat.Prime 1979360263 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (11, 1), (43, 1), (83, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p83 (.cons p2801 .nil)))))) (by decide +kernel)
private theorem row11121 : Covered 11121 11122 :=
  one (certified_pair (j:=11121) (d:=165) p1979359933 p1979360263 (by decide +kernel))
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p30933059 : Nat.Prime 30933059 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (107, 1), (11119, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p11119 .nil)))) (by decide +kernel)
private theorem p989857889 : Nat.Prime 989857889 :=
  certified_prime (a:=3) (f:=[(2, 5), (30933059, 1)]) (.cons p2 (.cons p30933059 .nil)) (by decide +kernel)
private theorem p1979715779 : Nat.Prime 1979715779 :=
  certified_prime (a:=2) (f:=[(2, 1), (989857889, 1)]) (.cons p2 (.cons p989857889 .nil)) (by decide +kernel)
private theorem p39607 : Nat.Prime 39607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1979716289 : Nat.Prime 1979716289 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (71, 1), (39607, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p39607 .nil)))) (by decide +kernel)
private theorem row11122 : Covered 11122 11123 :=
  one (certified_pair (j:=11122) (d:=255) p1979715779 p1979716289 (by decide +kernel))
private theorem p9679 : Nat.Prime 9679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p1613 .nil))) (by decide +kernel)
private theorem p1980071747 : Nat.Prime 1980071747 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1), (439, 1), (9679, 1)]) (.cons p2 (.cons p233 (.cons p439 (.cons p9679 .nil)))) (by decide +kernel)
private theorem p719503 : Nat.Prime 719503 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (37, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p463 .nil))))) (by decide +kernel)
private theorem p1980072257 : Nat.Prime 1980072257 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1), (719503, 1)]) (.cons p2 (.cons p43 (.cons p719503 .nil))) (by decide +kernel)
private theorem row11123 : Covered 11123 11124 :=
  one (certified_pair (j:=11123) (d:=255) p1980071747 p1980072257 (by decide +kernel))
private theorem p15661 : Nat.Prime 15661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p1980427417 : Nat.Prime 1980427417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (479, 1), (15661, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p479 (.cons p15661 .nil))))) (by decide +kernel)
private theorem p13297 : Nat.Prime 13297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p1980428587 : Nat.Prime 1980428587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (241, 1), (13297, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p241 (.cons p13297 .nil))))) (by decide +kernel)
private theorem row11124 : Covered 11124 11125 :=
  one (certified_pair (j:=11124) (d:=585) p1980427417 p1980428587 (by decide +kernel))
private theorem p1980783461 : Nat.Prime 1980783461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (61, 1), (73, 1), (967, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p61 (.cons p73 (.cons p967 .nil)))))) (by decide +kernel)
private theorem p5724811 : Nat.Prime 5724811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (13, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p1980784607 : Nat.Prime 1980784607 :=
  certified_prime (a:=5) (f:=[(2, 1), (173, 1), (5724811, 1)]) (.cons p2 (.cons p173 (.cons p5724811 .nil))) (by decide +kernel)
private theorem row11125 : Covered 11125 11126 :=
  one (certified_pair (j:=11125) (d:=573) p1980783461 p1980784607 (by decide +kernel))
private theorem p2134849 : Nat.Prime 2134849 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (11119, 1)]) (.cons p2 (.cons p3 (.cons p11119 .nil))) (by decide +kernel)
private theorem p1981139873 : Nat.Prime 1981139873 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1), (2134849, 1)]) (.cons p2 (.cons p29 (.cons p2134849 .nil))) (by decide +kernel)
private theorem p10139 : Nat.Prime 10139 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (137, 1)]) (.cons p2 (.cons p37 (.cons p137 .nil))) (by decide +kernel)
private theorem p1981140323 : Nat.Prime 1981140323 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (821, 1), (10139, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p821 (.cons p10139 .nil))))) (by decide +kernel)
private theorem row11126 : Covered 11126 11127 :=
  one (certified_pair (j:=11126) (d:=225) p1981139873 p1981140323 (by decide +kernel))
private theorem p320009 : Nat.Prime 320009 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (17, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p181 .nil)))) (by decide +kernel)
private theorem p7680217 : Nat.Prime 7680217 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (320009, 1)]) (.cons p2 (.cons p3 (.cons p320009 .nil))) (by decide +kernel)
private theorem p1981495987 : Nat.Prime 1981495987 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (43, 1), (7680217, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p7680217 .nil)))) (by decide +kernel)
private theorem p1981496401 : Nat.Prime 1981496401 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 2), (13, 1), (71, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p71 (.cons p1789 .nil)))))) (by decide +kernel)
private theorem row11127 : Covered 11127 11128 :=
  one (certified_pair (j:=11127) (d:=207) p1981495987 p1981496401 (by decide +kernel))
private theorem p495463039 : Nat.Prime 495463039 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (193, 1), (3217, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p193 (.cons p3217 .nil)))))) (by decide +kernel)
private theorem p1981852157 : Nat.Prime 1981852157 :=
  certified_prime (a:=2) (f:=[(2, 2), (495463039, 1)]) (.cons p2 (.cons p495463039 .nil)) (by decide +kernel)
private theorem p38273 : Nat.Prime 38273 :=
  certified_prime (a:=3) (f:=[(2, 7), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p1981852487 : Nat.Prime 1981852487 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1523, 1), (38273, 1)]) (.cons p2 (.cons p17 (.cons p1523 (.cons p38273 .nil)))) (by decide +kernel)
private theorem row11128 : Covered 11128 11129 :=
  one (certified_pair (j:=11128) (d:=165) p1981852157 p1981852487 (by decide +kernel))
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p1982208161 : Nat.Prime 1982208161 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (17, 1), (131, 1), (5563, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p131 (.cons p5563 .nil))))) (by decide +kernel)
private theorem p2113229 : Nat.Prime 2113229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (40639, 1)]) (.cons p2 (.cons p13 (.cons p40639 .nil))) (by decide +kernel)
private theorem p1982208803 : Nat.Prime 1982208803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (67, 1), (2113229, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p2113229 .nil)))) (by decide +kernel)
private theorem row11129 : Covered 11129 11130 :=
  one (certified_pair (j:=11129) (d:=321) p1982208161 p1982208803 (by decide +kernel))
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p15019429 : Nat.Prime 15019429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (971, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p971 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p1982564629 : Nat.Prime 1982564629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (15019429, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p15019429 .nil)))) (by decide +kernel)
private theorem p845083 : Nat.Prime 845083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p353 .nil))))) (by decide +kernel)
private theorem p1982564719 : Nat.Prime 1982564719 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (845083, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p845083 .nil))))) (by decide +kernel)
private theorem row11130 : Covered 11130 11131 :=
  one (certified_pair (j:=11130) (d:=45) p1982564629 p1982564719 (by decide +kernel))
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p286301 : Nat.Prime 286301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p409 .nil)))) (by decide +kernel)
private theorem p1982920727 : Nat.Prime 1982920727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3463, 1), (286301, 1)]) (.cons p2 (.cons p3463 (.cons p286301 .nil))) (by decide +kernel)
private theorem p6373 : Nat.Prime 6373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p5570003 : Nat.Prime 5570003 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (23, 1), (6373, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p6373 .nil)))) (by decide +kernel)
private theorem p1982921069 : Nat.Prime 1982921069 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (5570003, 1)]) (.cons p2 (.cons p89 (.cons p5570003 .nil))) (by decide +kernel)
private theorem row11131 : Covered 11131 11132 :=
  one (certified_pair (j:=11131) (d:=171) p1982920727 p1982921069 (by decide +kernel))
private theorem p26557 : Nat.Prime 26557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p2213 .nil))) (by decide +kernel)
private theorem p1983276761 : Nat.Prime 1983276761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1867, 1), (26557, 1)]) (.cons p2 (.cons p5 (.cons p1867 (.cons p26557 .nil)))) (by decide +kernel)
private theorem p119417 : Nat.Prime 119417 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p59 .nil)))) (by decide +kernel)
private theorem p247909693 : Nat.Prime 247909693 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (173, 1), (119417, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p119417 .nil)))) (by decide +kernel)
private theorem p991638773 : Nat.Prime 991638773 :=
  certified_prime (a:=2) (f:=[(2, 2), (247909693, 1)]) (.cons p2 (.cons p247909693 .nil)) (by decide +kernel)
private theorem p1983277547 : Nat.Prime 1983277547 :=
  certified_prime (a:=2) (f:=[(2, 1), (991638773, 1)]) (.cons p2 (.cons p991638773 .nil)) (by decide +kernel)
private theorem row11132 : Covered 11132 11133 :=
  one (certified_pair (j:=11132) (d:=393) p1983276761 p1983277547 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8543 : Nat.Prime 8543 :=
  certified_prime (a:=5) (f:=[(2, 1), (4271, 1)]) (.cons p2 (.cons p4271 .nil)) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p38699 : Nat.Prime 38699 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1759, 1)]) (.cons p2 (.cons p11 (.cons p1759 .nil))) (by decide +kernel)
private theorem p1983633343 : Nat.Prime 1983633343 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (8543, 1), (38699, 1)]) (.cons p2 (.cons p3 (.cons p8543 (.cons p38699 .nil)))) (by decide +kernel)
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1983633541 : Nat.Prime 1983633541 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1423, 1), (3319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1423 (.cons p3319 .nil)))))) (by decide +kernel)
private theorem row11133 : Covered 11133 11134 :=
  one (certified_pair (j:=11133) (d:=99) p1983633343 p1983633541 (by decide +kernel))
private theorem p38629 : Nat.Prime 38629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem p463549 : Nat.Prime 463549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (38629, 1)]) (.cons p2 (.cons p3 (.cons p38629 .nil))) (by decide +kernel)
private theorem p99199487 : Nat.Prime 99199487 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (463549, 1)]) (.cons p2 (.cons p107 (.cons p463549 .nil))) (by decide +kernel)
private theorem p1983989741 : Nat.Prime 1983989741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (99199487, 1)]) (.cons p2 (.cons p5 (.cons p99199487 .nil))) (by decide +kernel)
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p242009 : Nat.Prime 242009 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (179, 1)]) (.cons p2 (.cons p13 (.cons p179 .nil))) (by decide +kernel)
private theorem p1983989783 : Nat.Prime 1983989783 :=
  certified_prime (a:=5) (f:=[(2, 1), (4099, 1), (242009, 1)]) (.cons p2 (.cons p4099 (.cons p242009 .nil))) (by decide +kernel)
private theorem row11134 : Covered 11134 11135 :=
  one (certified_pair (j:=11134) (d:=21) p1983989741 p1983989783 (by decide +kernel))
private theorem p25931 : Nat.Prime 25931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2593, 1)]) (.cons p2 (.cons p5 (.cons p2593 .nil))) (by decide +kernel)
private theorem p1089103 : Nat.Prime 1089103 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (25931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p25931 .nil)))) (by decide +kernel)
private theorem p1984345667 : Nat.Prime 1984345667 :=
  certified_prime (a:=2) (f:=[(2, 1), (911, 1), (1089103, 1)]) (.cons p2 (.cons p911 (.cons p1089103 .nil))) (by decide +kernel)
private theorem p9629 : Nat.Prime 9629 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (83, 1)]) (.cons p2 (.cons p29 (.cons p83 .nil))) (by decide +kernel)
private theorem p885869 : Nat.Prime 885869 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (9629, 1)]) (.cons p2 (.cons p23 (.cons p9629 .nil))) (by decide +kernel)
private theorem p1984346561 : Nat.Prime 1984346561 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (7, 1), (885869, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p885869 .nil)))) (by decide +kernel)
private theorem row11135 : Covered 11135 11136 :=
  one (certified_pair (j:=11135) (d:=447) p1984345667 p1984346561 (by decide +kernel))
private theorem p5417 : Nat.Prime 5417 :=
  certified_prime (a:=3) (f:=[(2, 3), (677, 1)]) (.cons p2 (.cons p677 .nil)) (by decide +kernel)
private theorem p9728933 : Nat.Prime 9728933 :=
  certified_prime (a:=2) (f:=[(2, 2), (449, 1), (5417, 1)]) (.cons p2 (.cons p449 (.cons p5417 .nil))) (by decide +kernel)
private theorem p1984702333 : Nat.Prime 1984702333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (9728933, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p9728933 .nil)))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1984702663 : Nat.Prime 1984702663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (41, 1), (131, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p131 (.cons p2281 .nil))))) (by decide +kernel)
private theorem row11136 : Covered 11136 11137 :=
  one (certified_pair (j:=11136) (d:=165) p1984702333 p1984702663 (by decide +kernel))
private theorem p1985058749 : Nat.Prime 1985058749 :=
  certified_prime (a:=2) (f:=[(2, 2), (257, 1), (811, 1), (2381, 1)]) (.cons p2 (.cons p257 (.cons p811 (.cons p2381 .nil)))) (by decide +kernel)
private theorem p20939 : Nat.Prime 20939 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 2), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p1985059079 : Nat.Prime 1985059079 :=
  certified_prime (a:=11) (f:=[(2, 1), (107, 1), (443, 1), (20939, 1)]) (.cons p2 (.cons p107 (.cons p443 (.cons p20939 .nil)))) (by decide +kernel)
private theorem row11137 : Covered 11137 11138 :=
  one (certified_pair (j:=11137) (d:=165) p1985058749 p1985059079 (by decide +kernel))
private theorem p69493 : Nat.Prime 69493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5791, 1)]) (.cons p2 (.cons p3 (.cons p5791 .nil))) (by decide +kernel)
private theorem p1985415011 : Nat.Prime 1985415011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2857, 1), (69493, 1)]) (.cons p2 (.cons p5 (.cons p2857 (.cons p69493 .nil)))) (by decide +kernel)
private theorem p25841 : Nat.Prime 25841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1985415713 : Nat.Prime 1985415713 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 4), (25841, 1)]) (.cons p2 (.cons p7 (.cons p25841 .nil))) (by decide +kernel)
private theorem row11138 : Covered 11138 11139 :=
  one (certified_pair (j:=11138) (d:=351) p1985415011 p1985415713 (by decide +kernel))
private theorem p1985770333 : Nat.Prime 1985770333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (13, 1), (19, 1), (61, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p61 (.cons p523 .nil))))))) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p1985773351 : Nat.Prime 1985773351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 2), (37, 1), (2957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p2957 .nil)))))) (by decide +kernel)
private theorem row11139 : Covered 11139 11140 :=
  one (certified_pair (j:=11139) (d:=1509) p1985770333 p1985773351 (by decide +kernel))
private theorem p8713 : Nat.Prime 8713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1986128351 : Nat.Prime 1986128351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (47, 1), (97, 1), (8713, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p97 (.cons p8713 .nil))))) (by decide +kernel)
private theorem p22283 : Nat.Prime 22283 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (857, 1)]) (.cons p2 (.cons p13 (.cons p857 .nil))) (by decide +kernel)
private theorem p1986128357 : Nat.Prime 1986128357 :=
  certified_prime (a:=2) (f:=[(2, 2), (22283, 2)]) (.cons p2 (.cons p22283 .nil)) (by decide +kernel)
private theorem row11140 : Covered 11140 11141 :=
  one (certified_pair (j:=11140) (d:=3) p1986128351 p1986128357 (by decide +kernel))
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p1986482987 : Nat.Prime 1986482987 :=
  certified_prime (a:=2) (f:=[(2, 1), (8219, 1), (120847, 1)]) (.cons p2 (.cons p8219 (.cons p120847 .nil))) (by decide +kernel)
private theorem p1986486809 : Nat.Prime 1986486809 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (139, 1), (21523, 1)]) (.cons p2 (.cons p83 (.cons p139 (.cons p21523 .nil)))) (by decide +kernel)
private theorem row11141 : Covered 11141 11142 :=
  one (certified_pair (j:=11141) (d:=1911) p1986482987 p1986486809 (by decide +kernel))
private theorem p1986841141 : Nat.Prime 1986841141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (41, 2), (19699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p19699 .nil))))) (by decide +kernel)
private theorem p363491 : Nat.Prime 363491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (163, 1), (223, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p223 .nil)))) (by decide +kernel)
private theorem p1986841807 : Nat.Prime 1986841807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (911, 1), (363491, 1)]) (.cons p2 (.cons p3 (.cons p911 (.cons p363491 .nil)))) (by decide +kernel)
private theorem row11142 : Covered 11142 11143 :=
  one (certified_pair (j:=11142) (d:=333) p1986841141 p1986841807 (by decide +kernel))
private theorem p11699 : Nat.Prime 11699 :=
  certified_prime (a:=2) (f:=[(2, 1), (5849, 1)]) (.cons p2 (.cons p5849 .nil)) (by decide +kernel)
private theorem p350971 : Nat.Prime 350971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11699, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11699 .nil)))) (by decide +kernel)
private theorem p1987197803 : Nat.Prime 1987197803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (149, 1), (350971, 1)]) (.cons p2 (.cons p19 (.cons p149 (.cons p350971 .nil)))) (by decide +kernel)
private theorem p12473 : Nat.Prime 12473 :=
  certified_prime (a:=3) (f:=[(2, 3), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p1987198361 : Nat.Prime 1987198361 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (569, 1), (12473, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p569 (.cons p12473 .nil))))) (by decide +kernel)
private theorem row11143 : Covered 11143 11144 :=
  one (certified_pair (j:=11143) (d:=279) p1987197803 p1987198361 (by decide +kernel))
private theorem p1008911 : Nat.Prime 1008911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p71 .nil))))) (by decide +kernel)
private theorem p1987554671 : Nat.Prime 1987554671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (197, 1), (1008911, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p1008911 .nil)))) (by decide +kernel)
private theorem p1650793 : Nat.Prime 1650793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (13, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p1987554773 : Nat.Prime 1987554773 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (43, 1), (1650793, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p1650793 .nil)))) (by decide +kernel)
private theorem row11144 : Covered 11144 11145 :=
  one (certified_pair (j:=11144) (d:=51) p1987554671 p1987554773 (by decide +kernel))
private theorem p779573 : Nat.Prime 779573 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (2467, 1)]) (.cons p2 (.cons p79 (.cons p2467 .nil))) (by decide +kernel)
private theorem p1987911151 : Nat.Prime 1987911151 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (779573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p779573 .nil))))) (by decide +kernel)
private theorem p18089 : Nat.Prime 18089 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p687383 : Nat.Prime 687383 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (18089, 1)]) (.cons p2 (.cons p19 (.cons p18089 .nil))) (by decide +kernel)
private theorem p1987911637 : Nat.Prime 1987911637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (241, 1), (687383, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p687383 .nil)))) (by decide +kernel)
private theorem row11145 : Covered 11145 11146 :=
  one (certified_pair (j:=11145) (d:=243) p1987911151 p1987911637 (by decide +kernel))
private theorem p20747 : Nat.Prime 20747 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p47917 : Nat.Prime 47917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 3)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1988267999 : Nat.Prime 1988267999 :=
  certified_prime (a:=7) (f:=[(2, 1), (20747, 1), (47917, 1)]) (.cons p2 (.cons p20747 (.cons p47917 .nil))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p394811 : Nat.Prime 394811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (3037, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3037 .nil)))) (by decide +kernel)
private theorem p1988268197 : Nat.Prime 1988268197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1259, 1), (394811, 1)]) (.cons p2 (.cons p1259 (.cons p394811 .nil))) (by decide +kernel)
private theorem row11146 : Covered 11146 11147 :=
  one (certified_pair (j:=11146) (d:=99) p1988267999 p1988268197 (by decide +kernel))
private theorem p198862459 : Nat.Prime 198862459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (719, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p719 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p1988624591 : Nat.Prime 1988624591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (198862459, 1)]) (.cons p2 (.cons p5 (.cons p198862459 .nil))) (by decide +kernel)
private theorem p1988625077 : Nat.Prime 1988625077 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (113, 1), (347, 1), (409, 1)]) (.cons p2 (.cons p31 (.cons p113 (.cons p347 (.cons p409 .nil))))) (by decide +kernel)
private theorem row11147 : Covered 11147 11148 :=
  one (certified_pair (j:=11147) (d:=243) p1988624591 p1988625077 (by decide +kernel))
private theorem p4604123 : Nat.Prime 4604123 :=
  certified_prime (a:=2) (f:=[(2, 1), (619, 1), (3719, 1)]) (.cons p2 (.cons p619 (.cons p3719 .nil))) (by decide +kernel)
private theorem p9208247 : Nat.Prime 9208247 :=
  certified_prime (a:=5) (f:=[(2, 1), (4604123, 1)]) (.cons p2 (.cons p4604123 .nil)) (by decide +kernel)
private theorem p1988981353 : Nat.Prime 1988981353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (9208247, 1)]) (.cons p2 (.cons p3 (.cons p9208247 .nil))) (by decide +kernel)
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p36629 : Nat.Prime 36629 :=
  certified_prime (a:=2) (f:=[(2, 2), (9157, 1)]) (.cons p2 (.cons p9157 .nil)) (by decide +kernel)
private theorem p73259 : Nat.Prime 73259 :=
  certified_prime (a:=2) (f:=[(2, 1), (36629, 1)]) (.cons p2 (.cons p36629 .nil)) (by decide +kernel)
private theorem p1988981851 : Nat.Prime 1988981851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (181, 1), (73259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p73259 .nil))))) (by decide +kernel)
private theorem row11148 : Covered 11148 11149 :=
  one (certified_pair (j:=11148) (d:=249) p1988981353 p1988981851 (by decide +kernel))
private theorem p1989338357 : Nat.Prime 1989338357 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 2), (47, 1), (83, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p83 (.cons p241 .nil))))) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p930467 : Nat.Prime 930467 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (3347, 1)]) (.cons p2 (.cons p139 (.cons p3347 .nil))) (by decide +kernel)
private theorem p1989338447 : Nat.Prime 1989338447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1069, 1), (930467, 1)]) (.cons p2 (.cons p1069 (.cons p930467 .nil))) (by decide +kernel)
private theorem row11149 : Covered 11149 11150 :=
  one (certified_pair (j:=11149) (d:=45) p1989338357 p1989338447 (by decide +kernel))
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p6869 : Nat.Prime 6869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p96167 : Nat.Prime 96167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (6869, 1)]) (.cons p2 (.cons p7 (.cons p6869 .nil))) (by decide +kernel)
private theorem p1989695231 : Nat.Prime 1989695231 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (2069, 1), (96167, 1)]) (.cons p2 (.cons p5 (.cons p2069 (.cons p96167 .nil)))) (by decide +kernel)
private theorem p22303 : Nat.Prime 22303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1989695237 : Nat.Prime 1989695237 :=
  certified_prime (a:=2) (f:=[(2, 2), (22303, 2)]) (.cons p2 (.cons p22303 .nil)) (by decide +kernel)
private theorem row11150 : Covered 11150 11151 :=
  one (certified_pair (j:=11150) (d:=3) p1989695231 p1989695237 (by decide +kernel))
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p8941 : Nat.Prime 8941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p1990052017 : Nat.Prime 1990052017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (4637, 1), (8941, 1)]) (.cons p2 (.cons p3 (.cons p4637 (.cons p8941 .nil)))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p1990052179 : Nat.Prime 1990052179 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (37, 1), (41, 1), (131, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 (.cons p131 (.cons p1669 .nil)))))) (by decide +kernel)
private theorem row11151 : Covered 11151 11152 :=
  one (certified_pair (j:=11151) (d:=81) p1990052017 p1990052179 (by decide +kernel))
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p144757 : Nat.Prime 144757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4021, 1)]) (.cons p2 (.cons p3 (.cons p4021 .nil))) (by decide +kernel)
private theorem p1990408751 : Nat.Prime 1990408751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 4), (11, 1), (144757, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p144757 .nil)))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p13967 : Nat.Prime 13967 :=
  certified_prime (a:=5) (f:=[(2, 1), (6983, 1)]) (.cons p2 (.cons p6983 .nil)) (by decide +kernel)
private theorem p1990409237 : Nat.Prime 1990409237 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1549, 1), (13967, 1)]) (.cons p2 (.cons p23 (.cons p1549 (.cons p13967 .nil)))) (by decide +kernel)
private theorem row11152 : Covered 11152 11153 :=
  one (certified_pair (j:=11152) (d:=243) p1990408751 p1990409237 (by decide +kernel))
private theorem p178897 : Nat.Prime 178897 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (3727, 1)]) (.cons p2 (.cons p3 (.cons p3727 .nil))) (by decide +kernel)
private theorem p1990765817 : Nat.Prime 1990765817 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (107, 1), (178897, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p178897 .nil)))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p995383013 : Nat.Prime 995383013 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2377, 1), (8053, 1)]) (.cons p2 (.cons p13 (.cons p2377 (.cons p8053 .nil)))) (by decide +kernel)
private theorem p1990766027 : Nat.Prime 1990766027 :=
  certified_prime (a:=2) (f:=[(2, 1), (995383013, 1)]) (.cons p2 (.cons p995383013 .nil)) (by decide +kernel)
private theorem row11153 : Covered 11153 11154 :=
  one (certified_pair (j:=11153) (d:=105) p1990765817 p1990766027 (by decide +kernel))
private theorem p1991122741 : Nat.Prime 1991122741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (43, 1), (173, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p173 (.cons p1487 .nil)))))) (by decide +kernel)
private theorem p1991123023 : Nat.Prime 1991123023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (83, 1), (211, 1), (2707, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p211 (.cons p2707 .nil)))))) (by decide +kernel)
private theorem row11154 : Covered 11154 11155 :=
  one (certified_pair (j:=11154) (d:=141) p1991122741 p1991123023 (by decide +kernel))
private theorem p315407 : Nat.Prime 315407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (1733, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1733 .nil)))) (by decide +kernel)
private theorem p1991479799 : Nat.Prime 1991479799 :=
  certified_prime (a:=14) (f:=[(2, 1), (7, 1), (11, 1), (41, 1), (315407, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 (.cons p315407 .nil))))) (by decide +kernel)
private theorem p82978331 : Nat.Prime 82978331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (443, 1), (18731, 1)]) (.cons p2 (.cons p5 (.cons p443 (.cons p18731 .nil)))) (by decide +kernel)
private theorem p497869987 : Nat.Prime 497869987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (82978331, 1)]) (.cons p2 (.cons p3 (.cons p82978331 .nil))) (by decide +kernel)
private theorem p1991479949 : Nat.Prime 1991479949 :=
  certified_prime (a:=2) (f:=[(2, 2), (497869987, 1)]) (.cons p2 (.cons p497869987 .nil)) (by decide +kernel)
private theorem row11155 : Covered 11155 11156 :=
  one (certified_pair (j:=11155) (d:=75) p1991479799 p1991479949 (by decide +kernel))
private theorem p24971 : Nat.Prime 24971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p39883 : Nat.Prime 39883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1991836787 : Nat.Prime 1991836787 :=
  certified_prime (a:=2) (f:=[(2, 1), (24971, 1), (39883, 1)]) (.cons p2 (.cons p24971 (.cons p39883 .nil))) (by decide +kernel)
private theorem p17784259 : Nat.Prime 17784259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (797, 1), (3719, 1)]) (.cons p2 (.cons p3 (.cons p797 (.cons p3719 .nil)))) (by decide +kernel)
private theorem p1991837009 : Nat.Prime 1991837009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (17784259, 1)]) (.cons p2 (.cons p7 (.cons p17784259 .nil))) (by decide +kernel)
private theorem row11156 : Covered 11156 11157 :=
  one (certified_pair (j:=11156) (d:=111) p1991836787 p1991837009 (by decide +kernel))
private theorem p2790187 : Nat.Prime 2790187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (2143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p2143 .nil))))) (by decide +kernel)
private theorem p1992193519 : Nat.Prime 1992193519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (2790187, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2790187 .nil))))) (by decide +kernel)
private theorem p9791 : Nat.Prime 9791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p55338733 : Nat.Prime 55338733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (157, 1), (9791, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p9791 .nil)))) (by decide +kernel)
private theorem p1992194389 : Nat.Prime 1992194389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (55338733, 1)]) (.cons p2 (.cons p3 (.cons p55338733 .nil))) (by decide +kernel)
private theorem row11157 : Covered 11157 11158 :=
  one (certified_pair (j:=11157) (d:=435) p1992193519 p1992194389 (by decide +kernel))
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p996275321 : Nat.Prime 996275321 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (37, 1), (79, 1), (8521, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p79 (.cons p8521 .nil))))) (by decide +kernel)
private theorem p1992550643 : Nat.Prime 1992550643 :=
  certified_prime (a:=2) (f:=[(2, 1), (996275321, 1)]) (.cons p2 (.cons p996275321 .nil)) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p1992551441 : Nat.Prime 1992551441 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 1), (11, 1), (1409, 1), (1607, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1409 (.cons p1607 .nil))))) (by decide +kernel)
private theorem row11158 : Covered 11158 11159 :=
  one (certified_pair (j:=11158) (d:=399) p1992550643 p1992551441 (by decide +kernel))
private theorem p149371 : Nat.Prime 149371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p383 .nil))))) (by decide +kernel)
private theorem p1992907883 : Nat.Prime 1992907883 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (953, 1), (149371, 1)]) (.cons p2 (.cons p7 (.cons p953 (.cons p149371 .nil)))) (by decide +kernel)
private theorem p33893 : Nat.Prime 33893 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (229, 1)]) (.cons p2 (.cons p37 (.cons p229 .nil))) (by decide +kernel)
private theorem p49822711 : Nat.Prime 49822711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (33893, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p33893 .nil))))) (by decide +kernel)
private theorem p1992908441 : Nat.Prime 1992908441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (49822711, 1)]) (.cons p2 (.cons p5 (.cons p49822711 .nil))) (by decide +kernel)
private theorem row11159 : Covered 11159 11160 :=
  one (certified_pair (j:=11159) (d:=279) p1992907883 p1992908441 (by decide +kernel))
private theorem p10381589 : Nat.Prime 10381589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (101, 1), (3671, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p3671 .nil)))) (by decide +kernel)
private theorem p1993265089 : Nat.Prime 1993265089 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (10381589, 1)]) (.cons p2 (.cons p3 (.cons p10381589 .nil))) (by decide +kernel)
private theorem p19961 : Nat.Prime 19961 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p499 .nil))) (by decide +kernel)
private theorem p1993265539 : Nat.Prime 1993265539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (89, 1), (19961, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p89 (.cons p19961 .nil)))))) (by decide +kernel)
private theorem row11160 : Covered 11160 11161 :=
  one (certified_pair (j:=11160) (d:=225) p1993265089 p1993265539 (by decide +kernel))
private theorem p11933 : Nat.Prime 11933 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (157, 1)]) (.cons p2 (.cons p19 (.cons p157 .nil))) (by decide +kernel)
private theorem p996811223 : Nat.Prime 996811223 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (3797, 1), (11933, 1)]) (.cons p2 (.cons p11 (.cons p3797 (.cons p11933 .nil)))) (by decide +kernel)
private theorem p1993622447 : Nat.Prime 1993622447 :=
  certified_prime (a:=5) (f:=[(2, 1), (996811223, 1)]) (.cons p2 (.cons p996811223 .nil)) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p13723 : Nat.Prime 13723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p2287 .nil))) (by decide +kernel)
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p36319 : Nat.Prime 36319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (6053, 1)]) (.cons p2 (.cons p3 (.cons p6053 .nil))) (by decide +kernel)
private theorem p1993622549 : Nat.Prime 1993622549 :=
  certified_prime (a:=2) (f:=[(2, 2), (13723, 1), (36319, 1)]) (.cons p2 (.cons p13723 (.cons p36319 .nil))) (by decide +kernel)
private theorem row11161 : Covered 11161 11162 :=
  one (certified_pair (j:=11161) (d:=51) p1993622447 p1993622549 (by decide +kernel))
private theorem p1993979501 : Nat.Prime 1993979501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (193, 1), (20663, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p20663 .nil)))) (by decide +kernel)
private theorem p7277299 : Nat.Prime 7277299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (163, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 (.cons p1063 .nil))))) (by decide +kernel)
private theorem p1993979927 : Nat.Prime 1993979927 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (7277299, 1)]) (.cons p2 (.cons p137 (.cons p7277299 .nil))) (by decide +kernel)
private theorem row11162 : Covered 11162 11163 :=
  one (certified_pair (j:=11162) (d:=213) p1993979501 p1993979927 (by decide +kernel))
private theorem p7213 : Nat.Prime 7213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p1994336797 : Nat.Prime 1994336797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7213, 1), (23041, 1)]) (.cons p2 (.cons p3 (.cons p7213 (.cons p23041 .nil)))) (by decide +kernel)
private theorem p10513 : Nat.Prime 10513 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p1994337127 : Nat.Prime 1994337127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (1171, 1), (10513, 1)]) (.cons p2 (.cons p3 (.cons p1171 (.cons p10513 .nil)))) (by decide +kernel)
private theorem row11163 : Covered 11163 11164 :=
  one (certified_pair (j:=11163) (d:=165) p1994336797 p1994337127 (by decide +kernel))
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6648979 : Nat.Prime 6648979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (6883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p6883 .nil))))) (by decide +kernel)
private theorem p199469371 : Nat.Prime 199469371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (6648979, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6648979 .nil)))) (by decide +kernel)
private theorem p1994693711 : Nat.Prime 1994693711 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (199469371, 1)]) (.cons p2 (.cons p5 (.cons p199469371 .nil))) (by decide +kernel)
private theorem p42379 : Nat.Prime 42379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p1994694773 : Nat.Prime 1994694773 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (41, 2), (42379, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p42379 .nil)))) (by decide +kernel)
private theorem row11164 : Covered 11164 11165 :=
  one (certified_pair (j:=11164) (d:=531) p1994693711 p1994694773 (by decide +kernel))
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p39901031 : Nat.Prime 39901031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (31, 1), (9901, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 (.cons p9901 .nil))))) (by decide +kernel)
private theorem p1995051551 : Nat.Prime 1995051551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (39901031, 1)]) (.cons p2 (.cons p5 (.cons p39901031 .nil))) (by decide +kernel)
private theorem p1995051557 : Nat.Prime 1995051557 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 2), (971, 2)]) (.cons p2 (.cons p23 (.cons p971 .nil))) (by decide +kernel)
private theorem row11165 : Covered 11165 11166 :=
  one (certified_pair (j:=11165) (d:=3) p1995051551 p1995051557 (by decide +kernel))
private theorem p1995408577 : Nat.Prime 1995408577 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (7, 2), (19, 1), (61, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1995409219 : Nat.Prime 1995409219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (139, 1), (199, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p139 (.cons p199 (.cons p1093 .nil)))))) (by decide +kernel)
private theorem row11166 : Covered 11166 11167 :=
  one (certified_pair (j:=11166) (d:=321) p1995408577 p1995409219 (by decide +kernel))
private theorem p4903 : Nat.Prime 4903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1995766151 : Nat.Prime 1995766151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (1163, 1), (4903, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1163 (.cons p4903 .nil))))) (by decide +kernel)
private theorem p1995766397 : Nat.Prime 1995766397 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (43, 1), (151, 1), (257, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p43 (.cons p151 (.cons p257 .nil)))))) (by decide +kernel)
private theorem row11167 : Covered 11167 11168 :=
  one (certified_pair (j:=11167) (d:=123) p1995766151 p1995766397 (by decide +kernel))
private theorem p49409 : Nat.Prime 49409 :=
  certified_prime (a:=3) (f:=[(2, 8), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p1996123601 : Nat.Prime 1996123601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (101, 1), (49409, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p49409 .nil)))) (by decide +kernel)
private theorem p8761 : Nat.Prime 8761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p113921 : Nat.Prime 113921 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p1996123763 : Nat.Prime 1996123763 :=
  certified_prime (a:=2) (f:=[(2, 1), (8761, 1), (113921, 1)]) (.cons p2 (.cons p8761 (.cons p113921 .nil))) (by decide +kernel)
private theorem row11168 : Covered 11168 11169 :=
  one (certified_pair (j:=11168) (d:=81) p1996123601 p1996123763 (by decide +kernel))
private theorem p51461 : Nat.Prime 51461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p83 .nil)))) (by decide +kernel)
private theorem p1996480957 : Nat.Prime 1996480957 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (53, 1), (61, 1), (51461, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p61 (.cons p51461 .nil))))) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p1246243 : Nat.Prime 1246243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (3919, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p3919 .nil)))) (by decide +kernel)
private theorem p1996481287 : Nat.Prime 1996481287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (89, 1), (1246243, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1246243 .nil)))) (by decide +kernel)
private theorem row11169 : Covered 11169 11170 :=
  one (certified_pair (j:=11169) (d:=165) p1996480957 p1996481287 (by decide +kernel))
private theorem p90765379 : Nat.Prime 90765379 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (557, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p557 (.cons p823 .nil))))) (by decide +kernel)
private theorem p1996838339 : Nat.Prime 1996838339 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (90765379, 1)]) (.cons p2 (.cons p11 (.cons p90765379 .nil))) (by decide +kernel)
private theorem p1996838849 : Nat.Prime 1996838849 :=
  certified_prime (a:=3) (f:=[(2, 6), (29, 1), (401, 1), (2683, 1)]) (.cons p2 (.cons p29 (.cons p401 (.cons p2683 .nil)))) (by decide +kernel)
private theorem row11170 : Covered 11170 11171 :=
  one (certified_pair (j:=11170) (d:=255) p1996838339 p1996838849 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p6659 : Nat.Prime 6659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3329, 1)]) (.cons p2 (.cons p3329 .nil)) (by decide +kernel)
private theorem p1997193917 : Nat.Prime 1997193917 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (773, 1), (6659, 1)]) (.cons p2 (.cons p97 (.cons p773 (.cons p6659 .nil)))) (by decide +kernel)
private theorem p6421 : Nat.Prime 6421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p192631 : Nat.Prime 192631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6421 .nil)))) (by decide +kernel)
private theorem p31206223 : Nat.Prime 31206223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (192631, 1)]) (.cons p2 (.cons p3 (.cons p192631 .nil))) (by decide +kernel)
private theorem p499299569 : Nat.Prime 499299569 :=
  certified_prime (a:=3) (f:=[(2, 4), (31206223, 1)]) (.cons p2 (.cons p31206223 .nil)) (by decide +kernel)
private theorem p998599139 : Nat.Prime 998599139 :=
  certified_prime (a:=2) (f:=[(2, 1), (499299569, 1)]) (.cons p2 (.cons p499299569 .nil)) (by decide +kernel)
private theorem p1997198279 : Nat.Prime 1997198279 :=
  certified_prime (a:=13) (f:=[(2, 1), (998599139, 1)]) (.cons p2 (.cons p998599139 .nil)) (by decide +kernel)
private theorem row11171 : Covered 11171 11172 :=
  one (certified_pair (j:=11171) (d:=2181) p1997193917 p1997198279 (by decide +kernel))
private theorem p332925511 : Nat.Prime 332925511 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (257, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p257 (.cons p1489 .nil)))))) (by decide +kernel)
private theorem p1997553067 : Nat.Prime 1997553067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (332925511, 1)]) (.cons p2 (.cons p3 (.cons p332925511 .nil))) (by decide +kernel)
private theorem p3329257 : Nat.Prime 3329257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (19, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p149 .nil))))) (by decide +kernel)
private theorem p1997554201 : Nat.Prime 1997554201 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (3329257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3329257 .nil)))) (by decide +kernel)
private theorem row11172 : Covered 11172 11173 :=
  one (certified_pair (j:=11172) (d:=567) p1997553067 p1997554201 (by decide +kernel))
private theorem p28283 : Nat.Prime 28283 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (179, 1)]) (.cons p2 (.cons p79 (.cons p179 .nil))) (by decide +kernel)
private theorem p1997911121 : Nat.Prime 1997911121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (883, 1), (28283, 1)]) (.cons p2 (.cons p5 (.cons p883 (.cons p28283 .nil)))) (by decide +kernel)
private theorem p24973891 : Nat.Prime 24973891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (149, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p149 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p998955641 : Nat.Prime 998955641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (24973891, 1)]) (.cons p2 (.cons p5 (.cons p24973891 .nil))) (by decide +kernel)
private theorem p1997911283 : Nat.Prime 1997911283 :=
  certified_prime (a:=2) (f:=[(2, 1), (998955641, 1)]) (.cons p2 (.cons p998955641 .nil)) (by decide +kernel)
private theorem row11173 : Covered 11173 11174 :=
  one (certified_pair (j:=11173) (d:=81) p1997911121 p1997911283 (by decide +kernel))
private theorem p22073 : Nat.Prime 22073 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p1998268691 : Nat.Prime 1998268691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (823, 1), (22073, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p823 (.cons p22073 .nil))))) (by decide +kernel)
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1998268913 : Nat.Prime 1998268913 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (1153, 1), (5701, 1)]) (.cons p2 (.cons p19 (.cons p1153 (.cons p5701 .nil)))) (by decide +kernel)
private theorem row11174 : Covered 11174 11175 :=
  one (certified_pair (j:=11174) (d:=111) p1998268691 p1998268913 (by decide +kernel))
private theorem p20819023 : Nat.Prime 20819023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (19, 1), (3727, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p3727 .nil))))) (by decide +kernel)
private theorem p1998626209 : Nat.Prime 1998626209 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (20819023, 1)]) (.cons p2 (.cons p3 (.cons p20819023 .nil))) (by decide +kernel)
private theorem p2799197 : Nat.Prime 2799197 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (59, 1), (409, 1)]) (.cons p2 (.cons p29 (.cons p59 (.cons p409 .nil)))) (by decide +kernel)
private theorem p1998626659 : Nat.Prime 1998626659 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (2799197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2799197 .nil))))) (by decide +kernel)
private theorem row11175 : Covered 11175 11176 :=
  one (certified_pair (j:=11175) (d:=225) p1998626209 p1998626659 (by decide +kernel))
private theorem p5237 : Nat.Prime 5237 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p47713 : Nat.Prime 47713 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1998983849 : Nat.Prime 1998983849 :=
  certified_prime (a:=3) (f:=[(2, 3), (5237, 1), (47713, 1)]) (.cons p2 (.cons p5237 (.cons p47713 .nil))) (by decide +kernel)
private theorem p118973 : Nat.Prime 118973 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (607, 1)]) (.cons p2 (.cons p7 (.cons p607 .nil))) (by decide +kernel)
private theorem p1998984347 : Nat.Prime 1998984347 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (271, 1), (118973, 1)]) (.cons p2 (.cons p31 (.cons p271 (.cons p118973 .nil)))) (by decide +kernel)
private theorem row11176 : Covered 11176 11177 :=
  one (certified_pair (j:=11176) (d:=249) p1998983849 p1998984347 (by decide +kernel))
private theorem p999670109 : Nat.Prime 999670109 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (79, 1), (379, 1), (491, 1)]) (.cons p2 (.cons p17 (.cons p79 (.cons p379 (.cons p491 .nil))))) (by decide +kernel)
private theorem p1999340219 : Nat.Prime 1999340219 :=
  certified_prime (a:=2) (f:=[(2, 1), (999670109, 1)]) (.cons p2 (.cons p999670109 .nil)) (by decide +kernel)
private theorem p757327 : Nat.Prime 757327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (113, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p22719811 : Nat.Prime 22719811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (757327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p757327 .nil)))) (by decide +kernel)
private theorem p1999343369 : Nat.Prime 1999343369 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (22719811, 1)]) (.cons p2 (.cons p11 (.cons p22719811 .nil))) (by decide +kernel)
private theorem row11177 : Covered 11177 11178 :=
  one (certified_pair (j:=11177) (d:=1575) p1999340219 p1999343369 (by decide +kernel))
private theorem p16664161 : Nat.Prime 16664161 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (149, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p233 .nil))))) (by decide +kernel)
private theorem p166641611 : Nat.Prime 166641611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (16664161, 1)]) (.cons p2 (.cons p5 (.cons p16664161 .nil))) (by decide +kernel)
private theorem p1999699333 : Nat.Prime 1999699333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (166641611, 1)]) (.cons p2 (.cons p3 (.cons p166641611 .nil))) (by decide +kernel)
private theorem p66656657 : Nat.Prime 66656657 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (103, 1), (3677, 1)]) (.cons p2 (.cons p11 (.cons p103 (.cons p3677 .nil)))) (by decide +kernel)
private theorem p1999699711 : Nat.Prime 1999699711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (66656657, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p66656657 .nil)))) (by decide +kernel)
private theorem row11178 : Covered 11178 11179 :=
  one (certified_pair (j:=11178) (d:=189) p1999699333 p1999699711 (by decide +kernel))
private theorem p81409 : Nat.Prime 81409 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p2000056313 : Nat.Prime 2000056313 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (83, 1), (81409, 1)]) (.cons p2 (.cons p37 (.cons p83 (.cons p81409 .nil)))) (by decide +kernel)
private theorem p21799 : Nat.Prime 21799 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p2000058251 : Nat.Prime 2000058251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (367, 1), (21799, 1)]) (.cons p2 (.cons p5 (.cons p367 (.cons p21799 .nil)))) (by decide +kernel)
private theorem row11179 : Covered 11179 11180 :=
  one (certified_pair (j:=11179) (d:=969) p2000056313 p2000058251 (by decide +kernel))
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p2000413559 : Nat.Prime 2000413559 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 1), (941, 1), (7433, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p941 (.cons p7433 .nil))))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p2000416589 : Nat.Prime 2000416589 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (43, 1), (67, 1), (10211, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p67 (.cons p10211 .nil))))) (by decide +kernel)
private theorem row11180 : Covered 11180 11181 :=
  one (certified_pair (j:=11180) (d:=1515) p2000413559 p2000416589 (by decide +kernel))
private theorem p6529 : Nat.Prime 6529 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p25537 : Nat.Prime 25537 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2000772877 : Nat.Prime 2000772877 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (6529, 1), (25537, 1)]) (.cons p2 (.cons p3 (.cons p6529 (.cons p25537 .nil)))) (by decide +kernel)
private theorem p111154051 : Nat.Prime 111154051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 2), (71, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 .nil))))) (by decide +kernel)
private theorem p2000772919 : Nat.Prime 2000772919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (111154051, 1)]) (.cons p2 (.cons p3 (.cons p111154051 .nil))) (by decide +kernel)
private theorem row11181 : Covered 11181 11182 :=
  one (certified_pair (j:=11181) (d:=21) p2000772877 p2000772919 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p5521 : Nat.Prime 5521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2001130619 : Nat.Prime 2001130619 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (1427, 1), (5521, 1)]) (.cons p2 (.cons p127 (.cons p1427 (.cons p5521 .nil)))) (by decide +kernel)
private theorem p250141361 : Nat.Prime 250141361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (421, 1), (1061, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p421 (.cons p1061 .nil))))) (by decide +kernel)
private theorem p2001130889 : Nat.Prime 2001130889 :=
  certified_prime (a:=3) (f:=[(2, 3), (250141361, 1)]) (.cons p2 (.cons p250141361 .nil)) (by decide +kernel)
private theorem row11182 : Covered 11182 11183 :=
  one (certified_pair (j:=11182) (d:=135) p2001130619 p2001130889 (by decide +kernel))
private theorem p142963409 : Nat.Prime 142963409 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1109, 1), (1151, 1)]) (.cons p2 (.cons p7 (.cons p1109 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p2001487727 : Nat.Prime 2001487727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (142963409, 1)]) (.cons p2 (.cons p7 (.cons p142963409 .nil))) (by decide +kernel)
private theorem p49823 : Nat.Prime 49823 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (859, 1)]) (.cons p2 (.cons p29 (.cons p859 .nil))) (by decide +kernel)
private theorem p2001489557 : Nat.Prime 2001489557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (83, 1), (49823, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p49823 .nil)))) (by decide +kernel)
private theorem row11183 : Covered 11183 11184 :=
  one (certified_pair (j:=11183) (d:=915) p2001487727 p2001489557 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p2001846397 : Nat.Prime 2001846397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (3299, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3299 (.cons p4597 .nil))))) (by decide +kernel)
private theorem p2001846727 : Nat.Prime 2001846727 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (337, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p337 (.cons p1579 .nil)))))) (by decide +kernel)
private theorem row11184 : Covered 11184 11185 :=
  one (certified_pair (j:=11184) (d:=165) p2001846397 p2001846727 (by decide +kernel))
private theorem p7547 : Nat.Prime 7547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p2002204007 : Nat.Prime 2002204007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (389, 1), (7547, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p389 (.cons p7547 .nil))))) (by decide +kernel)
private theorem p161729 : Nat.Prime 161729 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (19, 2)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p2002205021 : Nat.Prime 2002205021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (619, 1), (161729, 1)]) (.cons p2 (.cons p5 (.cons p619 (.cons p161729 .nil)))) (by decide +kernel)
private theorem row11185 : Covered 11185 11186 :=
  one (certified_pair (j:=11185) (d:=507) p2002204007 p2002205021 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p14699 : Nat.Prime 14699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7349, 1)]) (.cons p2 (.cons p7349 .nil)) (by decide +kernel)
private theorem p2002562363 : Nat.Prime 2002562363 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (4007, 1), (14699, 1)]) (.cons p2 (.cons p17 (.cons p4007 (.cons p14699 .nil)))) (by decide +kernel)
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p2002562633 : Nat.Prime 2002562633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (43, 1), (157, 1), (5297, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p157 (.cons p5297 .nil))))) (by decide +kernel)
private theorem row11186 : Covered 11186 11187 :=
  one (certified_pair (j:=11186) (d:=135) p2002562363 p2002562633 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p89809 : Nat.Prime 89809 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1871, 1)]) (.cons p2 (.cons p3 (.cons p1871 .nil))) (by decide +kernel)
private theorem p2002920319 : Nat.Prime 2002920319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (59, 1), (89809, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p89809 .nil))))) (by decide +kernel)
private theorem p135589 : Nat.Prime 135589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11299, 1)]) (.cons p2 (.cons p3 (.cons p11299 .nil))) (by decide +kernel)
private theorem p2002920709 : Nat.Prime 2002920709 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (1231, 1), (135589, 1)]) (.cons p2 (.cons p3 (.cons p1231 (.cons p135589 .nil)))) (by decide +kernel)
private theorem row11187 : Covered 11187 11188 :=
  one (certified_pair (j:=11187) (d:=195) p2002920319 p2002920709 (by decide +kernel))
private theorem p2003278481 : Nat.Prime 2003278481 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (877, 1), (4079, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p877 (.cons p4079 .nil))))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p14107 : Nat.Prime 14107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2351, 1)]) (.cons p2 (.cons p3 (.cons p2351 .nil))) (by decide +kernel)
private theorem p2003278643 : Nat.Prime 2003278643 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (37, 1), (101, 1), (14107, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p101 (.cons p14107 .nil))))) (by decide +kernel)
private theorem row11188 : Covered 11188 11189 :=
  one (certified_pair (j:=11188) (d:=81) p2003278481 p2003278643 (by decide +kernel))
private theorem p46103 : Nat.Prime 46103 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (37, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2003636381 : Nat.Prime 2003636381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (41, 1), (53, 1), (46103, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p53 (.cons p46103 .nil))))) (by decide +kernel)
private theorem p4191709 : Nat.Prime 4191709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (163, 1), (2143, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p2143 .nil)))) (by decide +kernel)
private theorem p2003636903 : Nat.Prime 2003636903 :=
  certified_prime (a:=5) (f:=[(2, 1), (239, 1), (4191709, 1)]) (.cons p2 (.cons p239 (.cons p4191709 .nil))) (by decide +kernel)
private theorem row11189 : Covered 11189 11190 :=
  one (certified_pair (j:=11189) (d:=261) p2003636381 p2003636903 (by decide +kernel))
private theorem p2003993317 : Nat.Prime 2003993317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (67, 1), (79, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p79 (.cons p809 .nil)))))) (by decide +kernel)
private theorem p42793 : Nat.Prime 42793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p1783 .nil))) (by decide +kernel)
private theorem p2003996191 : Nat.Prime 2003996191 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (223, 1), (42793, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p223 (.cons p42793 .nil)))))) (by decide +kernel)
private theorem row11190 : Covered 11190 11191 :=
  one (certified_pair (j:=11190) (d:=1437) p2003993317 p2003996191 (by decide +kernel))
private theorem p24107 : Nat.Prime 24107 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (709, 1)]) (.cons p2 (.cons p17 (.cons p709 .nil))) (by decide +kernel)
private theorem p2004352409 : Nat.Prime 2004352409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (547, 1), (24107, 1)]) (.cons p2 (.cons p19 (.cons p547 (.cons p24107 .nil)))) (by decide +kernel)
private theorem p4936831 : Nat.Prime 4936831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (43, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p89 .nil))))) (by decide +kernel)
private theorem p2004353387 : Nat.Prime 2004353387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (4936831, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p4936831 .nil)))) (by decide +kernel)
private theorem row11191 : Covered 11191 11192 :=
  one (certified_pair (j:=11191) (d:=489) p2004352409 p2004353387 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7207 : Nat.Prime 7207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p172969 : Nat.Prime 172969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (7207, 1)]) (.cons p2 (.cons p3 (.cons p7207 .nil))) (by decide +kernel)
private theorem p2004710711 : Nat.Prime 2004710711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1), (61, 1), (172969, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p61 (.cons p172969 .nil))))) (by decide +kernel)
private theorem p5507449 : Nat.Prime 5507449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (29, 1), (41, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p193 .nil))))) (by decide +kernel)
private theorem p2004711437 : Nat.Prime 2004711437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (5507449, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p5507449 .nil)))) (by decide +kernel)
private theorem row11192 : Covered 11192 11193 :=
  one (certified_pair (j:=11192) (d:=363) p2004710711 p2004711437 (by decide +kernel))
private theorem p2531653 : Nat.Prime 2531653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (113, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p1867 .nil)))) (by decide +kernel)
private theorem p2005069177 : Nat.Prime 2005069177 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (2531653, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2531653 .nil)))) (by decide +kernel)
private theorem p31153 : Nat.Prime 31153 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2005069387 : Nat.Prime 2005069387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (631, 1), (31153, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p631 (.cons p31153 .nil))))) (by decide +kernel)
private theorem row11193 : Covered 11193 11194 :=
  one (certified_pair (j:=11193) (d:=105) p2005069177 p2005069387 (by decide +kernel))
private theorem p22788949 : Nat.Prime 22788949 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (41, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p41 (.cons p509 .nil)))))) (by decide +kernel)
private theorem p2005427513 : Nat.Prime 2005427513 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (22788949, 1)]) (.cons p2 (.cons p11 (.cons p22788949 .nil))) (by decide +kernel)
private theorem p2747161 : Nat.Prime 2747161 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p587 .nil))))) (by decide +kernel)
private theorem p2005427531 : Nat.Prime 2005427531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (2747161, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p2747161 .nil)))) (by decide +kernel)
private theorem row11194 : Covered 11194 11195 :=
  one (certified_pair (j:=11194) (d:=9) p2005427513 p2005427531 (by decide +kernel))
private theorem p9736823 : Nat.Prime 9736823 :=
  certified_prime (a:=5) (f:=[(2, 1), (397, 1), (12263, 1)]) (.cons p2 (.cons p397 (.cons p12263 .nil))) (by decide +kernel)
private theorem p2005785539 : Nat.Prime 2005785539 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (9736823, 1)]) (.cons p2 (.cons p103 (.cons p9736823 .nil))) (by decide +kernel)
private theorem p20921 : Nat.Prime 20921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p41843 : Nat.Prime 41843 :=
  certified_prime (a:=2) (f:=[(2, 1), (20921, 1)]) (.cons p2 (.cons p20921 .nil)) (by decide +kernel)
private theorem p2005786049 : Nat.Prime 2005786049 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (107, 1), (41843, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p41843 .nil)))) (by decide +kernel)
private theorem row11195 : Covered 11195 11196 :=
  one (certified_pair (j:=11195) (d:=255) p2005785539 p2005786049 (by decide +kernel))
private theorem p2006143483 : Nat.Prime 2006143483 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (89, 1), (7559, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p89 (.cons p7559 .nil)))))) (by decide +kernel)
private theorem p2006144713 : Nat.Prime 2006144713 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 3), (11, 1), (13, 1), (107, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p107 (.cons p607 .nil)))))) (by decide +kernel)
private theorem row11196 : Covered 11196 11197 :=
  one (certified_pair (j:=11196) (d:=615) p2006143483 p2006144713 (by decide +kernel))
private theorem p6977 : Nat.Prime 6977 :=
  certified_prime (a:=3) (f:=[(2, 6), (109, 1)]) (.cons p2 (.cons p109 .nil)) (by decide +kernel)
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p2006501477 : Nat.Prime 2006501477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (6977, 1), (10271, 1)]) (.cons p2 (.cons p7 (.cons p6977 (.cons p10271 .nil)))) (by decide +kernel)
private theorem p200650339 : Nat.Prime 200650339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (557, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p557 (.cons p953 .nil))))) (by decide +kernel)
private theorem p2006503391 : Nat.Prime 2006503391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (200650339, 1)]) (.cons p2 (.cons p5 (.cons p200650339 .nil))) (by decide +kernel)
private theorem row11197 : Covered 11197 11198 :=
  one (certified_pair (j:=11197) (d:=957) p2006501477 p2006503391 (by decide +kernel))
private theorem p12953 : Nat.Prime 12953 :=
  certified_prime (a:=3) (f:=[(2, 3), (1619, 1)]) (.cons p2 (.cons p1619 .nil)) (by decide +kernel)
private theorem p2006860103 : Nat.Prime 2006860103 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (59, 1), (101, 1), (12953, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p101 (.cons p12953 .nil))))) (by decide +kernel)
private theorem p15497 : Nat.Prime 15497 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (149, 1)]) (.cons p2 (.cons p13 (.cons p149 .nil))) (by decide +kernel)
private theorem p2006861501 : Nat.Prime 2006861501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (37, 1), (15497, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p15497 .nil))))) (by decide +kernel)
private theorem row11198 : Covered 11198 11199 :=
  one (certified_pair (j:=11198) (d:=699) p2006860103 p2006861501 (by decide +kernel))
private theorem p8837 : Nat.Prime 8837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2)]) (.cons p2 (.cons p47 .nil)) (by decide +kernel)
private theorem p123719 : Nat.Prime 123719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (8837, 1)]) (.cons p2 (.cons p7 (.cons p8837 .nil))) (by decide +kernel)
private theorem p989753 : Nat.Prime 989753 :=
  certified_prime (a:=3) (f:=[(2, 3), (123719, 1)]) (.cons p2 (.cons p123719 .nil)) (by decide +kernel)
private theorem p25733579 : Nat.Prime 25733579 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (989753, 1)]) (.cons p2 (.cons p13 (.cons p989753 .nil))) (by decide +kernel)
private theorem p2007219163 : Nat.Prime 2007219163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (25733579, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p25733579 .nil)))) (by decide +kernel)
private theorem p25229 : Nat.Prime 25229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2007219241 : Nat.Prime 2007219241 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (17, 1), (25229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p25229 .nil)))))) (by decide +kernel)
private theorem row11199 : Covered 11199 11200 :=
  one (certified_pair (j:=11199) (d:=39) p2007219163 p2007219241 (by decide +kernel))
private theorem p9323 : Nat.Prime 9323 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p59 (.cons p79 .nil))) (by decide +kernel)
private theorem p2007577529 : Nat.Prime 2007577529 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (2447, 1), (9323, 1)]) (.cons p2 (.cons p11 (.cons p2447 (.cons p9323 .nil)))) (by decide +kernel)
private theorem p286633 : Nat.Prime 286633 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p9745523 : Nat.Prime 9745523 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (286633, 1)]) (.cons p2 (.cons p17 (.cons p286633 .nil))) (by decide +kernel)
private theorem p2007577739 : Nat.Prime 2007577739 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (9745523, 1)]) (.cons p2 (.cons p103 (.cons p9745523 .nil))) (by decide +kernel)
private theorem row11200 : Covered 11200 11201 :=
  one (certified_pair (j:=11200) (d:=105) p2007577529 p2007577739 (by decide +kernel))
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p2007935519 : Nat.Prime 2007935519 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (73, 1), (281, 1), (2879, 1)]) (.cons p2 (.cons p17 (.cons p73 (.cons p281 (.cons p2879 .nil))))) (by decide +kernel)
private theorem p19553 : Nat.Prime 19553 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p25673 : Nat.Prime 25673 :=
  certified_prime (a:=3) (f:=[(2, 3), (3209, 1)]) (.cons p2 (.cons p3209 .nil)) (by decide +kernel)
private theorem p2007936677 : Nat.Prime 2007936677 :=
  certified_prime (a:=2) (f:=[(2, 2), (19553, 1), (25673, 1)]) (.cons p2 (.cons p19553 (.cons p25673 .nil))) (by decide +kernel)
private theorem row11201 : Covered 11201 11202 :=
  one (certified_pair (j:=11201) (d:=579) p2007935519 p2007936677 (by decide +kernel))
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p2008293751 : Nat.Prime 2008293751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 5), (3967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3967 .nil)))) (by decide +kernel)
private theorem p65323 : Nat.Prime 65323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p191 .nil)))) (by decide +kernel)
private theorem p391939 : Nat.Prime 391939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (65323, 1)]) (.cons p2 (.cons p3 (.cons p65323 .nil))) (by decide +kernel)
private theorem p2008295437 : Nat.Prime 2008295437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (61, 1), (391939, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p391939 .nil))))) (by decide +kernel)
private theorem row11202 : Covered 11202 11203 :=
  one (certified_pair (j:=11202) (d:=843) p2008293751 p2008295437 (by decide +kernel))
private theorem p4759841 : Nat.Prime 4759841 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (71, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p419 .nil)))) (by decide +kernel)
private theorem p2008652903 : Nat.Prime 2008652903 :=
  certified_prime (a:=5) (f:=[(2, 1), (211, 1), (4759841, 1)]) (.cons p2 (.cons p211 (.cons p4759841 .nil))) (by decide +kernel)
private theorem p665117 : Nat.Prime 665117 :=
  certified_prime (a:=2) (f:=[(2, 2), (257, 1), (647, 1)]) (.cons p2 (.cons p257 (.cons p647 .nil))) (by decide +kernel)
private theorem p2008653341 : Nat.Prime 2008653341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (151, 1), (665117, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p665117 .nil)))) (by decide +kernel)
private theorem row11203 : Covered 11203 11204 :=
  one (certified_pair (j:=11203) (d:=219) p2008652903 p2008653341 (by decide +kernel))
private theorem p12007 : Nat.Prime 12007 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2009011241 : Nat.Prime 2009011241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (47, 1), (89, 1), (12007, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p89 (.cons p12007 .nil))))) (by decide +kernel)
private theorem p1058489 : Nat.Prime 1058489 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1), (181, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p181 .nil)))) (by decide +kernel)
private theorem p2009012123 : Nat.Prime 2009012123 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (73, 1), (1058489, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p1058489 .nil)))) (by decide +kernel)
private theorem row11204 : Covered 11204 11205 :=
  one (certified_pair (j:=11204) (d:=441) p2009011241 p2009012123 (by decide +kernel))
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p171653 : Nat.Prime 171653 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (3301, 1)]) (.cons p2 (.cons p13 (.cons p3301 .nil))) (by decide +kernel)
private theorem p2009370019 : Nat.Prime 2009370019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1951, 1), (171653, 1)]) (.cons p2 (.cons p3 (.cons p1951 (.cons p171653 .nil)))) (by decide +kernel)
private theorem p2009370529 : Nat.Prime 2009370529 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (11, 2), (23, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p109 .nil))))) (by decide +kernel)
private theorem row11205 : Covered 11205 11206 :=
  one (certified_pair (j:=11205) (d:=255) p2009370019 p2009370529 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p13043 : Nat.Prime 13043 :=
  certified_prime (a:=2) (f:=[(2, 1), (6521, 1)]) (.cons p2 (.cons p6521 .nil)) (by decide +kernel)
private theorem p182603 : Nat.Prime 182603 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13043, 1)]) (.cons p2 (.cons p7 (.cons p13043 .nil))) (by decide +kernel)
private theorem p2009728619 : Nat.Prime 2009728619 :=
  certified_prime (a:=2) (f:=[(2, 1), (5503, 1), (182603, 1)]) (.cons p2 (.cons p5503 (.cons p182603 .nil))) (by decide +kernel)
private theorem p2760617 : Nat.Prime 2760617 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (5657, 1)]) (.cons p2 (.cons p61 (.cons p5657 .nil))) (by decide +kernel)
private theorem p2009729177 : Nat.Prime 2009729177 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (2760617, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2760617 .nil)))) (by decide +kernel)
private theorem row11206 : Covered 11206 11207 :=
  one (certified_pair (j:=11206) (d:=279) p2009728619 p2009729177 (by decide +kernel))
private theorem p185947 : Nat.Prime 185947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1823 .nil)))) (by decide +kernel)
private theorem p2010087071 : Nat.Prime 2010087071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (23, 1), (47, 1), (185947, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p47 (.cons p185947 .nil))))) (by decide +kernel)
private theorem p1986253 : Nat.Prime 1986253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (103, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1607 .nil)))) (by decide +kernel)
private theorem p2010088037 : Nat.Prime 2010088037 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1), (1986253, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p1986253 .nil)))) (by decide +kernel)
private theorem row11207 : Covered 11207 11208 :=
  one (certified_pair (j:=11207) (d:=483) p2010087071 p2010088037 (by decide +kernel))
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p55845707 : Nat.Prime 55845707 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (67, 1), (2053, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p67 (.cons p2053 .nil))))) (by decide +kernel)
private theorem p2010445453 : Nat.Prime 2010445453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (55845707, 1)]) (.cons p2 (.cons p3 (.cons p55845707 .nil))) (by decide +kernel)
private theorem p127163 : Nat.Prime 127163 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p293 .nil)))) (by decide +kernel)
private theorem p2010447031 : Nat.Prime 2010447031 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (31, 1), (127163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p127163 .nil)))))) (by decide +kernel)
private theorem row11208 : Covered 11208 11209 :=
  one (certified_pair (j:=11208) (d:=789) p2010445453 p2010447031 (by decide +kernel))
private theorem p2010804221 : Nat.Prime 2010804221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (37, 1), (739, 1), (3677, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p739 (.cons p3677 .nil))))) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p31181 : Nat.Prime 31181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p1559 .nil))) (by decide +kernel)
private theorem p374173 : Nat.Prime 374173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31181, 1)]) (.cons p2 (.cons p3 (.cons p31181 .nil))) (by decide +kernel)
private theorem p2010805703 : Nat.Prime 2010805703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2687, 1), (374173, 1)]) (.cons p2 (.cons p2687 (.cons p374173 .nil))) (by decide +kernel)
private theorem row11209 : Covered 11209 11210 :=
  one (certified_pair (j:=11209) (d:=741) p2010804221 p2010805703 (by decide +kernel))
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1005581639 : Nat.Prime 1005581639 :=
  certified_prime (a:=29) (f:=[(2, 1), (47, 1), (3229, 1), (3313, 1)]) (.cons p2 (.cons p47 (.cons p3229 (.cons p3313 .nil)))) (by decide +kernel)
private theorem p2011163279 : Nat.Prime 2011163279 :=
  certified_prime (a:=11) (f:=[(2, 1), (1005581639, 1)]) (.cons p2 (.cons p1005581639 .nil)) (by decide +kernel)
private theorem p133013 : Nat.Prime 133013 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (3023, 1)]) (.cons p2 (.cons p11 (.cons p3023 .nil))) (by decide +kernel)
private theorem p266027 : Nat.Prime 266027 :=
  certified_prime (a:=2) (f:=[(2, 1), (133013, 1)]) (.cons p2 (.cons p133013 .nil)) (by decide +kernel)
private theorem p71827291 : Nat.Prime 71827291 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (266027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p266027 .nil)))) (by decide +kernel)
private theorem p2011164149 : Nat.Prime 2011164149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (71827291, 1)]) (.cons p2 (.cons p7 (.cons p71827291 .nil))) (by decide +kernel)
private theorem row11210 : Covered 11210 11211 :=
  one (certified_pair (j:=11210) (d:=435) p2011163279 p2011164149 (by decide +kernel))
private theorem p113761 : Nat.Prime 113761 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p2011522003 : Nat.Prime 2011522003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (421, 1), (113761, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 (.cons p113761 .nil))))) (by decide +kernel)
private theorem p9413 : Nat.Prime 9413 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p181 .nil))) (by decide +kernel)
private theorem p790693 : Nat.Prime 790693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (9413, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9413 .nil)))) (by decide +kernel)
private theorem p2011522993 : Nat.Prime 2011522993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (53, 1), (790693, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p790693 .nil)))) (by decide +kernel)
private theorem row11211 : Covered 11211 11212 :=
  one (certified_pair (j:=11211) (d:=495) p2011522003 p2011522993 (by decide +kernel))
private theorem p27187577 : Nat.Prime 27187577 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (197, 1), (1327, 1)]) (.cons p2 (.cons p13 (.cons p197 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p2011880699 : Nat.Prime 2011880699 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (27187577, 1)]) (.cons p2 (.cons p37 (.cons p27187577 .nil))) (by decide +kernel)
private theorem p47459 : Nat.Prime 47459 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (389, 1)]) (.cons p2 (.cons p61 (.cons p389 .nil))) (by decide +kernel)
private theorem p2011881929 : Nat.Prime 2011881929 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (757, 1), (47459, 1)]) (.cons p2 (.cons p7 (.cons p757 (.cons p47459 .nil)))) (by decide +kernel)
private theorem row11212 : Covered 11212 11213 :=
  one (certified_pair (j:=11212) (d:=615) p2011880699 p2011881929 (by decide +kernel))
private theorem p11321 : Nat.Prime 11321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p283 .nil))) (by decide +kernel)
private theorem p6249193 : Nat.Prime 6249193 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (11321, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p11321 .nil)))) (by decide +kernel)
private theorem p2012240147 : Nat.Prime 2012240147 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (6249193, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p6249193 .nil)))) (by decide +kernel)
private theorem p125765011 : Nat.Prime 125765011 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (89, 1), (2243, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 (.cons p2243 .nil)))))) (by decide +kernel)
private theorem p2012240177 : Nat.Prime 2012240177 :=
  certified_prime (a:=3) (f:=[(2, 4), (125765011, 1)]) (.cons p2 (.cons p125765011 .nil)) (by decide +kernel)
private theorem row11213 : Covered 11213 11214 :=
  one (certified_pair (j:=11213) (d:=15) p2012240147 p2012240177 (by decide +kernel))
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2012598277 : Nat.Prime 2012598277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (37, 1), (83, 1), (4201, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p83 (.cons p4201 .nil)))))) (by decide +kernel)
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p61991 : Nat.Prime 61991 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (6199, 1)]) (.cons p2 (.cons p5 (.cons p6199 .nil))) (by decide +kernel)
private theorem p2012599807 : Nat.Prime 2012599807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (773, 1), (61991, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p773 (.cons p61991 .nil))))) (by decide +kernel)
private theorem row11214 : Covered 11214 11215 :=
  one (certified_pair (j:=11214) (d:=765) p2012598277 p2012599807 (by decide +kernel))
private theorem p59467 : Nat.Prime 59467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2012957951 : Nat.Prime 2012957951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (677, 1), (59467, 1)]) (.cons p2 (.cons p5 (.cons p677 (.cons p59467 .nil)))) (by decide +kernel)
private theorem p22433 : Nat.Prime 22433 :=
  certified_prime (a:=3) (f:=[(2, 5), (701, 1)]) (.cons p2 (.cons p701 .nil)) (by decide +kernel)
private theorem p2012957957 : Nat.Prime 2012957957 :=
  certified_prime (a:=2) (f:=[(2, 2), (22433, 2)]) (.cons p2 (.cons p22433 .nil)) (by decide +kernel)
private theorem row11215 : Covered 11215 11216 :=
  one (certified_pair (j:=11215) (d:=3) p2012957951 p2012957957 (by decide +kernel))
private theorem p2013316709 : Nat.Prime 2013316709 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (59, 1), (107, 1), (6133, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p107 (.cons p6133 .nil))))) (by decide +kernel)
private theorem p18043 : Nat.Prime 18043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p97 .nil)))) (by decide +kernel)
private theorem p288689 : Nat.Prime 288689 :=
  certified_prime (a:=3) (f:=[(2, 4), (18043, 1)]) (.cons p2 (.cons p18043 .nil)) (by decide +kernel)
private theorem p2013317087 : Nat.Prime 2013317087 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (317, 1), (288689, 1)]) (.cons p2 (.cons p11 (.cons p317 (.cons p288689 .nil)))) (by decide +kernel)
private theorem row11216 : Covered 11216 11217 :=
  one (certified_pair (j:=11216) (d:=189) p2013316709 p2013317087 (by decide +kernel))
private theorem p335612611 : Nat.Prime 335612611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (461, 1), (8089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 (.cons p8089 .nil))))) (by decide +kernel)
private theorem p2013675667 : Nat.Prime 2013675667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (335612611, 1)]) (.cons p2 (.cons p3 (.cons p335612611 .nil))) (by decide +kernel)
private theorem p645409 : Nat.Prime 645409 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 5), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p2013676081 : Nat.Prime 2013676081 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (645409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p645409 .nil))))) (by decide +kernel)
private theorem row11217 : Covered 11217 11218 :=
  one (certified_pair (j:=11217) (d:=207) p2013675667 p2013676081 (by decide +kernel))
private theorem p42989 : Nat.Prime 42989 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (977, 1)]) (.cons p2 (.cons p11 (.cons p977 .nil))) (by decide +kernel)
private theorem p2014034651 : Nat.Prime 2014034651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (937, 1), (42989, 1)]) (.cons p2 (.cons p5 (.cons p937 (.cons p42989 .nil)))) (by decide +kernel)
private theorem p6473 : Nat.Prime 6473 :=
  certified_prime (a:=3) (f:=[(2, 3), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p2014035113 : Nat.Prime 2014035113 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (89, 1), (6473, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p89 (.cons p6473 .nil))))) (by decide +kernel)
private theorem row11218 : Covered 11218 11219 :=
  one (certified_pair (j:=11218) (d:=231) p2014034651 p2014035113 (by decide +kernel))
private theorem p8255711 : Nat.Prime 8255711 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (17, 1), (48563, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p48563 .nil)))) (by decide +kernel)
private theorem p16511423 : Nat.Prime 16511423 :=
  certified_prime (a:=5) (f:=[(2, 1), (8255711, 1)]) (.cons p2 (.cons p8255711 .nil)) (by decide +kernel)
private theorem p2014393607 : Nat.Prime 2014393607 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (16511423, 1)]) (.cons p2 (.cons p61 (.cons p16511423 .nil))) (by decide +kernel)
private theorem p7159 : Nat.Prime 7159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p1193 .nil))) (by decide +kernel)
private theorem p85909 : Nat.Prime 85909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7159, 1)]) (.cons p2 (.cons p3 (.cons p7159 .nil))) (by decide +kernel)
private theorem p503598559 : Nat.Prime 503598559 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (977, 1), (85909, 1)]) (.cons p2 (.cons p3 (.cons p977 (.cons p85909 .nil)))) (by decide +kernel)
private theorem p2014394237 : Nat.Prime 2014394237 :=
  certified_prime (a:=2) (f:=[(2, 2), (503598559, 1)]) (.cons p2 (.cons p503598559 .nil)) (by decide +kernel)
private theorem row11219 : Covered 11219 11220 :=
  one (certified_pair (j:=11219) (d:=315) p2014393607 p2014394237 (by decide +kernel))
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p335792113 : Nat.Prime 335792113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1871, 1), (3739, 1)]) (.cons p2 (.cons p3 (.cons p1871 (.cons p3739 .nil)))) (by decide +kernel)
private theorem p2014752679 : Nat.Prime 2014752679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (335792113, 1)]) (.cons p2 (.cons p3 (.cons p335792113 .nil))) (by decide +kernel)
private theorem p17491 : Nat.Prime 17491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 .nil))))) (by decide +kernel)
private theorem p2014753309 : Nat.Prime 2014753309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (331, 1), (17491, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p331 (.cons p17491 .nil))))) (by decide +kernel)
private theorem row11220 : Covered 11220 11221 :=
  one (certified_pair (j:=11220) (d:=315) p2014752679 p2014753309 (by decide +kernel))
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p2015111843 : Nat.Prime 2015111843 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1), (193, 1), (4657, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p193 (.cons p4657 .nil))))) (by decide +kernel)
private theorem p154723 : Nat.Prime 154723 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (107, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p241 .nil)))) (by decide +kernel)
private theorem p2015112353 : Nat.Prime 2015112353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (37, 1), (154723, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p154723 .nil)))) (by decide +kernel)
private theorem row11221 : Covered 11221 11222 :=
  one (certified_pair (j:=11221) (d:=255) p2015111843 p2015112353 (by decide +kernel))
private theorem p14819641 : Nat.Prime 14819641 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (103, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p2015471177 : Nat.Prime 2015471177 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (14819641, 1)]) (.cons p2 (.cons p17 (.cons p14819641 .nil))) (by decide +kernel)
private theorem p992843 : Nat.Prime 992843 :=
  certified_prime (a:=2) (f:=[(2, 1), (467, 1), (1063, 1)]) (.cons p2 (.cons p467 (.cons p1063 .nil))) (by decide +kernel)
private theorem p2015471291 : Nat.Prime 2015471291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (992843, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p992843 .nil))))) (by decide +kernel)
private theorem row11222 : Covered 11222 11223 :=
  one (certified_pair (j:=11222) (d:=57) p2015471177 p2015471291 (by decide +kernel))
private theorem p1199899 : Nat.Prime 1199899 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (89, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 (.cons p107 .nil))))) (by decide +kernel)
private theorem p2015830321 : Nat.Prime 2015830321 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (1199899, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1199899 .nil))))) (by decide +kernel)
private theorem p15907 : Nat.Prime 15907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p241 .nil)))) (by decide +kernel)
private theorem p21121 : Nat.Prime 21121 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2015830483 : Nat.Prime 2015830483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (15907, 1), (21121, 1)]) (.cons p2 (.cons p3 (.cons p15907 (.cons p21121 .nil)))) (by decide +kernel)
private theorem row11223 : Covered 11223 11224 :=
  one (certified_pair (j:=11223) (d:=81) p2015830321 p2015830483 (by decide +kernel))
private theorem p229739 : Nat.Prime 229739 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (233, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p233 .nil)))) (by decide +kernel)
private theorem p1008094733 : Nat.Prime 1008094733 :=
  certified_prime (a:=2) (f:=[(2, 2), (1097, 1), (229739, 1)]) (.cons p2 (.cons p1097 (.cons p229739 .nil))) (by decide +kernel)
private theorem p2016189467 : Nat.Prime 2016189467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1008094733, 1)]) (.cons p2 (.cons p1008094733 .nil)) (by decide +kernel)
private theorem p35911 : Nat.Prime 35911 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p790043 : Nat.Prime 790043 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (35911, 1)]) (.cons p2 (.cons p11 (.cons p35911 .nil))) (by decide +kernel)
private theorem p2016189737 : Nat.Prime 2016189737 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (29, 1), (790043, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p790043 .nil)))) (by decide +kernel)
private theorem row11224 : Covered 11224 11225 :=
  one (certified_pair (j:=11224) (d:=135) p2016189467 p2016189737 (by decide +kernel))
private theorem p192529 : Nat.Prime 192529 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 2), (7, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 .nil)))) (by decide +kernel)
private theorem p2016548747 : Nat.Prime 2016548747 :=
  certified_prime (a:=2) (f:=[(2, 1), (5237, 1), (192529, 1)]) (.cons p2 (.cons p5237 (.cons p192529 .nil))) (by decide +kernel)
private theorem p2016548921 : Nat.Prime 2016548921 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (23, 1), (41, 1), (193, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 (.cons p193 (.cons p277 .nil)))))) (by decide +kernel)
private theorem row11225 : Covered 11225 11226 :=
  one (certified_pair (j:=11225) (d:=87) p2016548747 p2016548921 (by decide +kernel))
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p2016908059 : Nat.Prime 2016908059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (3517, 1), (8689, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3517 (.cons p8689 .nil))))) (by decide +kernel)
private theorem p28012613 : Nat.Prime 28012613 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (197, 1), (1871, 1)]) (.cons p2 (.cons p19 (.cons p197 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p2016908137 : Nat.Prime 2016908137 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (28012613, 1)]) (.cons p2 (.cons p3 (.cons p28012613 .nil))) (by decide +kernel)
private theorem row11226 : Covered 11226 11227 :=
  one (certified_pair (j:=11226) (d:=39) p2016908059 p2016908137 (by decide +kernel))
private theorem p15517441 : Nat.Prime 15517441 :=
  certified_prime (a:=51) (f:=[(2, 8), (3, 3), (5, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p449 .nil)))) (by decide +kernel)
private theorem p2017267331 : Nat.Prime 2017267331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (15517441, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p15517441 .nil)))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p2017267457 : Nat.Prime 2017267457 :=
  certified_prime (a:=3) (f:=[(2, 8), (1733, 1), (4547, 1)]) (.cons p2 (.cons p1733 (.cons p4547 .nil))) (by decide +kernel)
private theorem row11227 : Covered 11227 11228 :=
  one (certified_pair (j:=11227) (d:=63) p2017267331 p2017267457 (by decide +kernel))
private theorem p6265921 : Nat.Prime 6265921 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (61, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p107 .nil))))) (by decide +kernel)
private theorem p2017626563 : Nat.Prime 2017626563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (6265921, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p6265921 .nil)))) (by decide +kernel)
private theorem p2017626881 : Nat.Prime 2017626881 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (71, 1), (149, 2)]) (.cons p2 (.cons p5 (.cons p71 (.cons p149 .nil)))) (by decide +kernel)
private theorem row11228 : Covered 11228 11229 :=
  one (certified_pair (j:=11228) (d:=159) p2017626563 p2017626881 (by decide +kernel))
private theorem p1006979 : Nat.Prime 1006979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (4231, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p4231 .nil)))) (by decide +kernel)
private theorem p2017985917 : Nat.Prime 2017985917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (167, 1), (1006979, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p1006979 .nil)))) (by decide +kernel)
private theorem p66653 : Nat.Prime 66653 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (877, 1)]) (.cons p2 (.cons p19 (.cons p877 .nil))) (by decide +kernel)
private theorem p112110347 : Nat.Prime 112110347 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 2), (66653, 1)]) (.cons p2 (.cons p29 (.cons p66653 .nil))) (by decide +kernel)
private theorem p2017986247 : Nat.Prime 2017986247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (112110347, 1)]) (.cons p2 (.cons p3 (.cons p112110347 .nil))) (by decide +kernel)
private theorem row11229 : Covered 11229 11230 :=
  one (certified_pair (j:=11229) (d:=165) p2017985917 p2017986247 (by decide +kernel))
private theorem p152443 : Nat.Prime 152443 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p2018345321 : Nat.Prime 2018345321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (331, 1), (152443, 1)]) (.cons p2 (.cons p5 (.cons p331 (.cons p152443 .nil)))) (by decide +kernel)
private theorem p2018345627 : Nat.Prime 2018345627 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (347, 1), (419, 1), (631, 1)]) (.cons p2 (.cons p11 (.cons p347 (.cons p419 (.cons p631 .nil))))) (by decide +kernel)
private theorem row11230 : Covered 11230 11231 :=
  one (certified_pair (j:=11230) (d:=153) p2018345321 p2018345627 (by decide +kernel))
private theorem p19410623 : Nat.Prime 19410623 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (241, 1), (523, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p241 (.cons p523 .nil))))) (by decide +kernel)
private theorem p38821247 : Nat.Prime 38821247 :=
  certified_prime (a:=5) (f:=[(2, 1), (19410623, 1)]) (.cons p2 (.cons p19410623 .nil)) (by decide +kernel)
private theorem p1009352423 : Nat.Prime 1009352423 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (38821247, 1)]) (.cons p2 (.cons p13 (.cons p38821247 .nil))) (by decide +kernel)
private theorem p2018704847 : Nat.Prime 2018704847 :=
  certified_prime (a:=5) (f:=[(2, 1), (1009352423, 1)]) (.cons p2 (.cons p1009352423 .nil)) (by decide +kernel)
private theorem p38821249 : Nat.Prime 38821249 :=
  certified_prime (a:=35) (f:=[(2, 7), (3, 3), (47, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p239 .nil)))) (by decide +kernel)
private theorem p2018704949 : Nat.Prime 2018704949 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (38821249, 1)]) (.cons p2 (.cons p13 (.cons p38821249 .nil))) (by decide +kernel)
private theorem row11231 : Covered 11231 11232 :=
  one (certified_pair (j:=11231) (d:=51) p2018704847 p2018704949 (by decide +kernel))
private theorem p2019064321 : Nat.Prime 2019064321 :=
  certified_prime (a:=33) (f:=[(2, 9), (3, 4), (5, 1), (7, 1), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p346561 : Nat.Prime 346561 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 1), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2019064387 : Nat.Prime 2019064387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (971, 1), (346561, 1)]) (.cons p2 (.cons p3 (.cons p971 (.cons p346561 .nil)))) (by decide +kernel)
private theorem row11232 : Covered 11232 11233 :=
  one (certified_pair (j:=11232) (d:=33) p2019064321 p2019064387 (by decide +kernel))
private theorem p2893157 : Nat.Prime 2893157 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (29, 1), (509, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p509 .nil)))) (by decide +kernel)
private theorem p2019423587 : Nat.Prime 2019423587 :=
  certified_prime (a:=2) (f:=[(2, 1), (349, 1), (2893157, 1)]) (.cons p2 (.cons p349 (.cons p2893157 .nil))) (by decide +kernel)
private theorem p61091 : Nat.Prime 61091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p149 .nil)))) (by decide +kernel)
private theorem p2019424097 : Nat.Prime 2019424097 :=
  certified_prime (a:=3) (f:=[(2, 5), (1033, 1), (61091, 1)]) (.cons p2 (.cons p1033 (.cons p61091 .nil))) (by decide +kernel)
private theorem row11233 : Covered 11233 11234 :=
  one (certified_pair (j:=11233) (d:=255) p2019423587 p2019424097 (by decide +kernel))
private theorem p504945799 : Nat.Prime 504945799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (263, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p263 (.cons p2689 .nil)))))) (by decide +kernel)
private theorem p2019783197 : Nat.Prime 2019783197 :=
  certified_prime (a:=2) (f:=[(2, 2), (504945799, 1)]) (.cons p2 (.cons p504945799 .nil)) (by decide +kernel)
private theorem p2416009 : Nat.Prime 2416009 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (73, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p197 .nil))))) (by decide +kernel)
private theorem p1009891763 : Nat.Prime 1009891763 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (2416009, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p2416009 .nil)))) (by decide +kernel)
private theorem p2019783527 : Nat.Prime 2019783527 :=
  certified_prime (a:=5) (f:=[(2, 1), (1009891763, 1)]) (.cons p2 (.cons p1009891763 .nil)) (by decide +kernel)
private theorem row11234 : Covered 11234 11235 :=
  one (certified_pair (j:=11234) (d:=165) p2019783197 p2019783527 (by decide +kernel))
private theorem p495133 : Nat.Prime 495133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p16834523 : Nat.Prime 16834523 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (495133, 1)]) (.cons p2 (.cons p17 (.cons p495133 .nil))) (by decide +kernel)
private theorem p33669047 : Nat.Prime 33669047 :=
  certified_prime (a:=5) (f:=[(2, 1), (16834523, 1)]) (.cons p2 (.cons p16834523 .nil)) (by decide +kernel)
private theorem p2020142821 : Nat.Prime 2020142821 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (33669047, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p33669047 .nil)))) (by decide +kernel)
private theorem p20849 : Nat.Prime 20849 :=
  certified_prime (a:=3) (f:=[(2, 4), (1303, 1)]) (.cons p2 (.cons p1303 .nil)) (by decide +kernel)
private theorem p2020143007 : Nat.Prime 2020143007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (769, 1), (20849, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p769 (.cons p20849 .nil))))) (by decide +kernel)
private theorem row11235 : Covered 11235 11236 :=
  one (certified_pair (j:=11235) (d:=93) p2020142821 p2020143007 (by decide +kernel))
private theorem p2020502333 : Nat.Prime 2020502333 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (139, 1), (193, 1), (991, 1)]) (.cons p2 (.cons p19 (.cons p139 (.cons p193 (.cons p991 .nil))))) (by decide +kernel)
private theorem p6959 : Nat.Prime 6959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p55673 : Nat.Prime 55673 :=
  certified_prime (a:=3) (f:=[(2, 3), (6959, 1)]) (.cons p2 (.cons p6959 .nil)) (by decide +kernel)
private theorem p111347 : Nat.Prime 111347 :=
  certified_prime (a:=2) (f:=[(2, 1), (55673, 1)]) (.cons p2 (.cons p55673 .nil)) (by decide +kernel)
private theorem p2020502663 : Nat.Prime 2020502663 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (211, 1), (111347, 1)]) (.cons p2 (.cons p43 (.cons p211 (.cons p111347 .nil)))) (by decide +kernel)
private theorem row11236 : Covered 11236 11237 :=
  one (certified_pair (j:=11236) (d:=165) p2020502333 p2020502663 (by decide +kernel))
private theorem p1661893 : Nat.Prime 1661893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (37, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 (.cons p197 .nil))))) (by decide +kernel)
private theorem p2020861889 : Nat.Prime 2020861889 :=
  certified_prime (a:=11) (f:=[(2, 6), (19, 1), (1661893, 1)]) (.cons p2 (.cons p19 (.cons p1661893 .nil))) (by decide +kernel)
private theorem p2020862339 : Nat.Prime 2020862339 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (101, 1), (443, 1), (2053, 1)]) (.cons p2 (.cons p11 (.cons p101 (.cons p443 (.cons p2053 .nil))))) (by decide +kernel)
private theorem row11237 : Covered 11237 11238 :=
  one (certified_pair (j:=11237) (d:=225) p2020861889 p2020862339 (by decide +kernel))
private theorem p50833 : Nat.Prime 50833 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (353, 1)]) (.cons p2 (.cons p3 (.cons p353 .nil))) (by decide +kernel)
private theorem p2021221747 : Nat.Prime 2021221747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 2), (50833, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p50833 .nil)))) (by decide +kernel)
private theorem p859363 : Nat.Prime 859363 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 2), (37, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p79 .nil))))) (by decide +kernel)
private theorem p2021221777 : Nat.Prime 2021221777 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (7, 2), (859363, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p859363 .nil)))) (by decide +kernel)
private theorem row11238 : Covered 11238 11239 :=
  one (certified_pair (j:=11238) (d:=15) p2021221747 p2021221777 (by decide +kernel))
private theorem p5623 : Nat.Prime 5623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p101079049 : Nat.Prime 101079049 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (107, 1), (5623, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p5623 .nil))))) (by decide +kernel)
private theorem p1010790491 : Nat.Prime 1010790491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (101079049, 1)]) (.cons p2 (.cons p5 (.cons p101079049 .nil))) (by decide +kernel)
private theorem p2021580983 : Nat.Prime 2021580983 :=
  certified_prime (a:=5) (f:=[(2, 1), (1010790491, 1)]) (.cons p2 (.cons p1010790491 .nil)) (by decide +kernel)
private theorem p26357 : Nat.Prime 26357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (599, 1)]) (.cons p2 (.cons p11 (.cons p599 .nil))) (by decide +kernel)
private theorem p2021581901 : Nat.Prime 2021581901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (13, 1), (59, 1), (26357, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p59 (.cons p26357 .nil))))) (by decide +kernel)
private theorem row11239 : Covered 11239 11240 :=
  one (certified_pair (j:=11239) (d:=459) p2021580983 p2021581901 (by decide +kernel))
private theorem p9067 : Nat.Prime 9067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p2021941001 : Nat.Prime 2021941001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (223, 1), (9067, 1)]) (.cons p2 (.cons p5 (.cons p223 (.cons p9067 .nil)))) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p2021941307 : Nat.Prime 2021941307 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (29, 1), (173, 1), (2617, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p173 (.cons p2617 .nil)))))) (by decide +kernel)
private theorem row11240 : Covered 11240 11241 :=
  one (certified_pair (j:=11240) (d:=153) p2021941001 p2021941307 (by decide +kernel))
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p42131267 : Nat.Prime 42131267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3547, 1), (5939, 1)]) (.cons p2 (.cons p3547 (.cons p5939 .nil))) (by decide +kernel)
private theorem p2022300817 : Nat.Prime 2022300817 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (42131267, 1)]) (.cons p2 (.cons p3 (.cons p42131267 .nil))) (by decide +kernel)
private theorem p511457 : Nat.Prime 511457 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (1453, 1)]) (.cons p2 (.cons p11 (.cons p1453 .nil))) (by decide +kernel)
private theorem p2022300979 : Nat.Prime 2022300979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (659, 1), (511457, 1)]) (.cons p2 (.cons p3 (.cons p659 (.cons p511457 .nil)))) (by decide +kernel)
private theorem row11241 : Covered 11241 11242 :=
  one (certified_pair (j:=11241) (d:=81) p2022300817 p2022300979 (by decide +kernel))
private theorem p21481 : Nat.Prime 21481 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p214811 : Nat.Prime 214811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (21481, 1)]) (.cons p2 (.cons p5 (.cons p21481 .nil))) (by decide +kernel)
private theorem p2022660377 : Nat.Prime 2022660377 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (107, 1), (214811, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p214811 .nil)))) (by decide +kernel)
private theorem p2022660971 : Nat.Prime 2022660971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (29, 1), (653, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p653 (.cons p971 .nil)))))) (by decide +kernel)
private theorem row11242 : Covered 11242 11243 :=
  one (certified_pair (j:=11242) (d:=297) p2022660377 p2022660971 (by decide +kernel))
private theorem p227459 : Nat.Prime 227459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p211 .nil)))) (by decide +kernel)
private theorem p2023020347 : Nat.Prime 2023020347 :=
  certified_prime (a:=2) (f:=[(2, 1), (4447, 1), (227459, 1)]) (.cons p2 (.cons p4447 (.cons p227459 .nil))) (by decide +kernel)
private theorem p63601 : Nat.Prime 63601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p252877577 : Nat.Prime 252877577 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (71, 1), (63601, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p63601 .nil)))) (by decide +kernel)
private theorem p2023020617 : Nat.Prime 2023020617 :=
  certified_prime (a:=3) (f:=[(2, 3), (252877577, 1)]) (.cons p2 (.cons p252877577 .nil)) (by decide +kernel)
private theorem row11243 : Covered 11243 11244 :=
  one (certified_pair (j:=11243) (d:=135) p2023020347 p2023020617 (by decide +kernel))
private theorem p354979 : Nat.Prime 354979 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (13, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p2023380301 : Nat.Prime 2023380301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (354979, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p354979 .nil))))) (by decide +kernel)
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p24169 : Nat.Prime 24169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2023380343 : Nat.Prime 2023380343 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (4651, 1), (24169, 1)]) (.cons p2 (.cons p3 (.cons p4651 (.cons p24169 .nil)))) (by decide +kernel)
private theorem row11244 : Covered 11244 11245 :=
  one (certified_pair (j:=11244) (d:=21) p2023380301 p2023380343 (by decide +kernel))
private theorem p2023740161 : Nat.Prime 2023740161 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (13, 1), (19, 1), (37, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p37 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p29671 : Nat.Prime 29671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p2023740227 : Nat.Prime 2023740227 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (509, 1), (29671, 1)]) (.cons p2 (.cons p67 (.cons p509 (.cons p29671 .nil)))) (by decide +kernel)
private theorem row11245 : Covered 11245 11246 :=
  one (certified_pair (j:=11245) (d:=33) p2023740161 p2023740227 (by decide +kernel))
private theorem p215927 : Nat.Prime 215927 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (1009, 1)]) (.cons p2 (.cons p107 (.cons p1009 .nil))) (by decide +kernel)
private theorem p2024099699 : Nat.Prime 2024099699 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (109, 1), (215927, 1)]) (.cons p2 (.cons p43 (.cons p109 (.cons p215927 .nil)))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p2024100497 : Nat.Prime 2024100497 :=
  certified_prime (a:=5) (f:=[(2, 4), (11, 1), (47, 1), (179, 1), (1367, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p179 (.cons p1367 .nil))))) (by decide +kernel)
private theorem row11246 : Covered 11246 11247 :=
  one (certified_pair (j:=11246) (d:=399) p2024099699 p2024100497 (by decide +kernel))
private theorem p2024458921 : Nat.Prime 2024458921 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 4), (5, 1), (11, 1), (43, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p43 (.cons p1321 .nil)))))) (by decide +kernel)
private theorem p1258993 : Nat.Prime 1258993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p5035973 : Nat.Prime 5035973 :=
  certified_prime (a:=2) (f:=[(2, 2), (1258993, 1)]) (.cons p2 (.cons p1258993 .nil)) (by decide +kernel)
private theorem p2024461147 : Nat.Prime 2024461147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (5035973, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p5035973 .nil)))) (by decide +kernel)
private theorem row11247 : Covered 11247 11248 :=
  one (certified_pair (j:=11247) (d:=1113) p2024458921 p2024461147 (by decide +kernel))
private theorem p9871 : Nat.Prime 9871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p506204623 : Nat.Prime 506204623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (37, 1), (9871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p37 (.cons p9871 .nil)))))) (by decide +kernel)
private theorem p2024818493 : Nat.Prime 2024818493 :=
  certified_prime (a:=2) (f:=[(2, 2), (506204623, 1)]) (.cons p2 (.cons p506204623 .nil)) (by decide +kernel)
private theorem p103837 : Nat.Prime 103837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p509 .nil)))) (by decide +kernel)
private theorem p202482151 : Nat.Prime 202482151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (103837, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p103837 .nil))))) (by decide +kernel)
private theorem p2024821511 : Nat.Prime 2024821511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (202482151, 1)]) (.cons p2 (.cons p5 (.cons p202482151 .nil))) (by decide +kernel)
private theorem row11248 : Covered 11248 11249 :=
  one (certified_pair (j:=11248) (d:=1509) p2024818493 p2024821511 (by decide +kernel))
private theorem p6328687 : Nat.Prime 6328687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (67, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p67 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p25314749 : Nat.Prime 25314749 :=
  certified_prime (a:=2) (f:=[(2, 2), (6328687, 1)]) (.cons p2 (.cons p6328687 .nil)) (by decide +kernel)
private theorem p2025179921 : Nat.Prime 2025179921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (25314749, 1)]) (.cons p2 (.cons p5 (.cons p25314749 .nil))) (by decide +kernel)
private theorem p1101839 : Nat.Prime 1101839 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (23, 1), (1409, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p1409 .nil)))) (by decide +kernel)
private theorem p2025180083 : Nat.Prime 2025180083 :=
  certified_prime (a:=2) (f:=[(2, 1), (919, 1), (1101839, 1)]) (.cons p2 (.cons p919 (.cons p1101839 .nil))) (by decide +kernel)
private theorem row11249 : Covered 11249 11250 :=
  one (certified_pair (j:=11249) (d:=81) p2025179921 p2025180083 (by decide +kernel))
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p63421 : Nat.Prime 63421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p151 .nil))))) (by decide +kernel)
private theorem p2025539899 : Nat.Prime 2025539899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5323, 1), (63421, 1)]) (.cons p2 (.cons p3 (.cons p5323 (.cons p63421 .nil)))) (by decide +kernel)
private theorem p300347 : Nat.Prime 300347 :=
  certified_prime (a:=2) (f:=[(2, 1), (263, 1), (571, 1)]) (.cons p2 (.cons p263 (.cons p571 .nil))) (by decide +kernel)
private theorem p2025540169 : Nat.Prime 2025540169 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (281, 1), (300347, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p300347 .nil)))) (by decide +kernel)
private theorem row11250 : Covered 11250 11251 :=
  one (certified_pair (j:=11250) (d:=135) p2025539899 p2025540169 (by decide +kernel))
private theorem p13241 : Nat.Prime 13241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (331, 1)]) (.cons p2 (.cons p5 (.cons p331 .nil))) (by decide +kernel)
private theorem p2025899483 : Nat.Prime 2025899483 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (677, 1), (13241, 1)]) (.cons p2 (.cons p113 (.cons p677 (.cons p13241 .nil)))) (by decide +kernel)
private theorem p2025900713 : Nat.Prime 2025900713 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (229, 2), (439, 1)]) (.cons p2 (.cons p11 (.cons p229 (.cons p439 .nil)))) (by decide +kernel)
private theorem row11251 : Covered 11251 11252 :=
  one (certified_pair (j:=11251) (d:=615) p2025899483 p2025900713 (by decide +kernel))
private theorem p1038043 : Nat.Prime 1038043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p409 .nil)))) (by decide +kernel)
private theorem p16608689 : Nat.Prime 16608689 :=
  certified_prime (a:=3) (f:=[(2, 4), (1038043, 1)]) (.cons p2 (.cons p1038043 .nil)) (by decide +kernel)
private theorem p2026260059 : Nat.Prime 2026260059 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (16608689, 1)]) (.cons p2 (.cons p61 (.cons p16608689 .nil))) (by decide +kernel)
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p2026260329 : Nat.Prime 2026260329 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (2039, 1), (7307, 1)]) (.cons p2 (.cons p17 (.cons p2039 (.cons p7307 .nil)))) (by decide +kernel)
private theorem row11252 : Covered 11252 11253 :=
  one (certified_pair (j:=11252) (d:=135) p2026260059 p2026260329 (by decide +kernel))
private theorem p2026620151 : Nat.Prime 2026620151 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (17, 1), (167, 1), (4759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p167 (.cons p4759 .nil)))))) (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3247789 : Nat.Prime 3247789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (3041, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p3041 .nil)))) (by decide +kernel)
private theorem p12991157 : Nat.Prime 12991157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3247789, 1)]) (.cons p2 (.cons p3247789 .nil)) (by decide +kernel)
private theorem p2026620493 : Nat.Prime 2026620493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (12991157, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p12991157 .nil)))) (by decide +kernel)
private theorem row11253 : Covered 11253 11254 :=
  one (certified_pair (j:=11253) (d:=171) p2026620151 p2026620493 (by decide +kernel))
private theorem p61487 : Nat.Prime 61487 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (433, 1)]) (.cons p2 (.cons p71 (.cons p433 .nil))) (by decide +kernel)
private theorem p2026980443 : Nat.Prime 2026980443 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (311, 1), (61487, 1)]) (.cons p2 (.cons p53 (.cons p311 (.cons p61487 .nil)))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2026980521 : Nat.Prime 2026980521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (509, 1), (3433, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p509 (.cons p3433 .nil))))) (by decide +kernel)
private theorem row11254 : Covered 11254 11255 :=
  one (certified_pair (j:=11254) (d:=39) p2026980443 p2026980521 (by decide +kernel))
private theorem p5749 : Nat.Prime 5749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p229961 : Nat.Prime 229961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (5749, 1)]) (.cons p2 (.cons p5 (.cons p5749 .nil))) (by decide +kernel)
private theorem p459923 : Nat.Prime 459923 :=
  certified_prime (a:=2) (f:=[(2, 1), (229961, 1)]) (.cons p2 (.cons p229961 .nil)) (by decide +kernel)
private theorem p1013670293 : Nat.Prime 1013670293 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (29, 1), (459923, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p459923 .nil)))) (by decide +kernel)
private theorem p2027340587 : Nat.Prime 2027340587 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013670293, 1)]) (.cons p2 (.cons p1013670293 .nil)) (by decide +kernel)
private theorem p2027340761 : Nat.Prime 2027340761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (103, 1), (263, 1), (1871, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p263 (.cons p1871 .nil))))) (by decide +kernel)
private theorem row11255 : Covered 11255 11256 :=
  one (certified_pair (j:=11255) (d:=87) p2027340587 p2027340761 (by decide +kernel))
private theorem p60859 : Nat.Prime 60859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2027700163 : Nat.Prime 2027700163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (617, 1), (60859, 1)]) (.cons p2 (.cons p3 (.cons p617 (.cons p60859 .nil)))) (by decide +kernel)
private theorem p26669 : Nat.Prime 26669 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (113, 1)]) (.cons p2 (.cons p59 (.cons p113 .nil))) (by decide +kernel)
private theorem p480043 : Nat.Prime 480043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (26669, 1)]) (.cons p2 (.cons p3 (.cons p26669 .nil))) (by decide +kernel)
private theorem p2027701633 : Nat.Prime 2027701633 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (11, 1), (480043, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p480043 .nil)))) (by decide +kernel)
private theorem row11256 : Covered 11256 11257 :=
  one (certified_pair (j:=11256) (d:=735) p2027700163 p2027701633 (by decide +kernel))
private theorem p7723 : Nat.Prime 7723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1560047 : Nat.Prime 1560047 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (7723, 1)]) (.cons p2 (.cons p101 (.cons p7723 .nil))) (by decide +kernel)
private theorem p40561223 : Nat.Prime 40561223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1560047, 1)]) (.cons p2 (.cons p13 (.cons p1560047 .nil))) (by decide +kernel)
private theorem p2028061151 : Nat.Prime 2028061151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (40561223, 1)]) (.cons p2 (.cons p5 (.cons p40561223 .nil))) (by decide +kernel)
private theorem p2028061157 : Nat.Prime 2028061157 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (23, 2), (89, 2)]) (.cons p2 (.cons p11 (.cons p23 (.cons p89 .nil)))) (by decide +kernel)
private theorem row11257 : Covered 11257 11258 :=
  one (certified_pair (j:=11257) (d:=3) p2028061151 p2028061157 (by decide +kernel))
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p47777 : Nat.Prime 47777 :=
  certified_prime (a:=3) (f:=[(2, 5), (1493, 1)]) (.cons p2 (.cons p1493 .nil)) (by decide +kernel)
private theorem p8313199 : Nat.Prime 8313199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (47777, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47777 .nil)))) (by decide +kernel)
private theorem p2028420557 : Nat.Prime 2028420557 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (8313199, 1)]) (.cons p2 (.cons p61 (.cons p8313199 .nil))) (by decide +kernel)
private theorem p193441 : Nat.Prime 193441 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p2028422327 : Nat.Prime 2028422327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (107, 1), (193441, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p193441 .nil)))) (by decide +kernel)
private theorem row11258 : Covered 11258 11259 :=
  one (certified_pair (j:=11258) (d:=885) p2028420557 p2028422327 (by decide +kernel))
private theorem p3635809 : Nat.Prime 3635809 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (11, 2), (313, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p313 .nil)))) (by decide +kernel)
private theorem p2028781423 : Nat.Prime 2028781423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (31, 1), (3635809, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3635809 .nil)))) (by decide +kernel)
private theorem p1127101 : Nat.Prime 1127101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p6762607 : Nat.Prime 6762607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1127101, 1)]) (.cons p2 (.cons p3 (.cons p1127101 .nil))) (by decide +kernel)
private theorem p2028782101 : Nat.Prime 2028782101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (6762607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6762607 .nil)))) (by decide +kernel)
private theorem row11259 : Covered 11259 11260 :=
  one (certified_pair (j:=11259) (d:=339) p2028781423 p2028782101 (by decide +kernel))
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p12899 : Nat.Prime 12899 :=
  certified_prime (a:=2) (f:=[(2, 1), (6449, 1)]) (.cons p2 (.cons p6449 .nil)) (by decide +kernel)
private theorem p15731 : Nat.Prime 15731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2029141691 : Nat.Prime 2029141691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12899, 1), (15731, 1)]) (.cons p2 (.cons p5 (.cons p12899 (.cons p15731 .nil)))) (by decide +kernel)
private theorem p21517 : Nat.Prime 21517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163 .nil)))) (by decide +kernel)
private theorem p602477 : Nat.Prime 602477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (21517, 1)]) (.cons p2 (.cons p7 (.cons p21517 .nil))) (by decide +kernel)
private theorem p2029142537 : Nat.Prime 2029142537 :=
  certified_prime (a:=3) (f:=[(2, 3), (421, 1), (602477, 1)]) (.cons p2 (.cons p421 (.cons p602477 .nil))) (by decide +kernel)
private theorem row11260 : Covered 11260 11261 :=
  one (certified_pair (j:=11260) (d:=423) p2029141691 p2029142537 (by decide +kernel))
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p62903 : Nat.Prime 62903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4493, 1)]) (.cons p2 (.cons p7 (.cons p4493 .nil))) (by decide +kernel)
private theorem p2029502393 : Nat.Prime 2029502393 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (109, 1), (62903, 1)]) (.cons p2 (.cons p37 (.cons p109 (.cons p62903 .nil)))) (by decide +kernel)
private theorem p26261 : Nat.Prime 26261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p2029502603 : Nat.Prime 2029502603 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (2273, 1), (26261, 1)]) (.cons p2 (.cons p17 (.cons p2273 (.cons p26261 .nil)))) (by decide +kernel)
private theorem row11261 : Covered 11261 11262 :=
  one (certified_pair (j:=11261) (d:=105) p2029502393 p2029502603 (by decide +kernel))
private theorem p2029862851 : Nat.Prime 2029862851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (41, 1), (239, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p239 (.cons p1381 .nil)))))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p2029862977 : Nat.Prime 2029862977 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (23, 1), (173, 1), (2657, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p173 (.cons p2657 .nil))))) (by decide +kernel)
private theorem row11262 : Covered 11262 11263 :=
  one (certified_pair (j:=11262) (d:=63) p2029862851 p2029862977 (by decide +kernel))
private theorem p2030223341 : Nat.Prime 2030223341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1), (149, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p149 (.cons p1559 .nil)))))) (by decide +kernel)
private theorem p92282881 : Nat.Prime 92282881 :=
  certified_prime (a:=14) (f:=[(2, 13), (3, 1), (5, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p751 .nil)))) (by decide +kernel)
private theorem p2030223383 : Nat.Prime 2030223383 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (92282881, 1)]) (.cons p2 (.cons p11 (.cons p92282881 .nil))) (by decide +kernel)
private theorem row11263 : Covered 11263 11264 :=
  one (certified_pair (j:=11263) (d:=21) p2030223341 p2030223383 (by decide +kernel))

theorem block10752 : Covered 10752 11264 :=
  (join (join (join (join (join (join (join (join (join row10752 row10753) (join row10754 row10755)) (join (join row10756 row10757) (join row10758 row10759))) (join (join (join row10760 row10761) (join row10762 row10763)) (join (join row10764 row10765) (join row10766 row10767)))) (join (join (join (join row10768 row10769) (join row10770 row10771)) (join (join row10772 row10773) (join row10774 row10775))) (join (join (join row10776 row10777) (join row10778 row10779)) (join (join row10780 row10781) (join row10782 row10783))))) (join (join (join (join (join row10784 row10785) (join row10786 row10787)) (join (join row10788 row10789) (join row10790 row10791))) (join (join (join row10792 row10793) (join row10794 row10795)) (join (join row10796 row10797) (join row10798 row10799)))) (join (join (join (join row10800 row10801) (join row10802 row10803)) (join (join row10804 row10805) (join row10806 row10807))) (join (join (join row10808 row10809) (join row10810 row10811)) (join (join row10812 row10813) (join row10814 row10815)))))) (join (join (join (join (join (join row10816 row10817) (join row10818 row10819)) (join (join row10820 row10821) (join row10822 row10823))) (join (join (join row10824 row10825) (join row10826 row10827)) (join (join row10828 row10829) (join row10830 row10831)))) (join (join (join (join row10832 row10833) (join row10834 row10835)) (join (join row10836 row10837) (join row10838 row10839))) (join (join (join row10840 row10841) (join row10842 row10843)) (join (join row10844 row10845) (join row10846 row10847))))) (join (join (join (join (join row10848 row10849) (join row10850 row10851)) (join (join row10852 row10853) (join row10854 row10855))) (join (join (join row10856 row10857) (join row10858 row10859)) (join (join row10860 row10861) (join row10862 row10863)))) (join (join (join (join row10864 row10865) (join row10866 row10867)) (join (join row10868 row10869) (join row10870 row10871))) (join (join (join row10872 row10873) (join row10874 row10875)) (join (join row10876 row10877) (join row10878 row10879))))))) (join (join (join (join (join (join (join row10880 row10881) (join row10882 row10883)) (join (join row10884 row10885) (join row10886 row10887))) (join (join (join row10888 row10889) (join row10890 row10891)) (join (join row10892 row10893) (join row10894 row10895)))) (join (join (join (join row10896 row10897) (join row10898 row10899)) (join (join row10900 row10901) (join row10902 row10903))) (join (join (join row10904 row10905) (join row10906 row10907)) (join (join row10908 row10909) (join row10910 row10911))))) (join (join (join (join (join row10912 row10913) (join row10914 row10915)) (join (join row10916 row10917) (join row10918 row10919))) (join (join (join row10920 row10921) (join row10922 row10923)) (join (join row10924 row10925) (join row10926 row10927)))) (join (join (join (join row10928 row10929) (join row10930 row10931)) (join (join row10932 row10933) (join row10934 row10935))) (join (join (join row10936 row10937) (join row10938 row10939)) (join (join row10940 row10941) (join row10942 row10943)))))) (join (join (join (join (join (join row10944 row10945) (join row10946 row10947)) (join (join row10948 row10949) (join row10950 row10951))) (join (join (join row10952 row10953) (join row10954 row10955)) (join (join row10956 row10957) (join row10958 row10959)))) (join (join (join (join row10960 row10961) (join row10962 row10963)) (join (join row10964 row10965) (join row10966 row10967))) (join (join (join row10968 row10969) (join row10970 row10971)) (join (join row10972 row10973) (join row10974 row10975))))) (join (join (join (join (join row10976 row10977) (join row10978 row10979)) (join (join row10980 row10981) (join row10982 row10983))) (join (join (join row10984 row10985) (join row10986 row10987)) (join (join row10988 row10989) (join row10990 row10991)))) (join (join (join (join row10992 row10993) (join row10994 row10995)) (join (join row10996 row10997) (join row10998 row10999))) (join (join (join row11000 row11001) (join row11002 row11003)) (join (join row11004 row11005) (join row11006 row11007)))))))) (join (join (join (join (join (join (join (join row11008 row11009) (join row11010 row11011)) (join (join row11012 row11013) (join row11014 row11015))) (join (join (join row11016 row11017) (join row11018 row11019)) (join (join row11020 row11021) (join row11022 row11023)))) (join (join (join (join row11024 row11025) (join row11026 row11027)) (join (join row11028 row11029) (join row11030 row11031))) (join (join (join row11032 row11033) (join row11034 row11035)) (join (join row11036 row11037) (join row11038 row11039))))) (join (join (join (join (join row11040 row11041) (join row11042 row11043)) (join (join row11044 row11045) (join row11046 row11047))) (join (join (join row11048 row11049) (join row11050 row11051)) (join (join row11052 row11053) (join row11054 row11055)))) (join (join (join (join row11056 row11057) (join row11058 row11059)) (join (join row11060 row11061) (join row11062 row11063))) (join (join (join row11064 row11065) (join row11066 row11067)) (join (join row11068 row11069) (join row11070 row11071)))))) (join (join (join (join (join (join row11072 row11073) (join row11074 row11075)) (join (join row11076 row11077) (join row11078 row11079))) (join (join (join row11080 row11081) (join row11082 row11083)) (join (join row11084 row11085) (join row11086 row11087)))) (join (join (join (join row11088 row11089) (join row11090 row11091)) (join (join row11092 row11093) (join row11094 row11095))) (join (join (join row11096 row11097) (join row11098 row11099)) (join (join row11100 row11101) (join row11102 row11103))))) (join (join (join (join (join row11104 row11105) (join row11106 row11107)) (join (join row11108 row11109) (join row11110 row11111))) (join (join (join row11112 row11113) (join row11114 row11115)) (join (join row11116 row11117) (join row11118 row11119)))) (join (join (join (join row11120 row11121) (join row11122 row11123)) (join (join row11124 row11125) (join row11126 row11127))) (join (join (join row11128 row11129) (join row11130 row11131)) (join (join row11132 row11133) (join row11134 row11135))))))) (join (join (join (join (join (join (join row11136 row11137) (join row11138 row11139)) (join (join row11140 row11141) (join row11142 row11143))) (join (join (join row11144 row11145) (join row11146 row11147)) (join (join row11148 row11149) (join row11150 row11151)))) (join (join (join (join row11152 row11153) (join row11154 row11155)) (join (join row11156 row11157) (join row11158 row11159))) (join (join (join row11160 row11161) (join row11162 row11163)) (join (join row11164 row11165) (join row11166 row11167))))) (join (join (join (join (join row11168 row11169) (join row11170 row11171)) (join (join row11172 row11173) (join row11174 row11175))) (join (join (join row11176 row11177) (join row11178 row11179)) (join (join row11180 row11181) (join row11182 row11183)))) (join (join (join (join row11184 row11185) (join row11186 row11187)) (join (join row11188 row11189) (join row11190 row11191))) (join (join (join row11192 row11193) (join row11194 row11195)) (join (join row11196 row11197) (join row11198 row11199)))))) (join (join (join (join (join (join row11200 row11201) (join row11202 row11203)) (join (join row11204 row11205) (join row11206 row11207))) (join (join (join row11208 row11209) (join row11210 row11211)) (join (join row11212 row11213) (join row11214 row11215)))) (join (join (join (join row11216 row11217) (join row11218 row11219)) (join (join row11220 row11221) (join row11222 row11223))) (join (join (join row11224 row11225) (join row11226 row11227)) (join (join row11228 row11229) (join row11230 row11231))))) (join (join (join (join (join row11232 row11233) (join row11234 row11235)) (join (join row11236 row11237) (join row11238 row11239))) (join (join (join row11240 row11241) (join row11242 row11243)) (join (join row11244 row11245) (join row11246 row11247)))) (join (join (join (join row11248 row11249) (join row11250 row11251)) (join (join row11252 row11253) (join row11254 row11255))) (join (join (join row11256 row11257) (join row11258 row11259)) (join (join row11260 row11261) (join row11262 row11263)))))))))

end Erdos470PrimePairs.Finite
