module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p50741 : Nat.Prime 50741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (43, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p944087047 : Nat.Prime 944087047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (443, 1), (50741, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p443 (.cons p50741 .nil))))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p944087101 : Nat.Prime 944087101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (73, 1), (3919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 (.cons p3919 .nil)))))) (by decide +kernel)
private theorem row7680 : Covered 7680 7681 :=
  one (certified_pair (j:=7680) (d:=27) p944087047 p944087101 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p472166399 : Nat.Prime 472166399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (17, 1), (37, 1), (149, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p37 (.cons p149 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p944332799 : Nat.Prime 944332799 :=
  certified_prime (a:=7) (f:=[(2, 1), (472166399, 1)]) (.cons p2 (.cons p472166399 .nil)) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p57163 : Nat.Prime 57163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p4001411 : Nat.Prime 4001411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (57163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p57163 .nil)))) (by decide +kernel)
private theorem p944332997 : Nat.Prime 944332997 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (4001411, 1)]) (.cons p2 (.cons p59 (.cons p4001411 .nil))) (by decide +kernel)
private theorem row7681 : Covered 7681 7682 :=
  one (certified_pair (j:=7681) (d:=99) p944332799 p944332997 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1180723 : Nat.Prime 1180723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (307, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p641 .nil)))) (by decide +kernel)
private theorem p18891569 : Nat.Prime 18891569 :=
  certified_prime (a:=3) (f:=[(2, 4), (1180723, 1)]) (.cons p2 (.cons p1180723 .nil)) (by decide +kernel)
private theorem p944578451 : Nat.Prime 944578451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (18891569, 1)]) (.cons p2 (.cons p5 (.cons p18891569 .nil))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p944579057 : Nat.Prime 944579057 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1), (499, 1), (613, 1)]) (.cons p2 (.cons p193 (.cons p499 (.cons p613 .nil)))) (by decide +kernel)
private theorem row7682 : Covered 7682 7683 :=
  one (certified_pair (j:=7682) (d:=303) p944578451 p944579057 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p29983 : Nat.Prime 29983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p263 .nil)))) (by decide +kernel)
private theorem p944824297 : Nat.Prime 944824297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (101, 1), (29983, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 (.cons p29983 .nil))))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p69431 : Nat.Prime 69431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (53, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p131 .nil)))) (by decide +kernel)
private theorem p138863 : Nat.Prime 138863 :=
  certified_prime (a:=5) (f:=[(2, 1), (69431, 1)]) (.cons p2 (.cons p69431 .nil)) (by decide +kernel)
private theorem p833179 : Nat.Prime 833179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (138863, 1)]) (.cons p2 (.cons p3 (.cons p138863 .nil))) (by decide +kernel)
private theorem p944824987 : Nat.Prime 944824987 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 4), (7, 1), (833179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p833179 .nil)))) (by decide +kernel)
private theorem row7683 : Covered 7683 7684 :=
  one (certified_pair (j:=7683) (d:=345) p944824297 p944824987 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p14813 : Nat.Prime 14813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 2)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p1629431 : Nat.Prime 1629431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (14813, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p14813 .nil)))) (by decide +kernel)
private theorem p3258863 : Nat.Prime 3258863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1629431, 1)]) (.cons p2 (.cons p1629431 .nil)) (by decide +kernel)
private theorem p945070271 : Nat.Prime 945070271 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (29, 1), (3258863, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p3258863 .nil)))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p67121 : Nat.Prime 67121 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (839, 1)]) (.cons p2 (.cons p5 (.cons p839 .nil))) (by decide +kernel)
private theorem p134243 : Nat.Prime 134243 :=
  certified_prime (a:=2) (f:=[(2, 1), (67121, 1)]) (.cons p2 (.cons p67121 .nil)) (by decide +kernel)
private theorem p10739441 : Nat.Prime 10739441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (134243, 1)]) (.cons p2 (.cons p5 (.cons p134243 .nil))) (by decide +kernel)
private theorem p21478883 : Nat.Prime 21478883 :=
  certified_prime (a:=2) (f:=[(2, 1), (10739441, 1)]) (.cons p2 (.cons p10739441 .nil)) (by decide +kernel)
private theorem p945070853 : Nat.Prime 945070853 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (21478883, 1)]) (.cons p2 (.cons p11 (.cons p21478883 .nil))) (by decide +kernel)
private theorem row7684 : Covered 7684 7685 :=
  one (certified_pair (j:=7684) (d:=291) p945070271 p945070853 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p945316301 : Nat.Prime 945316301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (43, 1), (191, 1), (1151, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p191 (.cons p1151 .nil))))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p674263 : Nat.Prime 674263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (47, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p797 .nil)))) (by decide +kernel)
private theorem p945316727 : Nat.Prime 945316727 :=
  certified_prime (a:=5) (f:=[(2, 1), (701, 1), (674263, 1)]) (.cons p2 (.cons p701 (.cons p674263 .nil))) (by decide +kernel)
private theorem row7685 : Covered 7685 7686 :=
  one (certified_pair (j:=7685) (d:=213) p945316301 p945316727 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p16931 : Nat.Prime 16931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1693, 1)]) (.cons p2 (.cons p5 (.cons p1693 .nil))) (by decide +kernel)
private theorem p945562489 : Nat.Prime 945562489 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (13, 1), (179, 1), (16931, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 (.cons p16931 .nil))))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p8669 : Nat.Prime 8669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p197 .nil))) (by decide +kernel)
private theorem p945562507 : Nat.Prime 945562507 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 3), (53, 1), (8669, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p8669 .nil))))) (by decide +kernel)
private theorem row7686 : Covered 7686 7687 :=
  one (certified_pair (j:=7686) (d:=9) p945562489 p945562507 (by decide +kernel))
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p205253 : Nat.Prime 205253 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 2), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p410507 : Nat.Prime 410507 :=
  certified_prime (a:=2) (f:=[(2, 1), (205253, 1)]) (.cons p2 (.cons p205253 .nil)) (by decide +kernel)
private theorem p7389127 : Nat.Prime 7389127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (410507, 1)]) (.cons p2 (.cons p3 (.cons p410507 .nil))) (by decide +kernel)
private theorem p29556509 : Nat.Prime 29556509 :=
  certified_prime (a:=2) (f:=[(2, 2), (7389127, 1)]) (.cons p2 (.cons p7389127 .nil)) (by decide +kernel)
private theorem p945808289 : Nat.Prime 945808289 :=
  certified_prime (a:=3) (f:=[(2, 5), (29556509, 1)]) (.cons p2 (.cons p29556509 .nil)) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p7607 : Nat.Prime 7607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3803, 1)]) (.cons p2 (.cons p3803 .nil)) (by decide +kernel)
private theorem p945808739 : Nat.Prime 945808739 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (83, 1), (107, 1), (7607, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p107 (.cons p7607 .nil))))) (by decide +kernel)
private theorem row7687 : Covered 7687 7688 :=
  one (certified_pair (j:=7687) (d:=225) p945808289 p945808739 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p33787657 : Nat.Prime 33787657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 2), (61, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p157 .nil))))) (by decide +kernel)
private theorem p946054397 : Nat.Prime 946054397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (33787657, 1)]) (.cons p2 (.cons p7 (.cons p33787657 .nil))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1464481 : Nat.Prime 1464481 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 4), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p946054727 : Nat.Prime 946054727 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (1464481, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p1464481 .nil)))) (by decide +kernel)
private theorem row7688 : Covered 7688 7689 :=
  one (certified_pair (j:=7688) (d:=165) p946054397 p946054727 (by decide +kernel))
private theorem p82531 : Nat.Prime 82531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 .nil))))) (by decide +kernel)
private theorem p946300447 : Nat.Prime 946300447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (13, 1), (82531, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p82531 .nil))))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p202201 : Nat.Prime 202201 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 .nil)))) (by decide +kernel)
private theorem p6066031 : Nat.Prime 6066031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (202201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p202201 .nil)))) (by decide +kernel)
private theorem p946300837 : Nat.Prime 946300837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (6066031, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6066031 .nil)))) (by decide +kernel)
private theorem row7689 : Covered 7689 7690 :=
  one (certified_pair (j:=7689) (d:=195) p946300447 p946300837 (by decide +kernel))
private theorem p1820281 : Nat.Prime 1820281 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p197 .nil)))))) (by decide +kernel)
private theorem p946546121 : Nat.Prime 946546121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (1820281, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1820281 .nil)))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p14591 : Nat.Prime 14591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p1459 .nil))) (by decide +kernel)
private theorem p27839629 : Nat.Prime 27839629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (53, 1), (14591, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p14591 .nil)))) (by decide +kernel)
private theorem p946547387 : Nat.Prime 946547387 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (27839629, 1)]) (.cons p2 (.cons p17 (.cons p27839629 .nil))) (by decide +kernel)
private theorem row7690 : Covered 7690 7691 :=
  one (certified_pair (j:=7690) (d:=633) p946546121 p946547387 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p103091 : Nat.Prime 103091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p206183 : Nat.Prime 206183 :=
  certified_prime (a:=5) (f:=[(2, 1), (103091, 1)]) (.cons p2 (.cons p103091 .nil)) (by decide +kernel)
private theorem p2886563 : Nat.Prime 2886563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (206183, 1)]) (.cons p2 (.cons p7 (.cons p206183 .nil))) (by decide +kernel)
private theorem p5773127 : Nat.Prime 5773127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2886563, 1)]) (.cons p2 (.cons p2886563 .nil)) (by decide +kernel)
private theorem p946792829 : Nat.Prime 946792829 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (5773127, 1)]) (.cons p2 (.cons p41 (.cons p5773127 .nil))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p15511 : Nat.Prime 15511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p620441 : Nat.Prime 620441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (15511, 1)]) (.cons p2 (.cons p5 (.cons p15511 .nil))) (by decide +kernel)
private theorem p946792967 : Nat.Prime 946792967 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (109, 1), (620441, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p620441 .nil)))) (by decide +kernel)
private theorem row7691 : Covered 7691 7692 :=
  one (certified_pair (j:=7691) (d:=69) p946792829 p946792967 (by decide +kernel))
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p117353 : Nat.Prime 117353 :=
  certified_prime (a:=3) (f:=[(2, 3), (14669, 1)]) (.cons p2 (.cons p14669 .nil)) (by decide +kernel)
private theorem p947038711 : Nat.Prime 947038711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (269, 1), (117353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 (.cons p117353 .nil))))) (by decide +kernel)
private theorem p72271 : Nat.Prime 72271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 .nil))))) (by decide +kernel)
private theorem p3758093 : Nat.Prime 3758093 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (72271, 1)]) (.cons p2 (.cons p13 (.cons p72271 .nil))) (by decide +kernel)
private theorem p947039437 : Nat.Prime 947039437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (3758093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3758093 .nil)))) (by decide +kernel)
private theorem row7692 : Covered 7692 7693 :=
  one (certified_pair (j:=7692) (d:=363) p947038711 p947039437 (by decide +kernel))
private theorem p5148289 : Nat.Prime 5148289 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (41, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p109 .nil)))) (by decide +kernel)
private theorem p947285177 : Nat.Prime 947285177 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (5148289, 1)]) (.cons p2 (.cons p23 (.cons p5148289 .nil))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p217367 : Nat.Prime 217367 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1), (433, 1)]) (.cons p2 (.cons p251 (.cons p433 .nil))) (by decide +kernel)
private theorem p947285387 : Nat.Prime 947285387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2179, 1), (217367, 1)]) (.cons p2 (.cons p2179 (.cons p217367 .nil))) (by decide +kernel)
private theorem row7693 : Covered 7693 7694 :=
  one (certified_pair (j:=7693) (d:=105) p947285177 p947285387 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p1164043 : Nat.Prime 1164043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (5879, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5879 .nil)))) (by decide +kernel)
private theorem p947531003 : Nat.Prime 947531003 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (1164043, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1164043 .nil)))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p947532041 : Nat.Prime 947532041 :=
  certified_prime (a:=19) (f:=[(2, 3), (5, 1), (7, 1), (13, 1), (163, 1), (1597, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p163 (.cons p1597 .nil)))))) (by decide +kernel)
private theorem row7694 : Covered 7694 7695 :=
  one (certified_pair (j:=7694) (d:=519) p947531003 p947532041 (by decide +kernel))
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p626837 : Nat.Prime 626837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (61, 1), (367, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p367 .nil)))) (by decide +kernel)
private theorem p22566133 : Nat.Prime 22566133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (626837, 1)]) (.cons p2 (.cons p3 (.cons p626837 .nil))) (by decide +kernel)
private theorem p947777587 : Nat.Prime 947777587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (22566133, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p22566133 .nil)))) (by decide +kernel)
private theorem p947778001 : Nat.Prime 947778001 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 3), (13, 1), (29, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p419 .nil)))))) (by decide +kernel)
private theorem row7695 : Covered 7695 7696 :=
  one (certified_pair (j:=7695) (d:=207) p947777587 p947778001 (by decide +kernel))
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p445499 : Nat.Prime 445499 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (7681, 1)]) (.cons p2 (.cons p29 (.cons p7681 .nil))) (by decide +kernel)
private theorem p890999 : Nat.Prime 890999 :=
  certified_prime (a:=7) (f:=[(2, 1), (445499, 1)]) (.cons p2 (.cons p445499 .nil)) (by decide +kernel)
private theorem p948022937 : Nat.Prime 948022937 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (890999, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p890999 .nil)))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p44483 : Nat.Prime 44483 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (967, 1)]) (.cons p2 (.cons p23 (.cons p967 .nil))) (by decide +kernel)
private theorem p266899 : Nat.Prime 266899 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (44483, 1)]) (.cons p2 (.cons p3 (.cons p44483 .nil))) (by decide +kernel)
private theorem p118503157 : Nat.Prime 118503157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (266899, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p266899 .nil)))) (by decide +kernel)
private theorem p474012629 : Nat.Prime 474012629 :=
  certified_prime (a:=2) (f:=[(2, 2), (118503157, 1)]) (.cons p2 (.cons p118503157 .nil)) (by decide +kernel)
private theorem p948025259 : Nat.Prime 948025259 :=
  certified_prime (a:=2) (f:=[(2, 1), (474012629, 1)]) (.cons p2 (.cons p474012629 .nil)) (by decide +kernel)
private theorem row7696 : Covered 7696 7697 :=
  one (certified_pair (j:=7696) (d:=1161) p948022937 p948025259 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p41737 : Nat.Prime 41737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p47 .nil)))) (by decide +kernel)
private theorem p166949 : Nat.Prime 166949 :=
  certified_prime (a:=2) (f:=[(2, 2), (41737, 1)]) (.cons p2 (.cons p41737 .nil)) (by decide +kernel)
private theorem p47413517 : Nat.Prime 47413517 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (166949, 1)]) (.cons p2 (.cons p71 (.cons p166949 .nil))) (by decide +kernel)
private theorem p948270341 : Nat.Prime 948270341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47413517, 1)]) (.cons p2 (.cons p5 (.cons p47413517 .nil))) (by decide +kernel)
private theorem p8466701 : Nat.Prime 8466701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (43, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p43 (.cons p179 .nil))))) (by decide +kernel)
private theorem p67733609 : Nat.Prime 67733609 :=
  certified_prime (a:=3) (f:=[(2, 3), (8466701, 1)]) (.cons p2 (.cons p8466701 .nil)) (by decide +kernel)
private theorem p948270527 : Nat.Prime 948270527 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (67733609, 1)]) (.cons p2 (.cons p7 (.cons p67733609 .nil))) (by decide +kernel)
private theorem row7697 : Covered 7697 7698 :=
  one (certified_pair (j:=7697) (d:=93) p948270341 p948270527 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p79043053 : Nat.Prime 79043053 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (11, 1), (281, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p281 (.cons p2131 .nil))))) (by decide +kernel)
private theorem p948516637 : Nat.Prime 948516637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79043053, 1)]) (.cons p2 (.cons p3 (.cons p79043053 .nil))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p21929 : Nat.Prime 21929 :=
  certified_prime (a:=3) (f:=[(2, 3), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p948516967 : Nat.Prime 948516967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (89, 1), (21929, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p21929 .nil)))) (by decide +kernel)
private theorem row7698 : Covered 7698 7699 :=
  one (certified_pair (j:=7698) (d:=165) p948516637 p948516967 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p3040907 : Nat.Prime 3040907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (277, 1), (499, 1)]) (.cons p2 (.cons p11 (.cons p277 (.cons p499 .nil)))) (by decide +kernel)
private theorem p18245443 : Nat.Prime 18245443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3040907, 1)]) (.cons p2 (.cons p3 (.cons p3040907 .nil))) (by decide +kernel)
private theorem p948763037 : Nat.Prime 948763037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (18245443, 1)]) (.cons p2 (.cons p13 (.cons p18245443 .nil))) (by decide +kernel)
private theorem p139483 : Nat.Prime 139483 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p948763367 : Nat.Prime 948763367 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (179, 1), (139483, 1)]) (.cons p2 (.cons p19 (.cons p179 (.cons p139483 .nil)))) (by decide +kernel)
private theorem row7699 : Covered 7699 7700 :=
  one (certified_pair (j:=7699) (d:=165) p948763037 p948763367 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5081 : Nat.Prime 5081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p127 .nil))) (by decide +kernel)
private theorem p949008857 : Nat.Prime 949008857 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (631, 1), (5081, 1)]) (.cons p2 (.cons p37 (.cons p631 (.cons p5081 .nil)))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p32467 : Nat.Prime 32467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p773 .nil)))) (by decide +kernel)
private theorem p949010411 : Nat.Prime 949010411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (79, 1), (32467, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p79 (.cons p32467 .nil))))) (by decide +kernel)
private theorem row7700 : Covered 7700 7701 :=
  one (certified_pair (j:=7700) (d:=777) p949008857 p949010411 (by decide +kernel))
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p269063 : Nat.Prime 269063 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (4639, 1)]) (.cons p2 (.cons p29 (.cons p4639 .nil))) (by decide +kernel)
private theorem p538127 : Nat.Prime 538127 :=
  certified_prime (a:=5) (f:=[(2, 1), (269063, 1)]) (.cons p2 (.cons p269063 .nil)) (by decide +kernel)
private theorem p949256029 : Nat.Prime 949256029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (538127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p538127 .nil)))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p949256167 : Nat.Prime 949256167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (127, 2), (577, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p127 (.cons p577 .nil))))) (by decide +kernel)
private theorem row7701 : Covered 7701 7702 :=
  one (certified_pair (j:=7701) (d:=69) p949256029 p949256167 (by decide +kernel))
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p36791 : Nat.Prime 36791 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p283 .nil)))) (by decide +kernel)
private theorem p949502129 : Nat.Prime 949502129 :=
  certified_prime (a:=3) (f:=[(2, 4), (1613, 1), (36791, 1)]) (.cons p2 (.cons p1613 (.cons p36791 .nil))) (by decide +kernel)
private theorem p7673 : Nat.Prime 7673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (137, 1)]) (.cons p2 (.cons p7 (.cons p137 .nil))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8839 : Nat.Prime 8839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p949503059 : Nat.Prime 949503059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (7673, 1), (8839, 1)]) (.cons p2 (.cons p7 (.cons p7673 (.cons p8839 .nil)))) (by decide +kernel)
private theorem row7702 : Covered 7702 7703 :=
  one (certified_pair (j:=7702) (d:=465) p949502129 p949503059 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p314903 : Nat.Prime 314903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p271 .nil)))) (by decide +kernel)
private theorem p629807 : Nat.Prime 629807 :=
  certified_prime (a:=5) (f:=[(2, 1), (314903, 1)]) (.cons p2 (.cons p314903 .nil)) (by decide +kernel)
private theorem p949748957 : Nat.Prime 949748957 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (629807, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p629807 .nil)))) (by decide +kernel)
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p21585211 : Nat.Prime 21585211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (173, 1), (4159, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173 (.cons p4159 .nil))))) (by decide +kernel)
private theorem p474874643 : Nat.Prime 474874643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (21585211, 1)]) (.cons p2 (.cons p11 (.cons p21585211 .nil))) (by decide +kernel)
private theorem p949749287 : Nat.Prime 949749287 :=
  certified_prime (a:=5) (f:=[(2, 1), (474874643, 1)]) (.cons p2 (.cons p474874643 .nil)) (by decide +kernel)
private theorem row7703 : Covered 7703 7704 :=
  one (certified_pair (j:=7703) (d:=165) p949748957 p949749287 (by decide +kernel))
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p3166651 : Nat.Prime 3166651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (31, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p227 .nil))))) (by decide +kernel)
private theorem p949995301 : Nat.Prime 949995301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (3166651, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3166651 .nil)))) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p949996063 : Nat.Prime 949996063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (53, 1), (457, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p457 (.cons p2179 .nil))))) (by decide +kernel)
private theorem row7704 : Covered 7704 7705 :=
  one (certified_pair (j:=7704) (d:=381) p949995301 p949996063 (by decide +kernel))
private theorem p10108957 : Nat.Prime 10108957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p43 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p950241959 : Nat.Prime 950241959 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (10108957, 1)]) (.cons p2 (.cons p47 (.cons p10108957 .nil))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p44587 : Nat.Prime 44587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2477, 1)]) (.cons p2 (.cons p3 (.cons p2477 .nil))) (by decide +kernel)
private theorem p267523 : Nat.Prime 267523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (44587, 1)]) (.cons p2 (.cons p3 (.cons p44587 .nil))) (by decide +kernel)
private theorem p1070093 : Nat.Prime 1070093 :=
  certified_prime (a:=2) (f:=[(2, 2), (267523, 1)]) (.cons p2 (.cons p267523 .nil)) (by decide +kernel)
private theorem p237560647 : Nat.Prime 237560647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (1070093, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1070093 .nil)))) (by decide +kernel)
private theorem p950242589 : Nat.Prime 950242589 :=
  certified_prime (a:=2) (f:=[(2, 2), (237560647, 1)]) (.cons p2 (.cons p237560647 .nil)) (by decide +kernel)
private theorem row7705 : Covered 7705 7706 :=
  one (certified_pair (j:=7705) (d:=315) p950241959 p950242589 (by decide +kernel))
private theorem p39607 : Nat.Prime 39607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p41 .nil))))) (by decide +kernel)
private theorem p950488787 : Nat.Prime 950488787 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (71, 1), (39607, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p39607 .nil)))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p25639 : Nat.Prime 25639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4273, 1)]) (.cons p2 (.cons p3 (.cons p4273 .nil))) (by decide +kernel)
private theorem p950489009 : Nat.Prime 950489009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (331, 1), (25639, 1)]) (.cons p2 (.cons p7 (.cons p331 (.cons p25639 .nil)))) (by decide +kernel)
private theorem row7706 : Covered 7706 7707 :=
  one (certified_pair (j:=7706) (d:=111) p950488787 p950489009 (by decide +kernel))
private theorem p451441 : Nat.Prime 451441 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 3), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p950734747 : Nat.Prime 950734747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (13, 1), (451441, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p451441 .nil)))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p1131829 : Nat.Prime 1131829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (257, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p367 .nil)))) (by decide +kernel)
private theorem p950736361 : Nat.Prime 950736361 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (1131829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1131829 .nil))))) (by decide +kernel)
private theorem row7707 : Covered 7707 7708 :=
  one (certified_pair (j:=7707) (d:=807) p950734747 p950736361 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p950982077 : Nat.Prime 950982077 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (389, 1), (5051, 1)]) (.cons p2 (.cons p11 (.cons p389 (.cons p5051 .nil)))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p82651 : Nat.Prime 82651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p950982407 : Nat.Prime 950982407 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (523, 1), (82651, 1)]) (.cons p2 (.cons p11 (.cons p523 (.cons p82651 .nil)))) (by decide +kernel)
private theorem row7708 : Covered 7708 7709 :=
  one (certified_pair (j:=7708) (d:=165) p950982077 p950982407 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p130843 : Nat.Prime 130843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (2423, 1)]) (.cons p2 (.cons p3 (.cons p2423 .nil))) (by decide +kernel)
private theorem p951228611 : Nat.Prime 951228611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (727, 1), (130843, 1)]) (.cons p2 (.cons p5 (.cons p727 (.cons p130843 .nil)))) (by decide +kernel)
private theorem p6689 : Nat.Prime 6689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p951229313 : Nat.Prime 951229313 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (101, 1), (6689, 1)]) (.cons p2 (.cons p11 (.cons p101 (.cons p6689 .nil)))) (by decide +kernel)
private theorem row7709 : Covered 7709 7710 :=
  one (certified_pair (j:=7709) (d:=351) p951228611 p951229313 (by decide +kernel))
private theorem p951475687 : Nat.Prime 951475687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (71, 1), (137, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p71 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p63179 : Nat.Prime 63179 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1019, 1)]) (.cons p2 (.cons p31 (.cons p1019 .nil))) (by decide +kernel)
private theorem p951475741 : Nat.Prime 951475741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (251, 1), (63179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 (.cons p63179 .nil))))) (by decide +kernel)
private theorem row7710 : Covered 7710 7711 :=
  one (certified_pair (j:=7710) (d:=27) p951475687 p951475741 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p237930551 : Nat.Prime 237930551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (13, 1), (107, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p107 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p475861103 : Nat.Prime 475861103 :=
  certified_prime (a:=5) (f:=[(2, 1), (237930551, 1)]) (.cons p2 (.cons p237930551 .nil)) (by decide +kernel)
private theorem p951722207 : Nat.Prime 951722207 :=
  certified_prime (a:=5) (f:=[(2, 1), (475861103, 1)]) (.cons p2 (.cons p475861103 .nil)) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p8539 : Nat.Prime 8539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p237930697 : Nat.Prime 237930697 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 4), (43, 1), (8539, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p8539 .nil)))) (by decide +kernel)
private theorem p951722789 : Nat.Prime 951722789 :=
  certified_prime (a:=2) (f:=[(2, 2), (237930697, 1)]) (.cons p2 (.cons p237930697 .nil)) (by decide +kernel)
private theorem row7711 : Covered 7711 7712 :=
  one (certified_pair (j:=7711) (d:=291) p951722207 p951722789 (by decide +kernel))
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p951968681 : Nat.Prime 951968681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (797, 1), (2297, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p797 (.cons p2297 .nil))))) (by decide +kernel)
private theorem p6337 : Nat.Prime 6337 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2078537 : Nat.Prime 2078537 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (6337, 1)]) (.cons p2 (.cons p41 (.cons p6337 .nil))) (by decide +kernel)
private theorem p951969947 : Nat.Prime 951969947 :=
  certified_prime (a:=2) (f:=[(2, 1), (229, 1), (2078537, 1)]) (.cons p2 (.cons p229 (.cons p2078537 .nil))) (by decide +kernel)
private theorem row7712 : Covered 7712 7713 :=
  one (certified_pair (j:=7712) (d:=633) p951968681 p951969947 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p25247 : Nat.Prime 25247 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (971, 1)]) (.cons p2 (.cons p13 (.cons p971 .nil))) (by decide +kernel)
private theorem p952215853 : Nat.Prime 952215853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (449, 1), (25247, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p449 (.cons p25247 .nil))))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p13903 : Nat.Prime 13903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p331 .nil)))) (by decide +kernel)
private theorem p952216471 : Nat.Prime 952216471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (761, 1), (13903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p761 (.cons p13903 .nil))))) (by decide +kernel)
private theorem row7713 : Covered 7713 7714 :=
  one (certified_pair (j:=7713) (d:=309) p952215853 p952216471 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p431369 : Nat.Prime 431369 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (7703, 1)]) (.cons p2 (.cons p7 (.cons p7703 .nil))) (by decide +kernel)
private theorem p5176429 : Nat.Prime 5176429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (431369, 1)]) (.cons p2 (.cons p3 (.cons p431369 .nil))) (by decide +kernel)
private theorem p952462937 : Nat.Prime 952462937 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (5176429, 1)]) (.cons p2 (.cons p23 (.cons p5176429 .nil))) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p546137 : Nat.Prime 546137 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (3593, 1)]) (.cons p2 (.cons p19 (.cons p3593 .nil))) (by decide +kernel)
private theorem p4369097 : Nat.Prime 4369097 :=
  certified_prime (a:=3) (f:=[(2, 3), (546137, 1)]) (.cons p2 (.cons p546137 .nil)) (by decide +kernel)
private theorem p952463147 : Nat.Prime 952463147 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (4369097, 1)]) (.cons p2 (.cons p109 (.cons p4369097 .nil))) (by decide +kernel)
private theorem row7714 : Covered 7714 7715 :=
  one (certified_pair (j:=7714) (d:=105) p952462937 p952463147 (by decide +kernel))
private theorem p652541 : Nat.Prime 652541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p79 .nil))))) (by decide +kernel)
private theorem p952709861 : Nat.Prime 952709861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (652541, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p652541 .nil)))) (by decide +kernel)
private theorem p23563 : Nat.Prime 23563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p94253 : Nat.Prime 94253 :=
  certified_prime (a:=2) (f:=[(2, 2), (23563, 1)]) (.cons p2 (.cons p23563 .nil)) (by decide +kernel)
private theorem p1319543 : Nat.Prime 1319543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (94253, 1)]) (.cons p2 (.cons p7 (.cons p94253 .nil))) (by decide +kernel)
private theorem p952710047 : Nat.Prime 952710047 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (1319543, 1)]) (.cons p2 (.cons p19 (.cons p1319543 .nil))) (by decide +kernel)
private theorem row7715 : Covered 7715 7716 :=
  one (certified_pair (j:=7715) (d:=93) p952709861 p952710047 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p952956757 : Nat.Prime 952956757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (37, 1), (139, 1), (5147, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p139 (.cons p5147 .nil))))) (by decide +kernel)
private theorem p17981 : Nat.Prime 17981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p952957039 : Nat.Prime 952957039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 2), (73, 1), (17981, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p17981 .nil))))) (by decide +kernel)
private theorem row7716 : Covered 7716 7717 :=
  one (certified_pair (j:=7716) (d:=141) p952956757 p952957039 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p18691 : Nat.Prime 18691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p89 .nil))))) (by decide +kernel)
private theorem p953203619 : Nat.Prime 953203619 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (593, 1), (18691, 1)]) (.cons p2 (.cons p43 (.cons p593 (.cons p18691 .nil)))) (by decide +kernel)
private theorem p273281 : Nat.Prime 273281 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p953204129 : Nat.Prime 953204129 :=
  certified_prime (a:=3) (f:=[(2, 5), (109, 1), (273281, 1)]) (.cons p2 (.cons p109 (.cons p273281 .nil))) (by decide +kernel)
private theorem row7717 : Covered 7717 7718 :=
  one (certified_pair (j:=7717) (d:=255) p953203619 p953204129 (by decide +kernel))
private theorem p7127 : Nat.Prime 7127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p7 (.cons p509 .nil))) (by decide +kernel)
private theorem p476725031 : Nat.Prime 476725031 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (6689, 1), (7127, 1)]) (.cons p2 (.cons p5 (.cons p6689 (.cons p7127 .nil)))) (by decide +kernel)
private theorem p953450063 : Nat.Prime 953450063 :=
  certified_prime (a:=5) (f:=[(2, 1), (476725031, 1)]) (.cons p2 (.cons p476725031 .nil)) (by decide +kernel)
private theorem p794543 : Nat.Prime 794543 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p103 .nil))))) (by decide +kernel)
private theorem p9534517 : Nat.Prime 9534517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (794543, 1)]) (.cons p2 (.cons p3 (.cons p794543 .nil))) (by decide +kernel)
private theorem p953451701 : Nat.Prime 953451701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (9534517, 1)]) (.cons p2 (.cons p5 (.cons p9534517 .nil))) (by decide +kernel)
private theorem row7718 : Covered 7718 7719 :=
  one (certified_pair (j:=7718) (d:=819) p953450063 p953451701 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p140167 : Nat.Prime 140167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p599 .nil)))) (by decide +kernel)
private theorem p841003 : Nat.Prime 841003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (140167, 1)]) (.cons p2 (.cons p3 (.cons p140167 .nil))) (by decide +kernel)
private theorem p953697403 : Nat.Prime 953697403 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 4), (7, 1), (841003, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p841003 .nil)))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p441527 : Nat.Prime 441527 :=
  certified_prime (a:=5) (f:=[(2, 1), (257, 1), (859, 1)]) (.cons p2 (.cons p257 (.cons p859 .nil))) (by decide +kernel)
private theorem p7947487 : Nat.Prime 7947487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (441527, 1)]) (.cons p2 (.cons p3 (.cons p441527 .nil))) (by decide +kernel)
private theorem p953698441 : Nat.Prime 953698441 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (7947487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7947487 .nil)))) (by decide +kernel)
private theorem row7719 : Covered 7719 7720 :=
  one (certified_pair (j:=7719) (d:=519) p953697403 p953698441 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p58153 : Nat.Prime 58153 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (2423, 1)]) (.cons p2 (.cons p3 (.cons p2423 .nil))) (by decide +kernel)
private theorem p348919 : Nat.Prime 348919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (58153, 1)]) (.cons p2 (.cons p3 (.cons p58153 .nil))) (by decide +kernel)
private theorem p953944547 : Nat.Prime 953944547 :=
  certified_prime (a:=2) (f:=[(2, 1), (1367, 1), (348919, 1)]) (.cons p2 (.cons p1367 (.cons p348919 .nil))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p953945441 : Nat.Prime 953945441 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (587, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p587 (.cons p1451 .nil))))) (by decide +kernel)
private theorem row7720 : Covered 7720 7721 :=
  one (certified_pair (j:=7720) (d:=447) p953944547 p953945441 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p2459257 : Nat.Prime 2459257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p954191717 : Nat.Prime 954191717 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (2459257, 1)]) (.cons p2 (.cons p97 (.cons p2459257 .nil))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p238548119 : Nat.Prime 238548119 :=
  certified_prime (a:=17) (f:=[(2, 1), (131, 1), (821, 1), (1109, 1)]) (.cons p2 (.cons p131 (.cons p821 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p477096239 : Nat.Prime 477096239 :=
  certified_prime (a:=7) (f:=[(2, 1), (238548119, 1)]) (.cons p2 (.cons p238548119 .nil)) (by decide +kernel)
private theorem p954192479 : Nat.Prime 954192479 :=
  certified_prime (a:=7) (f:=[(2, 1), (477096239, 1)]) (.cons p2 (.cons p477096239 .nil)) (by decide +kernel)
private theorem row7721 : Covered 7721 7722 :=
  one (certified_pair (j:=7721) (d:=381) p954191717 p954192479 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p13933 : Nat.Prime 13933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p954438367 : Nat.Prime 954438367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (233, 1), (13933, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 (.cons p13933 .nil))))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p954440101 : Nat.Prime 954440101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (419, 1), (2531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p419 (.cons p2531 .nil))))) (by decide +kernel)
private theorem row7722 : Covered 7722 7723 :=
  one (certified_pair (j:=7722) (d:=867) p954438367 p954440101 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p1172833 : Nat.Prime 1172833 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (19, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p643 .nil)))) (by decide +kernel)
private theorem p954686063 : Nat.Prime 954686063 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (37, 1), (1172833, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1172833 .nil)))) (by decide +kernel)
private theorem p6819191 : Nat.Prime 6819191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1), (1597, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p1597 .nil))))) (by decide +kernel)
private theorem p954686741 : Nat.Prime 954686741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (6819191, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6819191 .nil)))) (by decide +kernel)
private theorem row7723 : Covered 7723 7724 :=
  one (certified_pair (j:=7723) (d:=339) p954686063 p954686741 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p80233 : Nat.Prime 80233 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (3343, 1)]) (.cons p2 (.cons p3 (.cons p3343 .nil))) (by decide +kernel)
private theorem p954933167 : Nat.Prime 954933167 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (541, 1), (80233, 1)]) (.cons p2 (.cons p11 (.cons p541 (.cons p80233 .nil)))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p921751 : Nat.Prime 921751 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (5, 3), (1229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p954934037 : Nat.Prime 954934037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (921751, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p921751 .nil)))) (by decide +kernel)
private theorem row7724 : Covered 7724 7725 :=
  one (certified_pair (j:=7724) (d:=435) p954933167 p954934037 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p8053 : Nat.Prime 8053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p32213 : Nat.Prime 32213 :=
  certified_prime (a:=2) (f:=[(2, 2), (8053, 1)]) (.cons p2 (.cons p8053 .nil)) (by decide +kernel)
private theorem p955179877 : Nat.Prime 955179877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (353, 1), (32213, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 (.cons p32213 .nil))))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p246817 : Nat.Prime 246817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (857, 1)]) (.cons p2 (.cons p3 (.cons p857 .nil))) (by decide +kernel)
private theorem p955181791 : Nat.Prime 955181791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (43, 1), (246817, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p246817 .nil))))) (by decide +kernel)
private theorem row7725 : Covered 7725 7726 :=
  one (certified_pair (j:=7725) (d:=957) p955179877 p955181791 (by decide +kernel))
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p34487 : Nat.Prime 34487 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (401, 1)]) (.cons p2 (.cons p43 (.cons p401 .nil))) (by decide +kernel)
private theorem p955427849 : Nat.Prime 955427849 :=
  certified_prime (a:=3) (f:=[(2, 3), (3463, 1), (34487, 1)]) (.cons p2 (.cons p3463 (.cons p34487 .nil))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p955428347 : Nat.Prime 955428347 :=
  certified_prime (a:=2) (f:=[(2, 1), (389, 1), (421, 1), (2917, 1)]) (.cons p2 (.cons p389 (.cons p421 (.cons p2917 .nil)))) (by decide +kernel)
private theorem row7726 : Covered 7726 7727 :=
  one (certified_pair (j:=7726) (d:=249) p955427849 p955428347 (by decide +kernel))
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12967 : Nat.Prime 12967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p2161 .nil))) (by decide +kernel)
private theorem p129671 : Nat.Prime 129671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (12967, 1)]) (.cons p2 (.cons p5 (.cons p12967 .nil))) (by decide +kernel)
private theorem p955675271 : Nat.Prime 955675271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (67, 1), (129671, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 (.cons p129671 .nil))))) (by decide +kernel)
private theorem p6257 : Nat.Prime 6257 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (23, 1)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p150169 : Nat.Prime 150169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (6257, 1)]) (.cons p2 (.cons p3 (.cons p6257 .nil))) (by decide +kernel)
private theorem p955675517 : Nat.Prime 955675517 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (43, 1), (150169, 1)]) (.cons p2 (.cons p37 (.cons p43 (.cons p150169 .nil)))) (by decide +kernel)
private theorem row7727 : Covered 7727 7728 :=
  one (certified_pair (j:=7727) (d:=123) p955675271 p955675517 (by decide +kernel))
private theorem p9547 : Nat.Prime 9547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p955922017 : Nat.Prime 955922017 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (149, 1), (9547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p9547 .nil))))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p603487 : Nat.Prime 603487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2579 .nil)))) (by decide +kernel)
private theorem p53106857 : Nat.Prime 53106857 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (603487, 1)]) (.cons p2 (.cons p11 (.cons p603487 .nil))) (by decide +kernel)
private theorem p955923427 : Nat.Prime 955923427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (53106857, 1)]) (.cons p2 (.cons p3 (.cons p53106857 .nil))) (by decide +kernel)
private theorem row7728 : Covered 7728 7729 :=
  one (certified_pair (j:=7728) (d:=705) p955922017 p955923427 (by decide +kernel))
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p29880307 : Nat.Prime 29880307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (127, 1), (4357, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p4357 .nil)))) (by decide +kernel)
private theorem p478084913 : Nat.Prime 478084913 :=
  certified_prime (a:=3) (f:=[(2, 4), (29880307, 1)]) (.cons p2 (.cons p29880307 .nil)) (by decide +kernel)
private theorem p956169827 : Nat.Prime 956169827 :=
  certified_prime (a:=2) (f:=[(2, 1), (478084913, 1)]) (.cons p2 (.cons p478084913 .nil)) (by decide +kernel)
private theorem p2716393 : Nat.Prime 2716393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p956170337 : Nat.Prime 956170337 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (2716393, 1)]) (.cons p2 (.cons p11 (.cons p2716393 .nil))) (by decide +kernel)
private theorem row7729 : Covered 7729 7730 :=
  one (certified_pair (j:=7729) (d:=255) p956169827 p956170337 (by decide +kernel))
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p20443 : Nat.Prime 20443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p3407 .nil))) (by decide +kernel)
private theorem p81773 : Nat.Prime 81773 :=
  certified_prime (a:=2) (f:=[(2, 2), (20443, 1)]) (.cons p2 (.cons p20443 .nil)) (by decide +kernel)
private theorem p956417009 : Nat.Prime 956417009 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (43, 1), (81773, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p81773 .nil)))) (by decide +kernel)
private theorem p435131 : Nat.Prime 435131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p821 .nil)))) (by decide +kernel)
private theorem p956417939 : Nat.Prime 956417939 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (157, 1), (435131, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p435131 .nil)))) (by decide +kernel)
private theorem row7730 : Covered 7730 7731 :=
  one (certified_pair (j:=7730) (d:=465) p956417009 p956417939 (by decide +kernel))
private theorem p29021 : Nat.Prime 29021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1451, 1)]) (.cons p2 (.cons p5 (.cons p1451 .nil))) (by decide +kernel)
private theorem p58043 : Nat.Prime 58043 :=
  certified_prime (a:=2) (f:=[(2, 1), (29021, 1)]) (.cons p2 (.cons p29021 .nil)) (by decide +kernel)
private theorem p956664727 : Nat.Prime 956664727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (67, 1), (58043, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p67 (.cons p58043 .nil))))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p55633 : Nat.Prime 55633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 .nil)))) (by decide +kernel)
private theorem p956665069 : Nat.Prime 956665069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1433, 1), (55633, 1)]) (.cons p2 (.cons p3 (.cons p1433 (.cons p55633 .nil)))) (by decide +kernel)
private theorem row7731 : Covered 7731 7732 :=
  one (certified_pair (j:=7731) (d:=171) p956664727 p956665069 (by decide +kernel))
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p956912321 : Nat.Prime 956912321 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (13, 1), (17, 1), (1933, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p1933 .nil)))))) (by decide +kernel)
private theorem p8627 : Nat.Prime 8627 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p19 (.cons p227 .nil))) (by decide +kernel)
private theorem p172541 : Nat.Prime 172541 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (8627, 1)]) (.cons p2 (.cons p5 (.cons p8627 .nil))) (by decide +kernel)
private theorem p956912387 : Nat.Prime 956912387 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (59, 1), (172541, 1)]) (.cons p2 (.cons p47 (.cons p59 (.cons p172541 .nil)))) (by decide +kernel)
private theorem row7732 : Covered 7732 7733 :=
  one (certified_pair (j:=7732) (d:=33) p956912321 p956912387 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p110221 : Nat.Prime 110221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p167 .nil))))) (by decide +kernel)
private theorem p478579583 : Nat.Prime 478579583 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (167, 1), (110221, 1)]) (.cons p2 (.cons p13 (.cons p167 (.cons p110221 .nil)))) (by decide +kernel)
private theorem p957159167 : Nat.Prime 957159167 :=
  certified_prime (a:=5) (f:=[(2, 1), (478579583, 1)]) (.cons p2 (.cons p478579583 .nil)) (by decide +kernel)
private theorem p301753 : Nat.Prime 301753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (11, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p957160517 : Nat.Prime 957160517 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (61, 1), (301753, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p301753 .nil)))) (by decide +kernel)
private theorem row7733 : Covered 7733 7734 :=
  one (certified_pair (j:=7733) (d:=675) p957159167 p957160517 (by decide +kernel))
private theorem p7919 : Nat.Prime 7919 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (107, 1)]) (.cons p2 (.cons p37 (.cons p107 .nil))) (by decide +kernel)
private theorem p159567851 : Nat.Prime 159567851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (31, 1), (7919, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 (.cons p7919 .nil))))) (by decide +kernel)
private theorem p957407107 : Nat.Prime 957407107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (159567851, 1)]) (.cons p2 (.cons p3 (.cons p159567851 .nil))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p75553 : Nat.Prime 75553 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p957407617 : Nat.Prime 957407617 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (11, 1), (75553, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p75553 .nil)))) (by decide +kernel)
private theorem row7734 : Covered 7734 7735 :=
  one (certified_pair (j:=7734) (d:=255) p957407107 p957407617 (by decide +kernel))
private theorem p9043 : Nat.Prime 9043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1356451 : Nat.Prime 1356451 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 2), (9043, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9043 .nil)))) (by decide +kernel)
private theorem p957654407 : Nat.Prime 957654407 :=
  certified_prime (a:=5) (f:=[(2, 1), (353, 1), (1356451, 1)]) (.cons p2 (.cons p353 (.cons p1356451 .nil))) (by decide +kernel)
private theorem p6553 : Nat.Prime 6553 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7307 : Nat.Prime 7307 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (281, 1)]) (.cons p2 (.cons p13 (.cons p281 .nil))) (by decide +kernel)
private theorem p957655421 : Nat.Prime 957655421 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (6553, 1), (7307, 1)]) (.cons p2 (.cons p5 (.cons p6553 (.cons p7307 .nil)))) (by decide +kernel)
private theorem row7735 : Covered 7735 7736 :=
  one (certified_pair (j:=7735) (d:=507) p957654407 p957655421 (by decide +kernel))
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p2547613 : Nat.Prime 2547613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 5), (2621, 1)]) (.cons p2 (.cons p3 (.cons p2621 .nil))) (by decide +kernel)
private theorem p957902489 : Nat.Prime 957902489 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (2547613, 1)]) (.cons p2 (.cons p47 (.cons p2547613 .nil))) (by decide +kernel)
private theorem p15473 : Nat.Prime 15473 :=
  certified_prime (a:=3) (f:=[(2, 4), (967, 1)]) (.cons p2 (.cons p967 .nil)) (by decide +kernel)
private theorem p43541023 : Nat.Prime 43541023 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (15473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p15473 .nil))))) (by decide +kernel)
private theorem p957902507 : Nat.Prime 957902507 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43541023, 1)]) (.cons p2 (.cons p11 (.cons p43541023 .nil))) (by decide +kernel)
private theorem row7736 : Covered 7736 7737 :=
  one (certified_pair (j:=7736) (d:=9) p957902489 p957902507 (by decide +kernel))
private theorem p26317 : Nat.Prime 26317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p958149337 : Nat.Prime 958149337 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (37, 1), (41, 1), (26317, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 (.cons p26317 .nil))))) (by decide +kernel)
private theorem p95911 : Nat.Prime 95911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p139 .nil))))) (by decide +kernel)
private theorem p958150891 : Nat.Prime 958150891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (37, 1), (95911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p95911 .nil))))) (by decide +kernel)
private theorem row7737 : Covered 7737 7738 :=
  one (certified_pair (j:=7737) (d:=777) p958149337 p958150891 (by decide +kernel))
private theorem p958397621 : Nat.Prime 958397621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (163, 1), (15473, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p163 (.cons p15473 .nil))))) (by decide +kernel)
private theorem p958397903 : Nat.Prime 958397903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (23, 1), (37, 1), (71, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p37 (.cons p71 (.cons p103 .nil))))))) (by decide +kernel)
private theorem row7738 : Covered 7738 7739 :=
  one (certified_pair (j:=7738) (d:=141) p958397621 p958397903 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3687097 : Nat.Prime 3687097 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p1291 .nil))))) (by decide +kernel)
private theorem p479322611 : Nat.Prime 479322611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (3687097, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3687097 .nil)))) (by decide +kernel)
private theorem p958645223 : Nat.Prime 958645223 :=
  certified_prime (a:=5) (f:=[(2, 1), (479322611, 1)]) (.cons p2 (.cons p479322611 .nil)) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p958645661 : Nat.Prime 958645661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (919, 1), (7451, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p919 (.cons p7451 .nil))))) (by decide +kernel)
private theorem row7739 : Covered 7739 7740 :=
  one (certified_pair (j:=7739) (d:=219) p958645223 p958645661 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p5227 : Nat.Prime 5227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p958893151 : Nat.Prime 958893151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (1223, 1), (5227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1223 (.cons p5227 .nil))))) (by decide +kernel)
private theorem p958893157 : Nat.Prime 958893157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (397, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p397 .nil)))) (by decide +kernel)
private theorem row7740 : Covered 7740 7741 :=
  one (certified_pair (j:=7740) (d:=3) p958893151 p958893157 (by decide +kernel))
private theorem p2305627 : Nat.Prime 2305627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (149, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p2579 .nil)))) (by decide +kernel)
private theorem p36890033 : Nat.Prime 36890033 :=
  certified_prime (a:=3) (f:=[(2, 4), (2305627, 1)]) (.cons p2 (.cons p2305627 .nil)) (by decide +kernel)
private theorem p959140859 : Nat.Prime 959140859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (36890033, 1)]) (.cons p2 (.cons p13 (.cons p36890033 .nil))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p249257 : Nat.Prime 249257 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (4451, 1)]) (.cons p2 (.cons p7 (.cons p4451 .nil))) (by decide +kernel)
private theorem p959140937 : Nat.Prime 959140937 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (37, 1), (249257, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p249257 .nil)))) (by decide +kernel)
private theorem row7741 : Covered 7741 7742 :=
  one (certified_pair (j:=7741) (d:=39) p959140859 p959140937 (by decide +kernel))
private theorem p922489 : Nat.Prime 922489 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p119923571 : Nat.Prime 119923571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (922489, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p922489 .nil)))) (by decide +kernel)
private theorem p959388569 : Nat.Prime 959388569 :=
  certified_prime (a:=3) (f:=[(2, 3), (119923571, 1)]) (.cons p2 (.cons p119923571 .nil)) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11689 : Nat.Prime 11689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p487 .nil))) (by decide +kernel)
private theorem p397427 : Nat.Prime 397427 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (11689, 1)]) (.cons p2 (.cons p17 (.cons p11689 .nil))) (by decide +kernel)
private theorem p959388779 : Nat.Prime 959388779 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (71, 1), (397427, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p397427 .nil)))) (by decide +kernel)
private theorem row7742 : Covered 7742 7743 :=
  one (certified_pair (j:=7742) (d:=105) p959388569 p959388779 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p624763 : Nat.Prime 624763 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (61, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p569 .nil)))) (by decide +kernel)
private theorem p9996209 : Nat.Prime 9996209 :=
  certified_prime (a:=3) (f:=[(2, 4), (624763, 1)]) (.cons p2 (.cons p624763 .nil)) (by decide +kernel)
private theorem p19992419 : Nat.Prime 19992419 :=
  certified_prime (a:=2) (f:=[(2, 1), (9996209, 1)]) (.cons p2 (.cons p9996209 .nil)) (by decide +kernel)
private theorem p39984839 : Nat.Prime 39984839 :=
  certified_prime (a:=11) (f:=[(2, 1), (19992419, 1)]) (.cons p2 (.cons p19992419 .nil)) (by decide +kernel)
private theorem p959636137 : Nat.Prime 959636137 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (39984839, 1)]) (.cons p2 (.cons p3 (.cons p39984839 .nil))) (by decide +kernel)
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p53313157 : Nat.Prime 53313157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (17, 1), (6701, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p6701 .nil))))) (by decide +kernel)
private theorem p959636827 : Nat.Prime 959636827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (53313157, 1)]) (.cons p2 (.cons p3 (.cons p53313157 .nil))) (by decide +kernel)
private theorem row7743 : Covered 7743 7744 :=
  one (certified_pair (j:=7743) (d:=345) p959636137 p959636827 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p43991 : Nat.Prime 43991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (53, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p83 .nil)))) (by decide +kernel)
private theorem p479941811 : Nat.Prime 479941811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1091, 1), (43991, 1)]) (.cons p2 (.cons p5 (.cons p1091 (.cons p43991 .nil)))) (by decide +kernel)
private theorem p959883623 : Nat.Prime 959883623 :=
  certified_prime (a:=5) (f:=[(2, 1), (479941811, 1)]) (.cons p2 (.cons p479941811 .nil)) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p959885021 : Nat.Prime 959885021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (61, 1), (137, 1), (5743, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p137 (.cons p5743 .nil))))) (by decide +kernel)
private theorem row7744 : Covered 7744 7745 :=
  one (certified_pair (j:=7744) (d:=699) p959883623 p959885021 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p2840627 : Nat.Prime 2840627 :=
  certified_prime (a:=2) (f:=[(2, 1), (1039, 1), (1367, 1)]) (.cons p2 (.cons p1039 (.cons p1367 .nil))) (by decide +kernel)
private theorem p960131927 : Nat.Prime 960131927 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (2840627, 1)]) (.cons p2 (.cons p13 (.cons p2840627 .nil))) (by decide +kernel)
private theorem p8233 : Nat.Prime 8233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p960132461 : Nat.Prime 960132461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 3), (17, 1), (8233, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p8233 .nil))))) (by decide +kernel)
private theorem row7745 : Covered 7745 7746 :=
  one (certified_pair (j:=7745) (d:=267) p960131927 p960132461 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p11839 : Nat.Prime 11839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p1973 .nil))) (by decide +kernel)
private theorem p6156281 : Nat.Prime 6156281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (11839, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p11839 .nil)))) (by decide +kernel)
private theorem p960379837 : Nat.Prime 960379837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (6156281, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6156281 .nil)))) (by decide +kernel)
private theorem p22866199 : Nat.Prime 22866199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (97, 1), (101, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p101 (.cons p389 .nil))))) (by decide +kernel)
private theorem p960380359 : Nat.Prime 960380359 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (22866199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p22866199 .nil)))) (by decide +kernel)
private theorem row7746 : Covered 7746 7747 :=
  one (certified_pair (j:=7746) (d:=261) p960379837 p960380359 (by decide +kernel))
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p41257 : Nat.Prime 41257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p960627989 : Nat.Prime 960627989 :=
  certified_prime (a:=2) (f:=[(2, 2), (5821, 1), (41257, 1)]) (.cons p2 (.cons p5821 (.cons p41257 .nil))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p80039 : Nat.Prime 80039 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (5717, 1)]) (.cons p2 (.cons p7 (.cons p5717 .nil))) (by decide +kernel)
private theorem p960628079 : Nat.Prime 960628079 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (353, 1), (80039, 1)]) (.cons p2 (.cons p17 (.cons p353 (.cons p80039 .nil)))) (by decide +kernel)
private theorem row7747 : Covered 7747 7748 :=
  one (certified_pair (j:=7747) (d:=45) p960627989 p960628079 (by decide +kernel))
private theorem p101081 : Nat.Prime 101081 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (19, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p960875987 : Nat.Prime 960875987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (97, 1), (101081, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p101081 .nil)))) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p18127 : Nat.Prime 18127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p960876017 : Nat.Prime 960876017 :=
  certified_prime (a:=3) (f:=[(2, 4), (3313, 1), (18127, 1)]) (.cons p2 (.cons p3313 (.cons p18127 .nil))) (by decide +kernel)
private theorem row7748 : Covered 7748 7749 :=
  one (certified_pair (j:=7748) (d:=15) p960875987 p960876017 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p1511201 : Nat.Prime 1511201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (1889, 1)]) (.cons p2 (.cons p5 (.cons p1889 .nil))) (by decide +kernel)
private theorem p961123837 : Nat.Prime 961123837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (1511201, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1511201 .nil)))) (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p14593 : Nat.Prime 14593 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p961124167 : Nat.Prime 961124167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3659, 1), (14593, 1)]) (.cons p2 (.cons p3 (.cons p3659 (.cons p14593 .nil)))) (by decide +kernel)
private theorem row7749 : Covered 7749 7750 :=
  one (certified_pair (j:=7749) (d:=165) p961123837 p961124167 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1068191 : Nat.Prime 1068191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (37, 1), (2887, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p2887 .nil)))) (by decide +kernel)
private theorem p96137191 : Nat.Prime 96137191 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 2), (5, 1), (1068191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1068191 .nil)))) (by decide +kernel)
private theorem p961371911 : Nat.Prime 961371911 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (96137191, 1)]) (.cons p2 (.cons p5 (.cons p96137191 .nil))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p192737 : Nat.Prime 192737 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (317, 1)]) (.cons p2 (.cons p19 (.cons p317 .nil))) (by decide +kernel)
private theorem p961372157 : Nat.Prime 961372157 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (43, 1), (192737, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p192737 .nil)))) (by decide +kernel)
private theorem row7750 : Covered 7750 7751 :=
  one (certified_pair (j:=7750) (d:=123) p961371911 p961372157 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p961619537 : Nat.Prime 961619537 :=
  certified_prime (a:=3) (f:=[(2, 4), (103, 1), (709, 1), (823, 1)]) (.cons p2 (.cons p103 (.cons p709 (.cons p823 .nil)))) (by decide +kernel)
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p961620659 : Nat.Prime 961620659 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (53, 1), (251, 1), (769, 1)]) (.cons p2 (.cons p47 (.cons p53 (.cons p251 (.cons p769 .nil))))) (by decide +kernel)
private theorem row7751 : Covered 7751 7752 :=
  one (certified_pair (j:=7751) (d:=561) p961619537 p961620659 (by decide +kernel))
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p5077 : Nat.Prime 5077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p40077839 : Nat.Prime 40077839 :=
  certified_prime (a:=7) (f:=[(2, 1), (3947, 1), (5077, 1)]) (.cons p2 (.cons p3947 (.cons p5077 .nil))) (by decide +kernel)
private theorem p961868137 : Nat.Prime 961868137 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (40077839, 1)]) (.cons p2 (.cons p3 (.cons p40077839 .nil))) (by decide +kernel)
private theorem p20357 : Nat.Prime 20357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (727, 1)]) (.cons p2 (.cons p7 (.cons p727 .nil))) (by decide +kernel)
private theorem p961868251 : Nat.Prime 961868251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 3), (7, 1), (20357, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p20357 .nil))))) (by decide +kernel)
private theorem row7752 : Covered 7752 7753 :=
  one (certified_pair (j:=7752) (d:=57) p961868137 p961868251 (by decide +kernel))
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p35083 : Nat.Prime 35083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1949, 1)]) (.cons p2 (.cons p3 (.cons p1949 .nil))) (by decide +kernel)
private theorem p962116193 : Nat.Prime 962116193 :=
  certified_prime (a:=3) (f:=[(2, 5), (857, 1), (35083, 1)]) (.cons p2 (.cons p857 (.cons p35083 .nil))) (by decide +kernel)
private theorem p15493 : Nat.Prime 15493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p1291 .nil))) (by decide +kernel)
private theorem p836623 : Nat.Prime 836623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (15493, 1)]) (.cons p2 (.cons p3 (.cons p15493 .nil))) (by decide +kernel)
private theorem p962116451 : Nat.Prime 962116451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (23, 1), (836623, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p836623 .nil)))) (by decide +kernel)
private theorem row7753 : Covered 7753 7754 :=
  one (certified_pair (j:=7753) (d:=129) p962116193 p962116451 (by decide +kernel))
private theorem p82141 : Nat.Prime 82141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (37, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p962363957 : Nat.Prime 962363957 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (101, 1), (82141, 1)]) (.cons p2 (.cons p29 (.cons p101 (.cons p82141 .nil)))) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p296843 : Nat.Prime 296843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (13, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p233 .nil)))) (by decide +kernel)
private theorem p962365007 : Nat.Prime 962365007 :=
  certified_prime (a:=5) (f:=[(2, 1), (1621, 1), (296843, 1)]) (.cons p2 (.cons p1621 (.cons p296843 .nil))) (by decide +kernel)
private theorem row7754 : Covered 7754 7755 :=
  one (certified_pair (j:=7754) (d:=525) p962363957 p962365007 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5623 : Nat.Prime 5623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p962612617 : Nat.Prime 962612617 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (1019, 1), (5623, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1019 (.cons p5623 .nil))))) (by decide +kernel)
private theorem p90641 : Nat.Prime 90641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p181283 : Nat.Prime 181283 :=
  certified_prime (a:=2) (f:=[(2, 1), (90641, 1)]) (.cons p2 (.cons p90641 .nil)) (by decide +kernel)
private theorem p962612731 : Nat.Prime 962612731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (59, 1), (181283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p181283 .nil))))) (by decide +kernel)
private theorem row7755 : Covered 7755 7756 :=
  one (certified_pair (j:=7755) (d:=57) p962612617 p962612731 (by decide +kernel))
private theorem p8596969 : Nat.Prime 8596969 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (17, 1), (19, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p962860529 : Nat.Prime 962860529 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (8596969, 1)]) (.cons p2 (.cons p7 (.cons p8596969 .nil))) (by decide +kernel)
private theorem p108089 : Nat.Prime 108089 :=
  certified_prime (a:=6) (f:=[(2, 3), (59, 1), (229, 1)]) (.cons p2 (.cons p59 (.cons p229 .nil))) (by decide +kernel)
private theorem p216179 : Nat.Prime 216179 :=
  certified_prime (a:=2) (f:=[(2, 1), (108089, 1)]) (.cons p2 (.cons p108089 .nil)) (by decide +kernel)
private theorem p962861267 : Nat.Prime 962861267 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (131, 1), (216179, 1)]) (.cons p2 (.cons p17 (.cons p131 (.cons p216179 .nil)))) (by decide +kernel)
private theorem row7756 : Covered 7756 7757 :=
  one (certified_pair (j:=7756) (d:=369) p962860529 p962861267 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p963109127 : Nat.Prime 963109127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1), (373, 1), (571, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p373 (.cons p571 .nil)))))) (by decide +kernel)
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p963109181 : Nat.Prime 963109181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (149, 1), (2671, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p149 (.cons p2671 .nil))))) (by decide +kernel)
private theorem row7757 : Covered 7757 7758 :=
  one (certified_pair (j:=7757) (d:=27) p963109127 p963109181 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p10034971 : Nat.Prime 10034971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (47, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p47 (.cons p647 .nil)))))) (by decide +kernel)
private theorem p963357217 : Nat.Prime 963357217 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (10034971, 1)]) (.cons p2 (.cons p3 (.cons p10034971 .nil))) (by decide +kernel)
private theorem p363257 : Nat.Prime 363257 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (2671, 1)]) (.cons p2 (.cons p17 (.cons p2671 .nil))) (by decide +kernel)
private theorem p9444683 : Nat.Prime 9444683 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (363257, 1)]) (.cons p2 (.cons p13 (.cons p363257 .nil))) (by decide +kernel)
private theorem p963357667 : Nat.Prime 963357667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (9444683, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p9444683 .nil)))) (by decide +kernel)
private theorem row7758 : Covered 7758 7759 :=
  one (certified_pair (j:=7758) (d:=225) p963357217 p963357667 (by decide +kernel))
private theorem p16661 : Nat.Prime 16661 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p963605597 : Nat.Prime 963605597 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (761, 1), (16661, 1)]) (.cons p2 (.cons p19 (.cons p761 (.cons p16661 .nil)))) (by decide +kernel)
private theorem p14411 : Nat.Prime 14411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p963605927 : Nat.Prime 963605927 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (499, 1), (14411, 1)]) (.cons p2 (.cons p67 (.cons p499 (.cons p14411 .nil)))) (by decide +kernel)
private theorem row7759 : Covered 7759 7760 :=
  one (certified_pair (j:=7759) (d:=165) p963605597 p963605927 (by decide +kernel))
private theorem p963854081 : Nat.Prime 963854081 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (7, 1), (97, 1), (1109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p20953351 : Nat.Prime 20953351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (11, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p963854147 : Nat.Prime 963854147 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (20953351, 1)]) (.cons p2 (.cons p23 (.cons p20953351 .nil))) (by decide +kernel)
private theorem row7760 : Covered 7760 7761 :=
  one (certified_pair (j:=7760) (d:=33) p963854081 p963854147 (by decide +kernel))
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p195479 : Nat.Prime 195479 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (2273, 1)]) (.cons p2 (.cons p43 (.cons p2273 .nil))) (by decide +kernel)
private theorem p964102429 : Nat.Prime 964102429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (137, 1), (195479, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p195479 .nil)))) (by decide +kernel)
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p9739 : Nat.Prime 9739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p964102567 : Nat.Prime 964102567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (2357, 1), (9739, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2357 (.cons p9739 .nil))))) (by decide +kernel)
private theorem row7761 : Covered 7761 7762 :=
  one (certified_pair (j:=7761) (d:=69) p964102429 p964102567 (by decide +kernel))
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p1249159 : Nat.Prime 1249159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (3413, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p3413 .nil)))) (by decide +kernel)
private theorem p964350749 : Nat.Prime 964350749 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1), (1249159, 1)]) (.cons p2 (.cons p193 (.cons p1249159 .nil))) (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p691787 : Nat.Prime 691787 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (3061, 1)]) (.cons p2 (.cons p113 (.cons p3061 .nil))) (by decide +kernel)
private theorem p964351079 : Nat.Prime 964351079 :=
  certified_prime (a:=23) (f:=[(2, 1), (17, 1), (41, 1), (691787, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p691787 .nil)))) (by decide +kernel)
private theorem row7762 : Covered 7762 7763 :=
  one (certified_pair (j:=7762) (d:=165) p964350749 p964351079 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p964598861 : Nat.Prime 964598861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (1013, 2)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p2448223 : Nat.Prime 2448223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (821, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p821 .nil))))) (by decide +kernel)
private theorem p964599863 : Nat.Prime 964599863 :=
  certified_prime (a:=5) (f:=[(2, 1), (197, 1), (2448223, 1)]) (.cons p2 (.cons p197 (.cons p2448223 .nil))) (by decide +kernel)
private theorem row7763 : Covered 7763 7764 :=
  one (certified_pair (j:=7763) (d:=501) p964598861 p964599863 (by decide +kernel))
private theorem p945929 : Nat.Prime 945929 :=
  certified_prime (a:=3) (f:=[(2, 3), (317, 1), (373, 1)]) (.cons p2 (.cons p317 (.cons p373 .nil))) (by decide +kernel)
private theorem p964847581 : Nat.Prime 964847581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (945929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p945929 .nil))))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p109841 : Nat.Prime 109841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1373, 1)]) (.cons p2 (.cons p5 (.cons p1373 .nil))) (by decide +kernel)
private theorem p219683 : Nat.Prime 219683 :=
  certified_prime (a:=2) (f:=[(2, 1), (109841, 1)]) (.cons p2 (.cons p109841 .nil)) (by decide +kernel)
private theorem p2636197 : Nat.Prime 2636197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (219683, 1)]) (.cons p2 (.cons p3 (.cons p219683 .nil))) (by decide +kernel)
private theorem p964848103 : Nat.Prime 964848103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (2636197, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2636197 .nil)))) (by decide +kernel)
private theorem row7764 : Covered 7764 7765 :=
  one (certified_pair (j:=7764) (d:=261) p964847581 p964848103 (by decide +kernel))
private theorem p32063 : Nat.Prime 32063 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p19301927 : Nat.Prime 19301927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (43, 1), (32063, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p32063 .nil)))) (by decide +kernel)
private theorem p965096351 : Nat.Prime 965096351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (19301927, 1)]) (.cons p2 (.cons p5 (.cons p19301927 .nil))) (by decide +kernel)
private theorem p965096357 : Nat.Prime 965096357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 4), (317, 2)]) (.cons p2 (.cons p7 (.cons p317 .nil))) (by decide +kernel)
private theorem row7765 : Covered 7765 7766 :=
  one (certified_pair (j:=7765) (d:=3) p965096351 p965096357 (by decide +kernel))
private theorem p1614289 : Nat.Prime 1614289 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p199 .nil)))) (by decide +kernel)
private theorem p965344823 : Nat.Prime 965344823 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (1614289, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p1614289 .nil)))) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p23081 : Nat.Prime 23081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p577 .nil))) (by decide +kernel)
private theorem p184649 : Nat.Prime 184649 :=
  certified_prime (a:=3) (f:=[(2, 3), (23081, 1)]) (.cons p2 (.cons p23081 .nil)) (by decide +kernel)
private theorem p965344973 : Nat.Prime 965344973 :=
  certified_prime (a:=2) (f:=[(2, 2), (1307, 1), (184649, 1)]) (.cons p2 (.cons p1307 (.cons p184649 .nil))) (by decide +kernel)
private theorem row7766 : Covered 7766 7767 :=
  one (certified_pair (j:=7766) (d:=75) p965344823 p965344973 (by decide +kernel))
private theorem p65633 : Nat.Prime 65633 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p293 .nil))) (by decide +kernel)
private theorem p965592697 : Nat.Prime 965592697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (613, 1), (65633, 1)]) (.cons p2 (.cons p3 (.cons p613 (.cons p65633 .nil)))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7529 : Nat.Prime 7529 :=
  certified_prime (a:=3) (f:=[(2, 3), (941, 1)]) (.cons p2 (.cons p941 .nil)) (by decide +kernel)
private theorem p965594251 : Nat.Prime 965594251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 3), (19, 1), (7529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p7529 .nil))))) (by decide +kernel)
private theorem row7767 : Covered 7767 7768 :=
  one (certified_pair (j:=7767) (d:=777) p965592697 p965594251 (by decide +kernel))
private theorem p16231 : Nat.Prime 16231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p541 .nil)))) (by decide +kernel)
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p29753 : Nat.Prime 29753 :=
  certified_prime (a:=3) (f:=[(2, 3), (3719, 1)]) (.cons p2 (.cons p3719 .nil)) (by decide +kernel)
private theorem p965841887 : Nat.Prime 965841887 :=
  certified_prime (a:=5) (f:=[(2, 1), (16231, 1), (29753, 1)]) (.cons p2 (.cons p16231 (.cons p29753 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p965842277 : Nat.Prime 965842277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (547, 1), (3319, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p547 (.cons p3319 .nil))))) (by decide +kernel)
private theorem row7768 : Covered 7768 7769 :=
  one (certified_pair (j:=7768) (d:=195) p965841887 p965842277 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p966090581 : Nat.Prime 966090581 :=
  certified_prime (a:=12) (f:=[(2, 2), (5, 1), (7, 1), (13, 1), (239, 1), (2221, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p239 (.cons p2221 .nil)))))) (by decide +kernel)
private theorem p11471 : Nat.Prime 11471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p22943 : Nat.Prime 22943 :=
  certified_prime (a:=5) (f:=[(2, 1), (11471, 1)]) (.cons p2 (.cons p11471 .nil)) (by decide +kernel)
private theorem p137659 : Nat.Prime 137659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (22943, 1)]) (.cons p2 (.cons p3 (.cons p22943 .nil))) (by decide +kernel)
private theorem p966090863 : Nat.Prime 966090863 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (29, 1), (137659, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p137659 .nil)))) (by decide +kernel)
private theorem row7769 : Covered 7769 7770 :=
  one (certified_pair (j:=7769) (d:=141) p966090581 p966090863 (by decide +kernel))
private theorem p11399 : Nat.Prime 11399 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p41 (.cons p139 .nil))) (by decide +kernel)
private theorem p966338827 : Nat.Prime 966338827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (199, 1), (11399, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p199 (.cons p11399 .nil))))) (by decide +kernel)
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p32083 : Nat.Prime 32083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5347, 1)]) (.cons p2 (.cons p3 (.cons p5347 .nil))) (by decide +kernel)
private theorem p966339961 : Nat.Prime 966339961 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (251, 1), (32083, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 (.cons p32083 .nil))))) (by decide +kernel)
private theorem row7770 : Covered 7770 7771 :=
  one (certified_pair (j:=7770) (d:=567) p966338827 p966339961 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p499787 : Nat.Prime 499787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (1231, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1231 .nil)))) (by decide +kernel)
private theorem p966588059 : Nat.Prime 966588059 :=
  certified_prime (a:=2) (f:=[(2, 1), (967, 1), (499787, 1)]) (.cons p2 (.cons p967 (.cons p499787 .nil))) (by decide +kernel)
private theorem p10753 : Nat.Prime 10753 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p43013 : Nat.Prime 43013 :=
  certified_prime (a:=2) (f:=[(2, 2), (10753, 1)]) (.cons p2 (.cons p10753 .nil)) (by decide +kernel)
private theorem p966588137 : Nat.Prime 966588137 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 2), (43013, 1)]) (.cons p2 (.cons p53 (.cons p43013 .nil))) (by decide +kernel)
private theorem row7771 : Covered 7771 7772 :=
  one (certified_pair (j:=7771) (d:=39) p966588059 p966588137 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p10399 : Nat.Prime 10399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p1733 .nil))) (by decide +kernel)
private theorem p966836627 : Nat.Prime 966836627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (229, 1), (10399, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p229 (.cons p10399 .nil))))) (by decide +kernel)
private theorem p966837041 : Nat.Prime 966837041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (19, 1), (113, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p113 (.cons p433 .nil)))))) (by decide +kernel)
private theorem row7772 : Covered 7772 7773 :=
  one (certified_pair (j:=7772) (d:=207) p966836627 p966837041 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p875983 : Nat.Prime 875983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1759 .nil)))) (by decide +kernel)
private theorem p967085233 : Nat.Prime 967085233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (23, 1), (875983, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p875983 .nil)))) (by decide +kernel)
private theorem p1896247 : Nat.Prime 1896247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (61, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p157 .nil))))) (by decide +kernel)
private theorem p967085971 : Nat.Prime 967085971 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (1896247, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1896247 .nil))))) (by decide +kernel)
private theorem row7773 : Covered 7773 7774 :=
  one (certified_pair (j:=7773) (d:=369) p967085233 p967085971 (by decide +kernel))
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p12329 : Nat.Prime 12329 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p483666671 : Nat.Prime 483666671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3923, 1), (12329, 1)]) (.cons p2 (.cons p5 (.cons p3923 (.cons p12329 .nil)))) (by decide +kernel)
private theorem p967333343 : Nat.Prime 967333343 :=
  certified_prime (a:=5) (f:=[(2, 1), (483666671, 1)]) (.cons p2 (.cons p483666671 .nil)) (by decide +kernel)
private theorem p10847 : Nat.Prime 10847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p967335461 : Nat.Prime 967335461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 3), (13, 1), (10847, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p10847 .nil))))) (by decide +kernel)
private theorem row7774 : Covered 7774 7775 :=
  one (certified_pair (j:=7774) (d:=1059) p967333343 p967335461 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p35983 : Nat.Prime 35983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1999, 1)]) (.cons p2 (.cons p3 (.cons p1999 .nil))) (by decide +kernel)
private theorem p967582871 : Nat.Prime 967582871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2689, 1), (35983, 1)]) (.cons p2 (.cons p5 (.cons p2689 (.cons p35983 .nil)))) (by decide +kernel)
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p967583597 : Nat.Prime 967583597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (23, 1), (37, 1), (5801, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p37 (.cons p5801 .nil))))) (by decide +kernel)
private theorem row7775 : Covered 7775 7776 :=
  one (certified_pair (j:=7775) (d:=363) p967582871 p967583597 (by decide +kernel))
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p10081583 : Nat.Prime 10081583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1), (2677, 1)]) (.cons p2 (.cons p7 (.cons p269 (.cons p2677 .nil)))) (by decide +kernel)
private theorem p20163167 : Nat.Prime 20163167 :=
  certified_prime (a:=5) (f:=[(2, 1), (10081583, 1)]) (.cons p2 (.cons p10081583 .nil)) (by decide +kernel)
private theorem p967832017 : Nat.Prime 967832017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (20163167, 1)]) (.cons p2 (.cons p3 (.cons p20163167 .nil))) (by decide +kernel)
private theorem p8191 : Nat.Prime 8191 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p967832179 : Nat.Prime 967832179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (419, 1), (8191, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p419 (.cons p8191 .nil))))) (by decide +kernel)
private theorem row7776 : Covered 7776 7777 :=
  one (certified_pair (j:=7776) (d:=81) p967832017 p967832179 (by decide +kernel))
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p305581 : Nat.Prime 305581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p463 .nil))))) (by decide +kernel)
private theorem p40336693 : Nat.Prime 40336693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (305581, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p305581 .nil)))) (by decide +kernel)
private theorem p242020159 : Nat.Prime 242020159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (40336693, 1)]) (.cons p2 (.cons p3 (.cons p40336693 .nil))) (by decide +kernel)
private theorem p968080637 : Nat.Prime 968080637 :=
  certified_prime (a:=2) (f:=[(2, 2), (242020159, 1)]) (.cons p2 (.cons p242020159 .nil)) (by decide +kernel)
private theorem p1019033 : Nat.Prime 1019033 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (31, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p587 .nil)))) (by decide +kernel)
private theorem p968081351 : Nat.Prime 968081351 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (19, 1), (1019033, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1019033 .nil)))) (by decide +kernel)
private theorem row7777 : Covered 7777 7778 :=
  one (certified_pair (j:=7777) (d:=357) p968080637 p968081351 (by decide +kernel))
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p968329751 : Nat.Prime 968329751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (971, 1), (3989, 1)]) (.cons p2 (.cons p5 (.cons p971 (.cons p3989 .nil)))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p968330093 : Nat.Prime 968330093 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (821, 1), (4153, 1)]) (.cons p2 (.cons p71 (.cons p821 (.cons p4153 .nil)))) (by decide +kernel)
private theorem row7778 : Covered 7778 7779 :=
  one (certified_pair (j:=7778) (d:=171) p968329751 p968330093 (by decide +kernel))
private theorem p16273 : Nat.Prime 16273 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p162731 : Nat.Prime 162731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (16273, 1)]) (.cons p2 (.cons p5 (.cons p16273 .nil))) (by decide +kernel)
private theorem p325463 : Nat.Prime 325463 :=
  certified_prime (a:=5) (f:=[(2, 1), (162731, 1)]) (.cons p2 (.cons p162731 .nil)) (by decide +kernel)
private theorem p20178707 : Nat.Prime 20178707 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (325463, 1)]) (.cons p2 (.cons p31 (.cons p325463 .nil))) (by decide +kernel)
private theorem p968577937 : Nat.Prime 968577937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (20178707, 1)]) (.cons p2 (.cons p3 (.cons p20178707 .nil))) (by decide +kernel)
private theorem p413923 : Nat.Prime 413923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p463 .nil)))) (by decide +kernel)
private theorem p161429971 : Nat.Prime 161429971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (413923, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p413923 .nil))))) (by decide +kernel)
private theorem p968579827 : Nat.Prime 968579827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (161429971, 1)]) (.cons p2 (.cons p3 (.cons p161429971 .nil))) (by decide +kernel)
private theorem row7779 : Covered 7779 7780 :=
  one (certified_pair (j:=7779) (d:=945) p968577937 p968579827 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p28494937 : Nat.Prime 28494937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (29, 1), (4549, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p4549 .nil)))) (by decide +kernel)
private theorem p968827859 : Nat.Prime 968827859 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (28494937, 1)]) (.cons p2 (.cons p17 (.cons p28494937 .nil))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p13997 : Nat.Prime 13997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3499, 1)]) (.cons p2 (.cons p3499 .nil)) (by decide +kernel)
private theorem p83983 : Nat.Prime 83983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13997, 1)]) (.cons p2 (.cons p3 (.cons p13997 .nil))) (by decide +kernel)
private theorem p968827889 : Nat.Prime 968827889 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (103, 1), (83983, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p83983 .nil)))) (by decide +kernel)
private theorem row7780 : Covered 7780 7781 :=
  one (certified_pair (j:=7780) (d:=15) p968827859 p968827889 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10301 : Nat.Prime 10301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p969076877 : Nat.Prime 969076877 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (811, 1), (10301, 1)]) (.cons p2 (.cons p29 (.cons p811 (.cons p10301 .nil)))) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p161459 : Nat.Prime 161459 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (41, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p179 .nil)))) (by decide +kernel)
private theorem p969076919 : Nat.Prime 969076919 :=
  certified_prime (a:=13) (f:=[(2, 1), (3001, 1), (161459, 1)]) (.cons p2 (.cons p3001 (.cons p161459 .nil))) (by decide +kernel)
private theorem row7781 : Covered 7781 7782 :=
  one (certified_pair (j:=7781) (d:=21) p969076877 p969076919 (by decide +kernel))
private theorem p2243809 : Nat.Prime 2243809 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 3), (7, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p8975237 : Nat.Prime 8975237 :=
  certified_prime (a:=2) (f:=[(2, 2), (2243809, 1)]) (.cons p2 (.cons p2243809 .nil)) (by decide +kernel)
private theorem p969325597 : Nat.Prime 969325597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (8975237, 1)]) (.cons p2 (.cons p3 (.cons p8975237 .nil))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p207121 : Nat.Prime 207121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p863 .nil)))) (by decide +kernel)
private theorem p32310877 : Nat.Prime 32310877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (207121, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p207121 .nil)))) (by decide +kernel)
private theorem p969326311 : Nat.Prime 969326311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (32310877, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32310877 .nil)))) (by decide +kernel)
private theorem row7782 : Covered 7782 7783 :=
  one (certified_pair (j:=7782) (d:=357) p969325597 p969326311 (by decide +kernel))
private theorem p2164229 : Nat.Prime 2164229 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (101, 1), (487, 1)]) (.cons p2 (.cons p11 (.cons p101 (.cons p487 .nil)))) (by decide +kernel)
private theorem p4328459 : Nat.Prime 4328459 :=
  certified_prime (a:=2) (f:=[(2, 1), (2164229, 1)]) (.cons p2 (.cons p2164229 .nil)) (by decide +kernel)
private theorem p8656919 : Nat.Prime 8656919 :=
  certified_prime (a:=13) (f:=[(2, 1), (4328459, 1)]) (.cons p2 (.cons p4328459 .nil)) (by decide +kernel)
private theorem p69255353 : Nat.Prime 69255353 :=
  certified_prime (a:=3) (f:=[(2, 3), (8656919, 1)]) (.cons p2 (.cons p8656919 .nil)) (by decide +kernel)
private theorem p969574943 : Nat.Prime 969574943 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (69255353, 1)]) (.cons p2 (.cons p7 (.cons p69255353 .nil))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p24989 : Nat.Prime 24989 :=
  certified_prime (a:=2) (f:=[(2, 2), (6247, 1)]) (.cons p2 (.cons p6247 .nil)) (by decide +kernel)
private theorem p499781 : Nat.Prime 499781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (24989, 1)]) (.cons p2 (.cons p5 (.cons p24989 .nil))) (by decide +kernel)
private theorem p969575141 : Nat.Prime 969575141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (97, 1), (499781, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p499781 .nil)))) (by decide +kernel)
private theorem row7783 : Covered 7783 7784 :=
  one (certified_pair (j:=7783) (d:=99) p969574943 p969575141 (by decide +kernel))
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p580733 : Nat.Prime 580733 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (3089, 1)]) (.cons p2 (.cons p47 (.cons p3089 .nil))) (by decide +kernel)
private theorem p969824111 : Nat.Prime 969824111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (167, 1), (580733, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p580733 .nil)))) (by decide +kernel)
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1117309 : Nat.Prime 1117309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (5477, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5477 .nil)))) (by decide +kernel)
private theorem p969824213 : Nat.Prime 969824213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (1117309, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p1117309 .nil)))) (by decide +kernel)
private theorem row7784 : Covered 7784 7785 :=
  one (certified_pair (j:=7784) (d:=51) p969824111 p969824213 (by decide +kernel))
private theorem p970072981 : Nat.Prime 970072981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (647, 1), (24989, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p647 (.cons p24989 .nil))))) (by decide +kernel)
private theorem p36913 : Nat.Prime 36913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p769 .nil))) (by decide +kernel)
private theorem p161678941 : Nat.Prime 161678941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (73, 1), (36913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p36913 .nil))))) (by decide +kernel)
private theorem p970073647 : Nat.Prime 970073647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (161678941, 1)]) (.cons p2 (.cons p3 (.cons p161678941 .nil))) (by decide +kernel)
private theorem row7785 : Covered 7785 7786 :=
  one (certified_pair (j:=7785) (d:=333) p970072981 p970073647 (by decide +kernel))
private theorem p8663593 : Nat.Prime 8663593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (53, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p139 .nil))))) (by decide +kernel)
private theorem p970322417 : Nat.Prime 970322417 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (8663593, 1)]) (.cons p2 (.cons p7 (.cons p8663593 .nil))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p10139 : Nat.Prime 10139 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (137, 1)]) (.cons p2 (.cons p37 (.cons p137 .nil))) (by decide +kernel)
private theorem p970322579 : Nat.Prime 970322579 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (439, 1), (10139, 1)]) (.cons p2 (.cons p109 (.cons p439 (.cons p10139 .nil)))) (by decide +kernel)
private theorem row7786 : Covered 7786 7787 :=
  one (certified_pair (j:=7786) (d:=81) p970322417 p970322579 (by decide +kernel))
private theorem p587513 : Nat.Prime 587513 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (31, 1), (103, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p103 .nil)))) (by decide +kernel)
private theorem p970571477 : Nat.Prime 970571477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (59, 1), (587513, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p587513 .nil)))) (by decide +kernel)
private theorem p441169 : Nat.Prime 441169 :=
  certified_prime (a:=38) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p101 .nil))))) (by decide +kernel)
private theorem p9705719 : Nat.Prime 9705719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (441169, 1)]) (.cons p2 (.cons p11 (.cons p441169 .nil))) (by decide +kernel)
private theorem p19411439 : Nat.Prime 19411439 :=
  certified_prime (a:=11) (f:=[(2, 1), (9705719, 1)]) (.cons p2 (.cons p9705719 .nil)) (by decide +kernel)
private theorem p970571951 : Nat.Prime 970571951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (19411439, 1)]) (.cons p2 (.cons p5 (.cons p19411439 .nil))) (by decide +kernel)
private theorem row7787 : Covered 7787 7788 :=
  one (certified_pair (j:=7787) (d:=237) p970571477 p970571951 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p53934467 : Nat.Prime 53934467 :=
  certified_prime (a:=2) (f:=[(2, 1), (5189, 1), (5197, 1)]) (.cons p2 (.cons p5189 (.cons p5197 .nil))) (by decide +kernel)
private theorem p970820407 : Nat.Prime 970820407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (53934467, 1)]) (.cons p2 (.cons p3 (.cons p53934467 .nil))) (by decide +kernel)
private theorem p970821517 : Nat.Prime 970821517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (17, 2), (29, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 (.cons p197 .nil)))))) (by decide +kernel)
private theorem row7788 : Covered 7788 7789 :=
  one (certified_pair (j:=7788) (d:=555) p970820407 p970821517 (by decide +kernel))
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p11117 : Nat.Prime 11117 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (397, 1)]) (.cons p2 (.cons p7 (.cons p397 .nil))) (by decide +kernel)
private theorem p971069951 : Nat.Prime 971069951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (1747, 1), (11117, 1)]) (.cons p2 (.cons p5 (.cons p1747 (.cons p11117 .nil)))) (by decide +kernel)
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p971070533 : Nat.Prime 971070533 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (2297, 1), (6217, 1)]) (.cons p2 (.cons p17 (.cons p2297 (.cons p6217 .nil)))) (by decide +kernel)
private theorem row7789 : Covered 7789 7790 :=
  one (certified_pair (j:=7789) (d:=291) p971069951 p971070533 (by decide +kernel))
private theorem p35543 : Nat.Prime 35543 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1367, 1)]) (.cons p2 (.cons p13 (.cons p1367 .nil))) (by decide +kernel)
private theorem p4336247 : Nat.Prime 4336247 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (35543, 1)]) (.cons p2 (.cons p61 (.cons p35543 .nil))) (by decide +kernel)
private theorem p971319329 : Nat.Prime 971319329 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (4336247, 1)]) (.cons p2 (.cons p7 (.cons p4336247 .nil))) (by decide +kernel)
private theorem p3396223 : Nat.Prime 3396223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (109, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p577 .nil)))) (by decide +kernel)
private theorem p971319779 : Nat.Prime 971319779 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (3396223, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p3396223 .nil)))) (by decide +kernel)
private theorem row7790 : Covered 7790 7791 :=
  one (certified_pair (j:=7790) (d:=225) p971319329 p971319779 (by decide +kernel))
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p9421 : Nat.Prime 9421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p971568889 : Nat.Prime 971568889 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (4297, 1), (9421, 1)]) (.cons p2 (.cons p3 (.cons p4297 (.cons p9421 .nil)))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p971568907 : Nat.Prime 971568907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1307, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1307 (.cons p1609 .nil)))))) (by decide +kernel)
private theorem row7791 : Covered 7791 7792 :=
  one (certified_pair (j:=7791) (d:=9) p971568889 p971568907 (by decide +kernel))
private theorem p11177 : Nat.Prime 11177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (127, 1)]) (.cons p2 (.cons p11 (.cons p127 .nil))) (by decide +kernel)
private theorem p21737 : Nat.Prime 21737 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p971817797 : Nat.Prime 971817797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11177, 1), (21737, 1)]) (.cons p2 (.cons p11177 (.cons p21737 .nil))) (by decide +kernel)
private theorem p971818751 : Nat.Prime 971818751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 5), (7, 1), (97, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 (.cons p229 .nil))))) (by decide +kernel)
private theorem row7792 : Covered 7792 7793 :=
  one (certified_pair (j:=7792) (d:=477) p971817797 p971818751 (by decide +kernel))
private theorem p55439 : Nat.Prime 55439 :=
  certified_prime (a:=13) (f:=[(2, 1), (53, 1), (523, 1)]) (.cons p2 (.cons p53 (.cons p523 .nil))) (by decide +kernel)
private theorem p972067427 : Nat.Prime 972067427 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (797, 1), (55439, 1)]) (.cons p2 (.cons p11 (.cons p797 (.cons p55439 .nil)))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p972067937 : Nat.Prime 972067937 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (29, 1), (151, 1), (991, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p151 (.cons p991 .nil))))) (by decide +kernel)
private theorem row7793 : Covered 7793 7794 :=
  one (certified_pair (j:=7793) (d:=255) p972067427 p972067937 (by decide +kernel))
private theorem p10128301 : Nat.Prime 10128301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 2), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p972316897 : Nat.Prime 972316897 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (10128301, 1)]) (.cons p2 (.cons p3 (.cons p10128301 .nil))) (by decide +kernel)
private theorem p972317347 : Nat.Prime 972317347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (17, 1), (89, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p17 (.cons p89 (.cons p107 .nil)))))))) (by decide +kernel)
private theorem row7794 : Covered 7794 7795 :=
  one (certified_pair (j:=7794) (d:=225) p972316897 p972317347 (by decide +kernel))
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p972565829 : Nat.Prime 972565829 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2711, 1), (6899, 1)]) (.cons p2 (.cons p13 (.cons p2711 (.cons p6899 .nil)))) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p8683637 : Nat.Prime 8683637 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (41, 1), (4073, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p4073 .nil)))) (by decide +kernel)
private theorem p69469097 : Nat.Prime 69469097 :=
  certified_prime (a:=3) (f:=[(2, 3), (8683637, 1)]) (.cons p2 (.cons p8683637 .nil)) (by decide +kernel)
private theorem p972567359 : Nat.Prime 972567359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (69469097, 1)]) (.cons p2 (.cons p7 (.cons p69469097 .nil))) (by decide +kernel)
private theorem row7795 : Covered 7795 7796 :=
  one (certified_pair (j:=7795) (d:=765) p972565829 p972567359 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p972816059 : Nat.Prime 972816059 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (47, 1), (691, 1), (881, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p691 (.cons p881 .nil))))) (by decide +kernel)
private theorem p113329 : Nat.Prime 113329 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p972816137 : Nat.Prime 972816137 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (37, 1), (113329, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p113329 .nil)))) (by decide +kernel)
private theorem row7796 : Covered 7796 7797 :=
  one (certified_pair (j:=7796) (d:=39) p972816059 p972816137 (by decide +kernel))
private theorem p973065481 : Nat.Prime 973065481 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (89, 1), (179, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p179 (.cons p509 .nil)))))) (by decide +kernel)
private theorem p191473 : Nat.Prime 191473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (3989, 1)]) (.cons p2 (.cons p3 (.cons p3989 .nil))) (by decide +kernel)
private theorem p973065787 : Nat.Prime 973065787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (191473, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p191473 .nil))))) (by decide +kernel)
private theorem row7797 : Covered 7797 7798 :=
  one (certified_pair (j:=7797) (d:=153) p973065481 p973065787 (by decide +kernel))
private theorem p197507 : Nat.Prime 197507 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (157, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p157 .nil)))) (by decide +kernel)
private theorem p1580057 : Nat.Prime 1580057 :=
  certified_prime (a:=3) (f:=[(2, 3), (197507, 1)]) (.cons p2 (.cons p197507 .nil)) (by decide +kernel)
private theorem p22120799 : Nat.Prime 22120799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (1580057, 1)]) (.cons p2 (.cons p7 (.cons p1580057 .nil))) (by decide +kernel)
private theorem p973315157 : Nat.Prime 973315157 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (22120799, 1)]) (.cons p2 (.cons p11 (.cons p22120799 .nil))) (by decide +kernel)
private theorem p923449 : Nat.Prime 923449 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (109, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p353 .nil)))) (by decide +kernel)
private theorem p973315247 : Nat.Prime 973315247 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (31, 1), (923449, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p923449 .nil)))) (by decide +kernel)
private theorem row7798 : Covered 7798 7799 :=
  one (certified_pair (j:=7798) (d:=45) p973315157 p973315247 (by decide +kernel))
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p973564751 : Nat.Prime 973564751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (19, 1), (97, 1), (2113, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p97 (.cons p2113 .nil))))) (by decide +kernel)
private theorem p29671 : Nat.Prime 29671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p973564853 : Nat.Prime 973564853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (631, 1), (29671, 1)]) (.cons p2 (.cons p13 (.cons p631 (.cons p29671 .nil)))) (by decide +kernel)
private theorem row7799 : Covered 7799 7800 :=
  one (certified_pair (j:=7799) (d:=51) p973564751 p973564853 (by decide +kernel))
private theorem p12979 : Nat.Prime 12979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p973814371 : Nat.Prime 973814371 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (61, 1), (12979, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p61 (.cons p12979 .nil)))))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p973814497 : Nat.Prime 973814497 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (3167, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p3167 (.cons p3203 .nil)))) (by decide +kernel)
private theorem row7800 : Covered 7800 7801 :=
  one (certified_pair (j:=7800) (d:=63) p973814371 p973814497 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p8696999 : Nat.Prime 8696999 :=
  certified_prime (a:=11) (f:=[(2, 1), (37, 1), (211, 1), (557, 1)]) (.cons p2 (.cons p37 (.cons p211 (.cons p557 .nil)))) (by decide +kernel)
private theorem p69575993 : Nat.Prime 69575993 :=
  certified_prime (a:=3) (f:=[(2, 3), (8696999, 1)]) (.cons p2 (.cons p8696999 .nil)) (by decide +kernel)
private theorem p974063903 : Nat.Prime 974063903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (69575993, 1)]) (.cons p2 (.cons p7 (.cons p69575993 .nil))) (by decide +kernel)
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p25303 : Nat.Prime 25303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4217, 1)]) (.cons p2 (.cons p3 (.cons p4217 .nil))) (by decide +kernel)
private theorem p243516073 : Nat.Prime 243516073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (401, 1), (25303, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p25303 .nil)))) (by decide +kernel)
private theorem p974064293 : Nat.Prime 974064293 :=
  certified_prime (a:=2) (f:=[(2, 2), (243516073, 1)]) (.cons p2 (.cons p243516073 .nil)) (by decide +kernel)
private theorem row7801 : Covered 7801 7802 :=
  one (certified_pair (j:=7801) (d:=195) p974063903 p974064293 (by decide +kernel))
private theorem p13487 : Nat.Prime 13487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (613, 1)]) (.cons p2 (.cons p11 (.cons p613 .nil))) (by decide +kernel)
private theorem p80923 : Nat.Prime 80923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13487, 1)]) (.cons p2 (.cons p3 (.cons p13487 .nil))) (by decide +kernel)
private theorem p974312921 : Nat.Prime 974312921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1), (80923, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p80923 .nil))))) (by decide +kernel)
private theorem p30269 : Nat.Prime 30269 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p60539 : Nat.Prime 60539 :=
  certified_prime (a:=2) (f:=[(2, 1), (30269, 1)]) (.cons p2 (.cons p30269 .nil)) (by decide +kernel)
private theorem p974314667 : Nat.Prime 974314667 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (619, 1), (60539, 1)]) (.cons p2 (.cons p13 (.cons p619 (.cons p60539 .nil)))) (by decide +kernel)
private theorem row7802 : Covered 7802 7803 :=
  one (certified_pair (j:=7802) (d:=873) p974312921 p974314667 (by decide +kernel))
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p546893 : Nat.Prime 546893 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (2909, 1)]) (.cons p2 (.cons p47 (.cons p2909 .nil))) (by decide +kernel)
private theorem p974563327 : Nat.Prime 974563327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (546893, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p546893 .nil)))) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11601949 : Nat.Prime 11601949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (379, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p2551 .nil)))) (by decide +kernel)
private theorem p974563717 : Nat.Prime 974563717 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (11601949, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11601949 .nil)))) (by decide +kernel)
private theorem row7803 : Covered 7803 7804 :=
  one (certified_pair (j:=7803) (d:=195) p974563327 p974563717 (by decide +kernel))
private theorem p7861393 : Nat.Prime 7861393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (11, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p709 .nil))))) (by decide +kernel)
private theorem p974812733 : Nat.Prime 974812733 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (7861393, 1)]) (.cons p2 (.cons p31 (.cons p7861393 .nil))) (by decide +kernel)
private theorem p8597 : Nat.Prime 8597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p307 .nil))) (by decide +kernel)
private theorem p974813831 : Nat.Prime 974813831 :=
  certified_prime (a:=31) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (29, 1), (8597, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p29 (.cons p8597 .nil)))))) (by decide +kernel)
private theorem row7804 : Covered 7804 7805 :=
  one (certified_pair (j:=7804) (d:=549) p974812733 p974813831 (by decide +kernel))
private theorem p14401 : Nat.Prime 14401 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p16927 : Nat.Prime 16927 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p975062909 : Nat.Prime 975062909 :=
  certified_prime (a:=2) (f:=[(2, 2), (14401, 1), (16927, 1)]) (.cons p2 (.cons p14401 (.cons p16927 .nil))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8719 : Nat.Prime 8719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p1453 .nil))) (by decide +kernel)
private theorem p34823687 : Nat.Prime 34823687 :=
  certified_prime (a:=5) (f:=[(2, 1), (1997, 1), (8719, 1)]) (.cons p2 (.cons p1997 (.cons p8719 .nil))) (by decide +kernel)
private theorem p487531619 : Nat.Prime 487531619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (34823687, 1)]) (.cons p2 (.cons p7 (.cons p34823687 .nil))) (by decide +kernel)
private theorem p975063239 : Nat.Prime 975063239 :=
  certified_prime (a:=13) (f:=[(2, 1), (487531619, 1)]) (.cons p2 (.cons p487531619 .nil)) (by decide +kernel)
private theorem row7805 : Covered 7805 7806 :=
  one (certified_pair (j:=7805) (d:=165) p975062909 p975063239 (by decide +kernel))
private theorem p13313 : Nat.Prime 13313 :=
  certified_prime (a:=3) (f:=[(2, 10), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p399391 : Nat.Prime 399391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13313 .nil)))) (by decide +kernel)
private theorem p975312823 : Nat.Prime 975312823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (37, 1), (399391, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p399391 .nil))))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1042001 : Nat.Prime 1042001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (521, 1)]) (.cons p2 (.cons p5 (.cons p521 .nil))) (by decide +kernel)
private theorem p27092027 : Nat.Prime 27092027 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1042001, 1)]) (.cons p2 (.cons p13 (.cons p1042001 .nil))) (by decide +kernel)
private theorem p975312973 : Nat.Prime 975312973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (27092027, 1)]) (.cons p2 (.cons p3 (.cons p27092027 .nil))) (by decide +kernel)
private theorem row7806 : Covered 7806 7807 :=
  one (certified_pair (j:=7806) (d:=75) p975312823 p975312973 (by decide +kernel))
private theorem p530197 : Nat.Prime 530197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (23, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p113 .nil))))) (by decide +kernel)
private theorem p975562481 : Nat.Prime 975562481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (530197, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p530197 .nil)))) (by decide +kernel)
private theorem p27179 : Nat.Prime 27179 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (127, 1)]) (.cons p2 (.cons p107 (.cons p127 .nil))) (by decide +kernel)
private theorem p975563027 : Nat.Prime 975563027 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (137, 1), (27179, 1)]) (.cons p2 (.cons p131 (.cons p137 (.cons p27179 .nil)))) (by decide +kernel)
private theorem row7807 : Covered 7807 7808 :=
  one (certified_pair (j:=7807) (d:=273) p975562481 p975563027 (by decide +kernel))
private theorem p975812447 : Nat.Prime 975812447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (59, 1), (431, 1), (2741, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p431 (.cons p2741 .nil))))) (by decide +kernel)
private theorem p376471 : Nat.Prime 376471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p89 .nil))))) (by decide +kernel)
private theorem p243953209 : Nat.Prime 243953209 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 4), (376471, 1)]) (.cons p2 (.cons p3 (.cons p376471 .nil))) (by decide +kernel)
private theorem p975812837 : Nat.Prime 975812837 :=
  certified_prime (a:=2) (f:=[(2, 2), (243953209, 1)]) (.cons p2 (.cons p243953209 .nil)) (by decide +kernel)
private theorem row7808 : Covered 7808 7809 :=
  one (certified_pair (j:=7808) (d:=195) p975812447 p975812837 (by decide +kernel))
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p976062133 : Nat.Prime 976062133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (23, 2), (107, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p107 (.cons p479 .nil))))) (by decide +kernel)
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p976062991 : Nat.Prime 976062991 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (101, 1), (2707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p101 (.cons p2707 .nil))))))) (by decide +kernel)
private theorem row7809 : Covered 7809 7810 :=
  one (certified_pair (j:=7809) (d:=429) p976062133 p976062991 (by decide +kernel))
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p24859 : Nat.Prime 24859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p976312367 : Nat.Prime 976312367 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (269, 1), (24859, 1)]) (.cons p2 (.cons p73 (.cons p269 (.cons p24859 .nil)))) (by decide +kernel)
private theorem p3050977 : Nat.Prime 3050977 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (61, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p521 .nil)))) (by decide +kernel)
private theorem p48815633 : Nat.Prime 48815633 :=
  certified_prime (a:=3) (f:=[(2, 4), (3050977, 1)]) (.cons p2 (.cons p3050977 .nil)) (by decide +kernel)
private theorem p976312661 : Nat.Prime 976312661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (48815633, 1)]) (.cons p2 (.cons p5 (.cons p48815633 .nil))) (by decide +kernel)
private theorem row7810 : Covered 7810 7811 :=
  one (certified_pair (j:=7810) (d:=147) p976312367 p976312661 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p976562429 : Nat.Prime 976562429 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (47, 1), (449, 1), (503, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p449 (.cons p503 .nil))))) (by decide +kernel)
private theorem p131861 : Nat.Prime 131861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p347 .nil)))) (by decide +kernel)
private theorem p976562567 : Nat.Prime 976562567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (23, 2), (131861, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p131861 .nil)))) (by decide +kernel)
private theorem row7811 : Covered 7811 7812 :=
  one (certified_pair (j:=7811) (d:=69) p976562429 p976562567 (by decide +kernel))
private theorem p94873 : Nat.Prime 94873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p67 .nil)))) (by decide +kernel)
private theorem p976812409 : Nat.Prime 976812409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (13, 1), (94873, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p94873 .nil))))) (by decide +kernel)
private theorem p10477 : Nat.Prime 10477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p976812619 : Nat.Prime 976812619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (379, 1), (10477, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p379 (.cons p10477 .nil))))) (by decide +kernel)
private theorem row7812 : Covered 7812 7813 :=
  one (certified_pair (j:=7812) (d:=105) p976812409 p976812619 (by decide +kernel))
private theorem p977062421 : Nat.Prime 977062421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (53, 1), (59, 1), (919, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p53 (.cons p59 (.cons p919 .nil)))))) (by decide +kernel)
private theorem p58207 : Nat.Prime 58207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (89, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p109 .nil)))) (by decide +kernel)
private theorem p977062703 : Nat.Prime 977062703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (109, 1), (58207, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p109 (.cons p58207 .nil))))) (by decide +kernel)
private theorem row7813 : Covered 7813 7814 :=
  one (certified_pair (j:=7813) (d:=141) p977062421 p977062703 (by decide +kernel))
private theorem p7907 : Nat.Prime 7907 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p59 (.cons p67 .nil))) (by decide +kernel)
private theorem p158141 : Nat.Prime 158141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7907, 1)]) (.cons p2 (.cons p5 (.cons p7907 .nil))) (by decide +kernel)
private theorem p948847 : Nat.Prime 948847 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (158141, 1)]) (.cons p2 (.cons p3 (.cons p158141 .nil))) (by decide +kernel)
private theorem p977312411 : Nat.Prime 977312411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (103, 1), (948847, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p948847 .nil)))) (by decide +kernel)
private theorem p6907 : Nat.Prime 6907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p1151 .nil))) (by decide +kernel)
private theorem p977312873 : Nat.Prime 977312873 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (769, 1), (6907, 1)]) (.cons p2 (.cons p23 (.cons p769 (.cons p6907 .nil)))) (by decide +kernel)
private theorem row7814 : Covered 7814 7815 :=
  one (certified_pair (j:=7814) (d:=231) p977312411 p977312873 (by decide +kernel))
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p977562697 : Nat.Prime 977562697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (17, 1), (67, 1), (3251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p67 (.cons p3251 .nil)))))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p517229 : Nat.Prime 517229 :=
  certified_prime (a:=2) (f:=[(2, 2), (191, 1), (677, 1)]) (.cons p2 (.cons p191 (.cons p677 .nil))) (by decide +kernel)
private theorem p977562811 : Nat.Prime 977562811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (517229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p517229 .nil))))) (by decide +kernel)
private theorem row7815 : Covered 7815 7816 :=
  one (certified_pair (j:=7815) (d:=57) p977562697 p977562811 (by decide +kernel))
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11111509 : Nat.Prime 11111509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (79, 1), (3907, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p3907 .nil)))) (by decide +kernel)
private theorem p977812793 : Nat.Prime 977812793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (11111509, 1)]) (.cons p2 (.cons p11 (.cons p11111509 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p977813 : Nat.Prime 977813 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (71, 1), (313, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p313 .nil)))) (by decide +kernel)
private theorem p488906501 : Nat.Prime 488906501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (977813, 1)]) (.cons p2 (.cons p5 (.cons p977813 .nil))) (by decide +kernel)
private theorem p977813003 : Nat.Prime 977813003 :=
  certified_prime (a:=2) (f:=[(2, 1), (488906501, 1)]) (.cons p2 (.cons p488906501 .nil)) (by decide +kernel)
private theorem row7816 : Covered 7816 7817 :=
  one (certified_pair (j:=7816) (d:=105) p977812793 p977813003 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p61128913 : Nat.Prime 61128913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (163, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p163 (.cons p601 .nil))))) (by decide +kernel)
private theorem p978062609 : Nat.Prime 978062609 :=
  certified_prime (a:=3) (f:=[(2, 4), (61128913, 1)]) (.cons p2 (.cons p61128913 .nil)) (by decide +kernel)
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p64781 : Nat.Prime 64781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p79 .nil)))) (by decide +kernel)
private theorem p978063539 : Nat.Prime 978063539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7549, 1), (64781, 1)]) (.cons p2 (.cons p7549 (.cons p64781 .nil))) (by decide +kernel)
private theorem row7817 : Covered 7817 7818 :=
  one (certified_pair (j:=7817) (d:=465) p978062609 p978063539 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p978313051 : Nat.Prime 978313051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (13, 1), (23, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p23 (.cons p661 .nil))))))) (by decide +kernel)
private theorem p29179 : Nat.Prime 29179 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (1621, 1)]) (.cons p2 (.cons p3 (.cons p1621 .nil))) (by decide +kernel)
private theorem p978313513 : Nat.Prime 978313513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (127, 1), (29179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p127 (.cons p29179 .nil))))) (by decide +kernel)
private theorem row7818 : Covered 7818 7819 :=
  one (certified_pair (j:=7818) (d:=231) p978313051 p978313513 (by decide +kernel))
private theorem p22307 : Nat.Prime 22307 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (587, 1)]) (.cons p2 (.cons p19 (.cons p587 .nil))) (by decide +kernel)
private theorem p978563477 : Nat.Prime 978563477 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (997, 1), (22307, 1)]) (.cons p2 (.cons p11 (.cons p997 (.cons p22307 .nil)))) (by decide +kernel)
private theorem p21273121 : Nat.Prime 21273121 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 2), (5, 1), (11, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p978563567 : Nat.Prime 978563567 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (21273121, 1)]) (.cons p2 (.cons p23 (.cons p21273121 .nil))) (by decide +kernel)
private theorem row7819 : Covered 7819 7820 :=
  one (certified_pair (j:=7819) (d:=45) p978563477 p978563567 (by decide +kernel))
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p978813761 : Nat.Prime 978813761 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1), (23, 1), (7823, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p7823 .nil))))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p23753 : Nat.Prime 23753 :=
  certified_prime (a:=3) (f:=[(2, 3), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p4845613 : Nat.Prime 4845613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (23753, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23753 .nil)))) (by decide +kernel)
private theorem p978813827 : Nat.Prime 978813827 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (4845613, 1)]) (.cons p2 (.cons p101 (.cons p4845613 .nil))) (by decide +kernel)
private theorem row7820 : Covered 7820 7821 :=
  one (certified_pair (j:=7820) (d:=33) p978813761 p978813827 (by decide +kernel))
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p35107 : Nat.Prime 35107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5851, 1)]) (.cons p2 (.cons p3 (.cons p5851 .nil))) (by decide +kernel)
private theorem p23311049 : Nat.Prime 23311049 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (35107, 1)]) (.cons p2 (.cons p83 (.cons p35107 .nil))) (by decide +kernel)
private theorem p979064059 : Nat.Prime 979064059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (23311049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23311049 .nil)))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p979064137 : Nat.Prime 979064137 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (17, 1), (233, 1), (3433, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p233 (.cons p3433 .nil))))) (by decide +kernel)
private theorem row7821 : Covered 7821 7822 :=
  one (certified_pair (j:=7821) (d:=39) p979064059 p979064137 (by decide +kernel))
private theorem p69951017 : Nat.Prime 69951017 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 2), (37, 1), (281, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p281 .nil)))) (by decide +kernel)
private theorem p979314239 : Nat.Prime 979314239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (69951017, 1)]) (.cons p2 (.cons p7 (.cons p69951017 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p188911 : Nat.Prime 188911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p244828657 : Nat.Prime 244828657 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (188911, 1)]) (.cons p2 (.cons p3 (.cons p188911 .nil))) (by decide +kernel)
private theorem p979314629 : Nat.Prime 979314629 :=
  certified_prime (a:=2) (f:=[(2, 2), (244828657, 1)]) (.cons p2 (.cons p244828657 .nil)) (by decide +kernel)
private theorem row7822 : Covered 7822 7823 :=
  one (certified_pair (j:=7822) (d:=195) p979314239 p979314629 (by decide +kernel))
private theorem p161591 : Nat.Prime 161591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p113 .nil))))) (by decide +kernel)
private theorem p979564643 : Nat.Prime 979564643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (433, 1), (161591, 1)]) (.cons p2 (.cons p7 (.cons p433 (.cons p161591 .nil)))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p979564961 : Nat.Prime 979564961 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (11, 1), (673, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p673 (.cons p827 .nil))))) (by decide +kernel)
private theorem row7823 : Covered 7823 7824 :=
  one (certified_pair (j:=7823) (d:=159) p979564643 p979564961 (by decide +kernel))
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p168353 : Nat.Prime 168353 :=
  certified_prime (a:=3) (f:=[(2, 5), (5261, 1)]) (.cons p2 (.cons p5261 .nil)) (by decide +kernel)
private theorem p979814461 : Nat.Prime 979814461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1), (168353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p168353 .nil))))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p19013 : Nat.Prime 19013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (97, 1)]) (.cons p2 (.cons p7 (.cons p97 .nil))) (by decide +kernel)
private theorem p979815943 : Nat.Prime 979815943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (409, 1), (19013, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p409 (.cons p19013 .nil))))) (by decide +kernel)
private theorem row7824 : Covered 7824 7825 :=
  one (certified_pair (j:=7824) (d:=741) p979814461 p979815943 (by decide +kernel))
private theorem p384641 : Nat.Prime 384641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p10000667 : Nat.Prime 10000667 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (384641, 1)]) (.cons p2 (.cons p13 (.cons p384641 .nil))) (by decide +kernel)
private theorem p980065367 : Nat.Prime 980065367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (10000667, 1)]) (.cons p2 (.cons p7 (.cons p10000667 .nil))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p890969 : Nat.Prime 890969 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (659, 1)]) (.cons p2 (.cons p13 (.cons p659 .nil))) (by decide +kernel)
private theorem p980065901 : Nat.Prime 980065901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (890969, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p890969 .nil)))) (by decide +kernel)
private theorem row7825 : Covered 7825 7826 :=
  one (certified_pair (j:=7825) (d:=267) p980065367 p980065901 (by decide +kernel))
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p18461 : Nat.Prime 18461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p980316023 : Nat.Prime 980316023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (3793, 1), (18461, 1)]) (.cons p2 (.cons p7 (.cons p3793 (.cons p18461 .nil)))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p980316173 : Nat.Prime 980316173 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (691, 1), (1697, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p691 (.cons p1697 .nil))))) (by decide +kernel)
private theorem row7826 : Covered 7826 7827 :=
  one (certified_pair (j:=7826) (d:=75) p980316023 p980316173 (by decide +kernel))
private theorem p90793 : Nat.Prime 90793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p544759 : Nat.Prime 544759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (90793, 1)]) (.cons p2 (.cons p3 (.cons p90793 .nil))) (by decide +kernel)
private theorem p16342771 : Nat.Prime 16342771 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (544759, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p544759 .nil)))) (by decide +kernel)
private theorem p980566261 : Nat.Prime 980566261 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (16342771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16342771 .nil)))) (by decide +kernel)
private theorem p11113 : Nat.Prime 11113 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p3800647 : Nat.Prime 3800647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (11113, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p11113 .nil)))) (by decide +kernel)
private theorem p980566927 : Nat.Prime 980566927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (3800647, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p3800647 .nil)))) (by decide +kernel)
private theorem row7827 : Covered 7827 7828 :=
  one (certified_pair (j:=7827) (d:=333) p980566261 p980566927 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p1190311 : Nat.Prime 1190311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3607 .nil))))) (by decide +kernel)
private theorem p490408133 : Nat.Prime 490408133 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (1190311, 1)]) (.cons p2 (.cons p103 (.cons p1190311 .nil))) (by decide +kernel)
private theorem p980816267 : Nat.Prime 980816267 :=
  certified_prime (a:=2) (f:=[(2, 1), (490408133, 1)]) (.cons p2 (.cons p490408133 .nil)) (by decide +kernel)
private theorem p8807 : Nat.Prime 8807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p13921 : Nat.Prime 13921 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p980817977 : Nat.Prime 980817977 :=
  certified_prime (a:=3) (f:=[(2, 3), (8807, 1), (13921, 1)]) (.cons p2 (.cons p8807 (.cons p13921 .nil))) (by decide +kernel)
private theorem row7828 : Covered 7828 7829 :=
  one (certified_pair (j:=7828) (d:=855) p980816267 p980817977 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p8731 : Nat.Prime 8731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p981067547 : Nat.Prime 981067547 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2957, 1), (8731, 1)]) (.cons p2 (.cons p19 (.cons p2957 (.cons p8731 .nil)))) (by decide +kernel)
private theorem p122633477 : Nat.Prime 122633477 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 4), (113, 2)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p981067817 : Nat.Prime 981067817 :=
  certified_prime (a:=3) (f:=[(2, 3), (122633477, 1)]) (.cons p2 (.cons p122633477 .nil)) (by decide +kernel)
private theorem row7829 : Covered 7829 7830 :=
  one (certified_pair (j:=7829) (d:=135) p981067547 p981067817 (by decide +kernel))
private theorem p3634511 : Nat.Prime 3634511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (37, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p37 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p981317971 : Nat.Prime 981317971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (3634511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3634511 .nil)))) (by decide +kernel)
private theorem p2920591 : Nat.Prime 2920591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (29, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p373 .nil))))) (by decide +kernel)
private theorem p981318577 : Nat.Prime 981318577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (2920591, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2920591 .nil)))) (by decide +kernel)
private theorem row7830 : Covered 7830 7831 :=
  one (certified_pair (j:=7830) (d:=303) p981317971 p981318577 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p170293 : Nat.Prime 170293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p617 .nil)))) (by decide +kernel)
private theorem p981568853 : Nat.Prime 981568853 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (131, 1), (170293, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p170293 .nil)))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p147029 : Nat.Prime 147029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (59, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p89 .nil)))) (by decide +kernel)
private theorem p294059 : Nat.Prime 294059 :=
  certified_prime (a:=2) (f:=[(2, 1), (147029, 1)]) (.cons p2 (.cons p147029 .nil)) (by decide +kernel)
private theorem p981568943 : Nat.Prime 981568943 :=
  certified_prime (a:=5) (f:=[(2, 1), (1669, 1), (294059, 1)]) (.cons p2 (.cons p1669 (.cons p294059 .nil))) (by decide +kernel)
private theorem row7831 : Covered 7831 7832 :=
  one (certified_pair (j:=7831) (d:=45) p981568853 p981568943 (by decide +kernel))
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p981819149 : Nat.Prime 981819149 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1607, 1), (8039, 1)]) (.cons p2 (.cons p19 (.cons p1607 (.cons p8039 .nil)))) (by decide +kernel)
private theorem p10018571 : Nat.Prime 10018571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (43, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p43 (.cons p1013 .nil))))) (by decide +kernel)
private theorem p981819959 : Nat.Prime 981819959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (10018571, 1)]) (.cons p2 (.cons p7 (.cons p10018571 .nil))) (by decide +kernel)
private theorem row7832 : Covered 7832 7833 :=
  one (certified_pair (j:=7832) (d:=405) p981819149 p981819959 (by decide +kernel))
private theorem p8059 : Nat.Prime 8059 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p982069741 : Nat.Prime 982069741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (677, 1), (8059, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p677 (.cons p8059 .nil))))) (by decide +kernel)
private theorem p8263 : Nat.Prime 8263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p33053 : Nat.Prime 33053 :=
  certified_prime (a:=2) (f:=[(2, 2), (8263, 1)]) (.cons p2 (.cons p8263 .nil)) (by decide +kernel)
private theorem p163678457 : Nat.Prime 163678457 :=
  certified_prime (a:=3) (f:=[(2, 3), (619, 1), (33053, 1)]) (.cons p2 (.cons p619 (.cons p33053 .nil))) (by decide +kernel)
private theorem p982070743 : Nat.Prime 982070743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (163678457, 1)]) (.cons p2 (.cons p3 (.cons p163678457 .nil))) (by decide +kernel)
private theorem row7833 : Covered 7833 7834 :=
  one (certified_pair (j:=7833) (d:=501) p982069741 p982070743 (by decide +kernel))
private theorem p491160401 : Nat.Prime 491160401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (23, 1), (197, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p197 (.cons p271 .nil))))) (by decide +kernel)
private theorem p982320803 : Nat.Prime 982320803 :=
  certified_prime (a:=2) (f:=[(2, 1), (491160401, 1)]) (.cons p2 (.cons p491160401 .nil)) (by decide +kernel)
private theorem p982321121 : Nat.Prime 982321121 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (11, 1), (433, 1), (1289, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p433 (.cons p1289 .nil))))) (by decide +kernel)
private theorem row7834 : Covered 7834 7835 :=
  one (certified_pair (j:=7834) (d:=159) p982320803 p982321121 (by decide +kernel))
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p982571561 : Nat.Prime 982571561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (149, 1), (4021, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p149 (.cons p4021 .nil))))) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12011 : Nat.Prime 12011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p1201 .nil))) (by decide +kernel)
private theorem p40903 : Nat.Prime 40903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p401 .nil)))) (by decide +kernel)
private theorem p982571867 : Nat.Prime 982571867 :=
  certified_prime (a:=2) (f:=[(2, 1), (12011, 1), (40903, 1)]) (.cons p2 (.cons p12011 (.cons p40903 .nil))) (by decide +kernel)
private theorem row7835 : Covered 7835 7836 :=
  one (certified_pair (j:=7835) (d:=153) p982571561 p982571867 (by decide +kernel))
private theorem p16883 : Nat.Prime 16883 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (367, 1)]) (.cons p2 (.cons p23 (.cons p367 .nil))) (by decide +kernel)
private theorem p33767 : Nat.Prime 33767 :=
  certified_prime (a:=5) (f:=[(2, 1), (16883, 1)]) (.cons p2 (.cons p16883 .nil)) (by decide +kernel)
private theorem p982822303 : Nat.Prime 982822303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (11, 1), (33767, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p33767 .nil))))) (by decide +kernel)
private theorem p302221 : Nat.Prime 302221 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p73 .nil))))) (by decide +kernel)
private theorem p982822693 : Nat.Prime 982822693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (271, 1), (302221, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p302221 .nil)))) (by decide +kernel)
private theorem row7836 : Covered 7836 7837 :=
  one (certified_pair (j:=7836) (d:=195) p982822303 p982822693 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p44491 : Nat.Prime 44491 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1483 .nil)))) (by decide +kernel)
private theorem p983073137 : Nat.Prime 983073137 :=
  certified_prime (a:=3) (f:=[(2, 4), (1381, 1), (44491, 1)]) (.cons p2 (.cons p1381 (.cons p44491 .nil))) (by decide +kernel)
private theorem p739153 : Nat.Prime 739153 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p983073491 : Nat.Prime 983073491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (739153, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p739153 .nil))))) (by decide +kernel)
private theorem row7837 : Covered 7837 7838 :=
  one (certified_pair (j:=7837) (d:=177) p983073137 p983073491 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4751 : Nat.Prime 4751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p983323973 : Nat.Prime 983323973 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (877, 1), (4751, 1)]) (.cons p2 (.cons p59 (.cons p877 (.cons p4751 .nil)))) (by decide +kernel)
private theorem p143551 : Nat.Prime 143551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p983324351 : Nat.Prime 983324351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (137, 1), (143551, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p143551 .nil)))) (by decide +kernel)
private theorem row7838 : Covered 7838 7839 :=
  one (certified_pair (j:=7838) (d:=189) p983323973 p983324351 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12239 : Nat.Prime 12239 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (211, 1)]) (.cons p2 (.cons p29 (.cons p211 .nil))) (by decide +kernel)
private theorem p163929167 : Nat.Prime 163929167 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (181, 1), (12239, 1)]) (.cons p2 (.cons p37 (.cons p181 (.cons p12239 .nil)))) (by decide +kernel)
private theorem p983575003 : Nat.Prime 983575003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163929167, 1)]) (.cons p2 (.cons p3 (.cons p163929167 .nil))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p983575081 : Nat.Prime 983575081 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (1637, 1), (1669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1637 (.cons p1669 .nil))))) (by decide +kernel)
private theorem row7839 : Covered 7839 7840 :=
  one (certified_pair (j:=7839) (d:=39) p983575003 p983575081 (by decide +kernel))
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p12143 : Nat.Prime 12143 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (467, 1)]) (.cons p2 (.cons p13 (.cons p467 .nil))) (by decide +kernel)
private theorem p983825861 : Nat.Prime 983825861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4051, 1), (12143, 1)]) (.cons p2 (.cons p5 (.cons p4051 (.cons p12143 .nil)))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p33769 : Nat.Prime 33769 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p983826047 : Nat.Prime 983826047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2081, 1), (33769, 1)]) (.cons p2 (.cons p7 (.cons p2081 (.cons p33769 .nil)))) (by decide +kernel)
private theorem row7840 : Covered 7840 7841 :=
  one (certified_pair (j:=7840) (d:=93) p983825861 p983826047 (by decide +kernel))
private theorem p51361 : Nat.Prime 51361 :=
  certified_prime (a:=37) (f:=[(2, 5), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p492038381 : Nat.Prime 492038381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (479, 1), (51361, 1)]) (.cons p2 (.cons p5 (.cons p479 (.cons p51361 .nil)))) (by decide +kernel)
private theorem p984076763 : Nat.Prime 984076763 :=
  certified_prime (a:=2) (f:=[(2, 1), (492038381, 1)]) (.cons p2 (.cons p492038381 .nil)) (by decide +kernel)
private theorem p22877 : Nat.Prime 22877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p984077033 : Nat.Prime 984077033 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (283, 1), (22877, 1)]) (.cons p2 (.cons p19 (.cons p283 (.cons p22877 .nil)))) (by decide +kernel)
private theorem row7841 : Covered 7841 7842 :=
  one (certified_pair (j:=7841) (d:=135) p984076763 p984077033 (by decide +kernel))
private theorem p984326737 : Nat.Prime 984326737 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1), (503, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p503 (.cons p691 .nil))))) (by decide +kernel)
private theorem p9137 : Nat.Prime 9137 :=
  certified_prime (a:=3) (f:=[(2, 4), (571, 1)]) (.cons p2 (.cons p571 .nil)) (by decide +kernel)
private theorem p984329011 : Nat.Prime 984329011 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 4), (5, 1), (7, 1), (19, 1), (9137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p9137 .nil)))))) (by decide +kernel)
private theorem row7842 : Covered 7842 7843 :=
  one (certified_pair (j:=7842) (d:=1137) p984326737 p984329011 (by decide +kernel))
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p1285351 : Nat.Prime 1285351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p984578867 : Nat.Prime 984578867 :=
  certified_prime (a:=2) (f:=[(2, 1), (383, 1), (1285351, 1)]) (.cons p2 (.cons p383 (.cons p1285351 .nil))) (by decide +kernel)
private theorem p984578897 : Nat.Prime 984578897 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (79, 1), (223, 1), (499, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p223 (.cons p499 .nil))))) (by decide +kernel)
private theorem row7843 : Covered 7843 7844 :=
  one (certified_pair (j:=7843) (d:=15) p984578867 p984578897 (by decide +kernel))
private theorem p9781 : Nat.Prime 9781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p3971087 : Nat.Prime 3971087 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (9781, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p9781 .nil)))) (by decide +kernel)
private theorem p984829577 : Nat.Prime 984829577 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (3971087, 1)]) (.cons p2 (.cons p31 (.cons p3971087 .nil))) (by decide +kernel)
private theorem p26839 : Nat.Prime 26839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p984830267 : Nat.Prime 984830267 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2621, 1), (26839, 1)]) (.cons p2 (.cons p7 (.cons p2621 (.cons p26839 .nil)))) (by decide +kernel)
private theorem row7844 : Covered 7844 7845 :=
  one (certified_pair (j:=7844) (d:=345) p984829577 p984830267 (by decide +kernel))
private theorem p155621 : Nat.Prime 155621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p251 .nil)))) (by decide +kernel)
private theorem p985080931 : Nat.Prime 985080931 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (211, 1), (155621, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 (.cons p155621 .nil))))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p44809 : Nat.Prime 44809 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p1867 .nil))) (by decide +kernel)
private theorem p985081057 : Nat.Prime 985081057 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 1), (229, 1), (44809, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p44809 .nil)))) (by decide +kernel)
private theorem row7845 : Covered 7845 7846 :=
  one (certified_pair (j:=7845) (d:=63) p985080931 p985081057 (by decide +kernel))
private theorem p31699 : Nat.Prime 31699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (587, 1)]) (.cons p2 (.cons p3 (.cons p587 .nil))) (by decide +kernel)
private theorem p985331717 : Nat.Prime 985331717 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (409, 1), (31699, 1)]) (.cons p2 (.cons p19 (.cons p409 (.cons p31699 .nil)))) (by decide +kernel)
private theorem p7687 : Nat.Prime 7687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p76871 : Nat.Prime 76871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7687, 1)]) (.cons p2 (.cons p5 (.cons p7687 .nil))) (by decide +kernel)
private theorem p985332479 : Nat.Prime 985332479 :=
  certified_prime (a:=37) (f:=[(2, 1), (13, 1), (17, 1), (29, 1), (76871, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p29 (.cons p76871 .nil))))) (by decide +kernel)
private theorem row7846 : Covered 7846 7847 :=
  one (certified_pair (j:=7846) (d:=381) p985331717 p985332479 (by decide +kernel))
private theorem p985583201 : Nat.Prime 985583201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (7, 1), (19, 1), (59, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p59 (.cons p157 .nil)))))) (by decide +kernel)
private theorem p11161 : Nat.Prime 11161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p985583267 : Nat.Prime 985583267 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (659, 1), (11161, 1)]) (.cons p2 (.cons p67 (.cons p659 (.cons p11161 .nil)))) (by decide +kernel)
private theorem row7847 : Covered 7847 7848 :=
  one (certified_pair (j:=7847) (d:=33) p985583201 p985583267 (by decide +kernel))
private theorem p188857 : Nat.Prime 188857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (43, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 .nil)))) (by decide +kernel)
private theorem p10953707 : Nat.Prime 10953707 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (188857, 1)]) (.cons p2 (.cons p29 (.cons p188857 .nil))) (by decide +kernel)
private theorem p985833631 : Nat.Prime 985833631 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (10953707, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10953707 .nil)))) (by decide +kernel)
private theorem p978011 : Nat.Prime 978011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p523 .nil))))) (by decide +kernel)
private theorem p11736133 : Nat.Prime 11736133 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (978011, 1)]) (.cons p2 (.cons p3 (.cons p978011 .nil))) (by decide +kernel)
private theorem p985835173 : Nat.Prime 985835173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (11736133, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11736133 .nil)))) (by decide +kernel)
private theorem row7848 : Covered 7848 7849 :=
  one (certified_pair (j:=7848) (d:=771) p985833631 p985835173 (by decide +kernel))
private theorem p8779 : Nat.Prime 8779 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p35117 : Nat.Prime 35117 :=
  certified_prime (a:=2) (f:=[(2, 2), (8779, 1)]) (.cons p2 (.cons p8779 .nil)) (by decide +kernel)
private theorem p7585273 : Nat.Prime 7585273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (35117, 1)]) (.cons p2 (.cons p3 (.cons p35117 .nil))) (by decide +kernel)
private theorem p986085491 : Nat.Prime 986085491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (7585273, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p7585273 .nil)))) (by decide +kernel)
private theorem p15373 : Nat.Prime 15373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p986085713 : Nat.Prime 986085713 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (211, 1), (15373, 1)]) (.cons p2 (.cons p19 (.cons p211 (.cons p15373 .nil)))) (by decide +kernel)
private theorem row7849 : Covered 7849 7850 :=
  one (certified_pair (j:=7849) (d:=111) p986085491 p986085713 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12613 : Nat.Prime 12613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p49316831 : Nat.Prime 49316831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (12613, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p12613 .nil))))) (by decide +kernel)
private theorem p986336621 : Nat.Prime 986336621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (49316831, 1)]) (.cons p2 (.cons p5 (.cons p49316831 .nil))) (by decide +kernel)
private theorem p16787 : Nat.Prime 16787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p13328879 : Nat.Prime 13328879 :=
  certified_prime (a:=7) (f:=[(2, 1), (397, 1), (16787, 1)]) (.cons p2 (.cons p397 (.cons p16787 .nil))) (by decide +kernel)
private theorem p986337047 : Nat.Prime 986337047 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (13328879, 1)]) (.cons p2 (.cons p37 (.cons p13328879 .nil))) (by decide +kernel)
private theorem row7850 : Covered 7850 7851 :=
  one (certified_pair (j:=7850) (d:=213) p986336621 p986337047 (by decide +kernel))
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p986587993 : Nat.Prime 986587993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13, 1), (73, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 (.cons p4813 .nil))))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p63487 : Nat.Prime 63487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3527, 1)]) (.cons p2 (.cons p3 (.cons p3527 .nil))) (by decide +kernel)
private theorem p4444091 : Nat.Prime 4444091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (63487, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p63487 .nil)))) (by decide +kernel)
private theorem p986588203 : Nat.Prime 986588203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (4444091, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p4444091 .nil)))) (by decide +kernel)
private theorem row7851 : Covered 7851 7852 :=
  one (certified_pair (j:=7851) (d:=105) p986587993 p986588203 (by decide +kernel))
private theorem p5193889 : Nat.Prime 5193889 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (59, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p131 .nil))))) (by decide +kernel)
private theorem p986838911 : Nat.Prime 986838911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (5193889, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p5193889 .nil)))) (by decide +kernel)
private theorem p986839877 : Nat.Prime 986839877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (79, 1), (7673, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p79 (.cons p7673 .nil))))) (by decide +kernel)
private theorem row7852 : Covered 7852 7853 :=
  one (certified_pair (j:=7852) (d:=483) p986838911 p986839877 (by decide +kernel))
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p987090281 : Nat.Prime 987090281 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (19, 1), (71, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p71 (.cons p1663 .nil)))))) (by decide +kernel)
private theorem p987091163 : Nat.Prime 987091163 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (163, 1), (277, 1), (643, 1)]) (.cons p2 (.cons p17 (.cons p163 (.cons p277 (.cons p643 .nil))))) (by decide +kernel)
private theorem row7853 : Covered 7853 7854 :=
  one (certified_pair (j:=7853) (d:=441) p987090281 p987091163 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p34297 : Nat.Prime 34297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p1429 .nil))) (by decide +kernel)
private theorem p164557007 : Nat.Prime 164557007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2399, 1), (34297, 1)]) (.cons p2 (.cons p2399 (.cons p34297 .nil))) (by decide +kernel)
private theorem p987342043 : Nat.Prime 987342043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (164557007, 1)]) (.cons p2 (.cons p3 (.cons p164557007 .nil))) (by decide +kernel)
private theorem p94573 : Nat.Prime 94573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (37, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p71 .nil)))) (by decide +kernel)
private theorem p987342121 : Nat.Prime 987342121 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (94573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p94573 .nil))))) (by decide +kernel)
private theorem row7854 : Covered 7854 7855 :=
  one (certified_pair (j:=7854) (d:=39) p987342043 p987342121 (by decide +kernel))
private theorem p213119 : Nat.Prime 213119 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (41, 1), (113, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p113 .nil)))) (by decide +kernel)
private theorem p987593447 : Nat.Prime 987593447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (331, 1), (213119, 1)]) (.cons p2 (.cons p7 (.cons p331 (.cons p213119 .nil)))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p123449 : Nat.Prime 123449 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (1187, 1)]) (.cons p2 (.cons p13 (.cons p1187 .nil))) (by decide +kernel)
private theorem p987593 : Nat.Prime 987593 :=
  certified_prime (a:=3) (f:=[(2, 3), (123449, 1)]) (.cons p2 (.cons p123449 .nil)) (by decide +kernel)
private theorem p1975187 : Nat.Prime 1975187 :=
  certified_prime (a:=2) (f:=[(2, 1), (987593, 1)]) (.cons p2 (.cons p987593 .nil)) (by decide +kernel)
private theorem p987593501 : Nat.Prime 987593501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (1975187, 1)]) (.cons p2 (.cons p5 (.cons p1975187 .nil))) (by decide +kernel)
private theorem row7855 : Covered 7855 7856 :=
  one (certified_pair (j:=7855) (d:=27) p987593447 p987593501 (by decide +kernel))
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p987844577 : Nat.Prime 987844577 :=
  certified_prime (a:=3) (f:=[(2, 5), (3931, 1), (7853, 1)]) (.cons p2 (.cons p3931 (.cons p7853 .nil))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 :=
  certified_prime (a:=2) (f:=[(2, 1), (4793, 1)]) (.cons p2 (.cons p4793 .nil)) (by decide +kernel)
private theorem p1342181 : Nat.Prime 1342181 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (9587, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9587 .nil)))) (by decide +kernel)
private theorem p493922609 : Nat.Prime 493922609 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (1342181, 1)]) (.cons p2 (.cons p23 (.cons p1342181 .nil))) (by decide +kernel)
private theorem p987845219 : Nat.Prime 987845219 :=
  certified_prime (a:=2) (f:=[(2, 1), (493922609, 1)]) (.cons p2 (.cons p493922609 .nil)) (by decide +kernel)
private theorem row7856 : Covered 7856 7857 :=
  one (certified_pair (j:=7856) (d:=321) p987844577 p987845219 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p4705219 : Nat.Prime 4705219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (107, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p349 .nil))))) (by decide +kernel)
private theorem p988095991 : Nat.Prime 988095991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (4705219, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p4705219 .nil))))) (by decide +kernel)
private theorem p266477 : Nat.Prime 266477 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (31, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p307 .nil)))) (by decide +kernel)
private theorem p988096717 : Nat.Prime 988096717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1), (266477, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p266477 .nil)))) (by decide +kernel)
private theorem row7857 : Covered 7857 7858 :=
  one (certified_pair (j:=7857) (d:=363) p988095991 p988096717 (by decide +kernel))
private theorem p16763 : Nat.Prime 16763 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p737573 : Nat.Prime 737573 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (16763, 1)]) (.cons p2 (.cons p11 (.cons p16763 .nil))) (by decide +kernel)
private theorem p988347821 : Nat.Prime 988347821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (737573, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p737573 .nil)))) (by decide +kernel)
private theorem p15161 : Nat.Prime 15161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p379 .nil))) (by decide +kernel)
private theorem p30323 : Nat.Prime 30323 :=
  certified_prime (a:=2) (f:=[(2, 1), (15161, 1)]) (.cons p2 (.cons p15161 .nil)) (by decide +kernel)
private theorem p988347863 : Nat.Prime 988347863 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (379, 1), (30323, 1)]) (.cons p2 (.cons p43 (.cons p379 (.cons p30323 .nil)))) (by decide +kernel)
private theorem row7858 : Covered 7858 7859 :=
  one (certified_pair (j:=7858) (d:=21) p988347821 p988347863 (by decide +kernel))
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p83737 : Nat.Prime 83737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1163, 1)]) (.cons p2 (.cons p3 (.cons p1163 .nil))) (by decide +kernel)
private theorem p988599023 : Nat.Prime 988599023 :=
  certified_prime (a:=5) (f:=[(2, 1), (5903, 1), (83737, 1)]) (.cons p2 (.cons p5903 (.cons p83737 .nil))) (by decide +kernel)
private theorem p449363 : Nat.Prime 449363 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (2707, 1)]) (.cons p2 (.cons p83 (.cons p2707 .nil))) (by decide +kernel)
private theorem p898727 : Nat.Prime 898727 :=
  certified_prime (a:=5) (f:=[(2, 1), (449363, 1)]) (.cons p2 (.cons p449363 .nil)) (by decide +kernel)
private theorem p988599701 : Nat.Prime 988599701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 1), (898727, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p898727 .nil)))) (by decide +kernel)
private theorem row7859 : Covered 7859 7860 :=
  one (certified_pair (j:=7859) (d:=339) p988599023 p988599701 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p988850857 : Nat.Prime 988850857 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (59, 1), (67, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p67 (.cons p1489 .nil)))))) (by decide +kernel)
private theorem p3662411 : Nat.Prime 3662411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (73, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p73 (.cons p173 .nil))))) (by decide +kernel)
private theorem p988850971 : Nat.Prime 988850971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (3662411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3662411 .nil)))) (by decide +kernel)
private theorem row7860 : Covered 7860 7861 :=
  one (certified_pair (j:=7860) (d:=57) p988850857 p988850971 (by decide +kernel))
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p46957 : Nat.Prime 46957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p43 .nil))))) (by decide +kernel)
private theorem p989102249 : Nat.Prime 989102249 :=
  certified_prime (a:=3) (f:=[(2, 3), (2633, 1), (46957, 1)]) (.cons p2 (.cons p2633 (.cons p46957 .nil))) (by decide +kernel)
private theorem p13619 : Nat.Prime 13619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p11 (.cons p619 .nil))) (by decide +kernel)
private theorem p27239 : Nat.Prime 27239 :=
  certified_prime (a:=7) (f:=[(2, 1), (13619, 1)]) (.cons p2 (.cons p13619 .nil)) (by decide +kernel)
private theorem p5556757 : Nat.Prime 5556757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (27239, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p27239 .nil)))) (by decide +kernel)
private theorem p989102747 : Nat.Prime 989102747 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (5556757, 1)]) (.cons p2 (.cons p89 (.cons p5556757 .nil))) (by decide +kernel)
private theorem row7861 : Covered 7861 7862 :=
  one (certified_pair (j:=7861) (d:=249) p989102249 p989102747 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p87631 : Nat.Prime 87631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p127 .nil))))) (by decide +kernel)
private theorem p989353991 : Nat.Prime 989353991 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1129, 1), (87631, 1)]) (.cons p2 (.cons p5 (.cons p1129 (.cons p87631 .nil)))) (by decide +kernel)
private theorem p32917 : Nat.Prime 32917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p1119179 : Nat.Prime 1119179 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (32917, 1)]) (.cons p2 (.cons p17 (.cons p32917 .nil))) (by decide +kernel)
private theorem p989354237 : Nat.Prime 989354237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (1119179, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p1119179 .nil)))) (by decide +kernel)
private theorem row7862 : Covered 7862 7863 :=
  one (certified_pair (j:=7862) (d:=123) p989353991 p989354237 (by decide +kernel))
private theorem p18251 : Nat.Prime 18251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p989605723 : Nat.Prime 989605723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1291, 1), (18251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1291 (.cons p18251 .nil))))) (by decide +kernel)
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p989605801 : Nat.Prime 989605801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (137, 1), (4013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p4013 .nil))))) (by decide +kernel)
private theorem row7863 : Covered 7863 7864 :=
  one (certified_pair (j:=7863) (d:=39) p989605723 p989605801 (by decide +kernel))
private theorem p78311 : Nat.Prime 78311 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (41, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p191 .nil)))) (by decide +kernel)
private theorem p156623 : Nat.Prime 156623 :=
  certified_prime (a:=5) (f:=[(2, 1), (78311, 1)]) (.cons p2 (.cons p78311 .nil)) (by decide +kernel)
private theorem p989857361 : Nat.Prime 989857361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (79, 1), (156623, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p156623 .nil)))) (by decide +kernel)
private theorem p19219 : Nat.Prime 19219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3203, 1)]) (.cons p2 (.cons p3 (.cons p3203 .nil))) (by decide +kernel)
private theorem p461257 : Nat.Prime 461257 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (19219, 1)]) (.cons p2 (.cons p3 (.cons p19219 .nil))) (by decide +kernel)
private theorem p989857523 : Nat.Prime 989857523 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (37, 1), (461257, 1)]) (.cons p2 (.cons p29 (.cons p37 (.cons p461257 .nil)))) (by decide +kernel)
private theorem row7864 : Covered 7864 7865 :=
  one (certified_pair (j:=7864) (d:=81) p989857361 p989857523 (by decide +kernel))
private theorem p311551 : Nat.Prime 311551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p67 .nil))))) (by decide +kernel)
private theorem p990109079 : Nat.Prime 990109079 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (227, 1), (311551, 1)]) (.cons p2 (.cons p7 (.cons p227 (.cons p311551 .nil)))) (by decide +kernel)
private theorem p10099 : Nat.Prime 10099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p302971 : Nat.Prime 302971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (10099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10099 .nil)))) (by decide +kernel)
private theorem p990109229 : Nat.Prime 990109229 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (43, 1), (302971, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p302971 .nil)))) (by decide +kernel)
private theorem row7865 : Covered 7865 7866 :=
  one (certified_pair (j:=7865) (d:=75) p990109079 p990109229 (by decide +kernel))
private theorem p990360577 : Nat.Prime 990360577 :=
  certified_prime (a:=5) (f:=[(2, 10), (3, 2), (41, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p2621 .nil)))) (by decide +kernel)
private theorem p15647 : Nat.Prime 15647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7823, 1)]) (.cons p2 (.cons p7823 .nil)) (by decide +kernel)
private theorem p990361219 : Nat.Prime 990361219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (137, 1), (15647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p137 (.cons p15647 .nil)))))) (by decide +kernel)
private theorem row7866 : Covered 7866 7867 :=
  one (certified_pair (j:=7866) (d:=321) p990360577 p990361219 (by decide +kernel))
private theorem p502339 : Nat.Prime 502339 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (29, 1), (2887, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2887 .nil)))) (by decide +kernel)
private theorem p990612509 : Nat.Prime 990612509 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (502339, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p502339 .nil)))) (by decide +kernel)
private theorem p5237 : Nat.Prime 5237 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p345643 : Nat.Prime 345643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (5237, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5237 .nil)))) (by decide +kernel)
private theorem p990612839 : Nat.Prime 990612839 :=
  certified_prime (a:=13) (f:=[(2, 1), (1433, 1), (345643, 1)]) (.cons p2 (.cons p1433 (.cons p345643 .nil))) (by decide +kernel)
private theorem row7867 : Covered 7867 7868 :=
  one (certified_pair (j:=7867) (d:=165) p990612509 p990612839 (by decide +kernel))
private theorem p2831039 : Nat.Prime 2831039 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (29, 1), (367, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p367 .nil))))) (by decide +kernel)
private theorem p990863651 : Nat.Prime 990863651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (2831039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2831039 .nil)))) (by decide +kernel)
private theorem p32941 : Nat.Prime 32941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p30964541 : Nat.Prime 30964541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (32941, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p32941 .nil)))) (by decide +kernel)
private theorem p990865313 : Nat.Prime 990865313 :=
  certified_prime (a:=3) (f:=[(2, 5), (30964541, 1)]) (.cons p2 (.cons p30964541 .nil)) (by decide +kernel)
private theorem row7868 : Covered 7868 7869 :=
  one (certified_pair (j:=7868) (d:=831) p990863651 p990865313 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p991116211 : Nat.Prime 991116211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (1783, 1), (2647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1783 (.cons p2647 .nil)))))) (by decide +kernel)
private theorem p2294251 : Nat.Prime 2294251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p991116433 : Nat.Prime 991116433 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (2294251, 1)]) (.cons p2 (.cons p3 (.cons p2294251 .nil))) (by decide +kernel)
private theorem row7869 : Covered 7869 7870 :=
  one (certified_pair (j:=7869) (d:=111) p991116211 p991116433 (by decide +kernel))
private theorem p1906477 : Nat.Prime 1906477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p101 .nil))))) (by decide +kernel)
private theorem p991368041 : Nat.Prime 991368041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (1906477, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1906477 .nil)))) (by decide +kernel)
private theorem p165173 : Nat.Prime 165173 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p347 .nil)))) (by decide +kernel)
private theorem p991368347 : Nat.Prime 991368347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3001, 1), (165173, 1)]) (.cons p2 (.cons p3001 (.cons p165173 .nil))) (by decide +kernel)
private theorem row7870 : Covered 7870 7871 :=
  one (certified_pair (j:=7870) (d:=153) p991368041 p991368347 (by decide +kernel))
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p89561 : Nat.Prime 89561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2239, 1)]) (.cons p2 (.cons p5 (.cons p2239 .nil))) (by decide +kernel)
private theorem p991619393 : Nat.Prime 991619393 :=
  certified_prime (a:=3) (f:=[(2, 6), (173, 1), (89561, 1)]) (.cons p2 (.cons p173 (.cons p89561 .nil))) (by decide +kernel)
private theorem p619763 : Nat.Prime 619763 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (13, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p197 .nil)))) (by decide +kernel)
private theorem p495810401 : Nat.Prime 495810401 :=
  certified_prime (a:=17) (f:=[(2, 5), (5, 2), (619763, 1)]) (.cons p2 (.cons p5 (.cons p619763 .nil))) (by decide +kernel)
private theorem p991620803 : Nat.Prime 991620803 :=
  certified_prime (a:=2) (f:=[(2, 1), (495810401, 1)]) (.cons p2 (.cons p495810401 .nil)) (by decide +kernel)
private theorem row7871 : Covered 7871 7872 :=
  one (certified_pair (j:=7871) (d:=705) p991619393 p991620803 (by decide +kernel))
private theorem p46751 : Nat.Prime 46751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p374009 : Nat.Prime 374009 :=
  certified_prime (a:=3) (f:=[(2, 3), (46751, 1)]) (.cons p2 (.cons p46751 .nil)) (by decide +kernel)
private theorem p991871869 : Nat.Prime 991871869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (374009, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p374009 .nil))))) (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p3307 : Nat.Prime 3307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p19843 : Nat.Prime 19843 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (3307, 1)]) (.cons p2 (.cons p3 (.cons p3307 .nil))) (by decide +kernel)
private theorem p991872199 : Nat.Prime 991872199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2777, 1), (19843, 1)]) (.cons p2 (.cons p3 (.cons p2777 (.cons p19843 .nil)))) (by decide +kernel)
private theorem row7872 : Covered 7872 7873 :=
  one (certified_pair (j:=7872) (d:=165) p991871869 p991872199 (by decide +kernel))
private theorem p13841 : Nat.Prime 13841 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p7086593 : Nat.Prime 7086593 :=
  certified_prime (a:=3) (f:=[(2, 9), (13841, 1)]) (.cons p2 (.cons p13841 .nil)) (by decide +kernel)
private theorem p992123021 : Nat.Prime 992123021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (7086593, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7086593 .nil)))) (by decide +kernel)
private theorem p11536337 : Nat.Prime 11536337 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (17, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p73 (.cons p83 .nil))))) (by decide +kernel)
private theorem p992124983 : Nat.Prime 992124983 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (11536337, 1)]) (.cons p2 (.cons p43 (.cons p11536337 .nil))) (by decide +kernel)
private theorem row7873 : Covered 7873 7874 :=
  one (certified_pair (j:=7873) (d:=981) p992123021 p992124983 (by decide +kernel))
private theorem p499183 : Nat.Prime 499183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p307 .nil)))) (by decide +kernel)
private theorem p496187903 : Nat.Prime 496187903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (499183, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p499183 .nil)))) (by decide +kernel)
private theorem p992375807 : Nat.Prime 992375807 :=
  certified_prime (a:=5) (f:=[(2, 1), (496187903, 1)]) (.cons p2 (.cons p496187903 .nil)) (by decide +kernel)
private theorem p448633 : Nat.Prime 448633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (31, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p67 .nil)))) (by decide +kernel)
private theorem p992376197 : Nat.Prime 992376197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (448633, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p448633 .nil)))) (by decide +kernel)
private theorem row7874 : Covered 7874 7875 :=
  one (certified_pair (j:=7874) (d:=195) p992375807 p992376197 (by decide +kernel))
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p165437893 : Nat.Prime 165437893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1039, 1), (4423, 1)]) (.cons p2 (.cons p3 (.cons p1039 (.cons p4423 .nil)))) (by decide +kernel)
private theorem p992627359 : Nat.Prime 992627359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (165437893, 1)]) (.cons p2 (.cons p3 (.cons p165437893 .nil))) (by decide +kernel)
private theorem p115853 : Nat.Prime 115853 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2633, 1)]) (.cons p2 (.cons p11 (.cons p2633 .nil))) (by decide +kernel)
private theorem p4865827 : Nat.Prime 4865827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (115853, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p115853 .nil)))) (by decide +kernel)
private theorem p992628709 : Nat.Prime 992628709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (4865827, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4865827 .nil)))) (by decide +kernel)
private theorem row7875 : Covered 7875 7876 :=
  one (certified_pair (j:=7875) (d:=675) p992627359 p992628709 (by decide +kernel))
private theorem p187477 : Nat.Prime 187477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p919 .nil)))) (by decide +kernel)
private theorem p749909 : Nat.Prime 749909 :=
  certified_prime (a:=2) (f:=[(2, 2), (187477, 1)]) (.cons p2 (.cons p187477 .nil)) (by decide +kernel)
private theorem p496439759 : Nat.Prime 496439759 :=
  certified_prime (a:=7) (f:=[(2, 1), (331, 1), (749909, 1)]) (.cons p2 (.cons p331 (.cons p749909 .nil))) (by decide +kernel)
private theorem p992879519 : Nat.Prime 992879519 :=
  certified_prime (a:=7) (f:=[(2, 1), (496439759, 1)]) (.cons p2 (.cons p496439759 .nil)) (by decide +kernel)
private theorem p1477501 : Nat.Prime 1477501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 4), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p248220169 : Nat.Prime 248220169 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (1477501, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1477501 .nil)))) (by decide +kernel)
private theorem p992880677 : Nat.Prime 992880677 :=
  certified_prime (a:=2) (f:=[(2, 2), (248220169, 1)]) (.cons p2 (.cons p248220169 .nil)) (by decide +kernel)
private theorem row7876 : Covered 7876 7877 :=
  one (certified_pair (j:=7876) (d:=579) p992879519 p992880677 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p993132029 : Nat.Prime 993132029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (653, 1), (1873, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p653 (.cons p1873 .nil))))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p993132359 : Nat.Prime 993132359 :=
  certified_prime (a:=7) (f:=[(2, 1), (379, 1), (1049, 1), (1249, 1)]) (.cons p2 (.cons p379 (.cons p1049 (.cons p1249 .nil)))) (by decide +kernel)
private theorem row7877 : Covered 7877 7878 :=
  one (certified_pair (j:=7877) (d:=165) p993132029 p993132359 (by decide +kernel))
private theorem p13309 : Nat.Prime 13309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p82781981 : Nat.Prime 82781981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (311, 1), (13309, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p13309 .nil)))) (by decide +kernel)
private theorem p993383773 : Nat.Prime 993383773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (82781981, 1)]) (.cons p2 (.cons p3 (.cons p82781981 .nil))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p23011 : Nat.Prime 23011 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p59 .nil))))) (by decide +kernel)
private theorem p993384871 : Nat.Prime 993384871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1439, 1), (23011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1439 (.cons p23011 .nil))))) (by decide +kernel)
private theorem row7878 : Covered 7878 7879 :=
  one (certified_pair (j:=7878) (d:=549) p993383773 p993384871 (by decide +kernel))
private theorem p26107 : Nat.Prime 26107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p229 .nil)))) (by decide +kernel)
private theorem p261071 : Nat.Prime 261071 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (26107, 1)]) (.cons p2 (.cons p5 (.cons p26107 .nil))) (by decide +kernel)
private theorem p993636227 : Nat.Prime 993636227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (173, 1), (261071, 1)]) (.cons p2 (.cons p11 (.cons p173 (.cons p261071 .nil)))) (by decide +kernel)
private theorem p3881393 : Nat.Prime 3881393 :=
  certified_prime (a:=3) (f:=[(2, 4), (367, 1), (661, 1)]) (.cons p2 (.cons p367 (.cons p661 .nil))) (by decide +kernel)
private theorem p7762787 : Nat.Prime 7762787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3881393, 1)]) (.cons p2 (.cons p3881393 .nil)) (by decide +kernel)
private theorem p993636737 : Nat.Prime 993636737 :=
  certified_prime (a:=3) (f:=[(2, 7), (7762787, 1)]) (.cons p2 (.cons p7762787 .nil)) (by decide +kernel)
private theorem row7879 : Covered 7879 7880 :=
  one (certified_pair (j:=7879) (d:=255) p993636227 p993636737 (by decide +kernel))
private theorem p993888149 : Nat.Prime 993888149 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (83, 1), (8779, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p83 (.cons p8779 .nil))))) (by decide +kernel)
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p993889199 : Nat.Prime 993889199 :=
  certified_prime (a:=7) (f:=[(2, 1), (139, 1), (347, 1), (10303, 1)]) (.cons p2 (.cons p139 (.cons p347 (.cons p10303 .nil)))) (by decide +kernel)
private theorem row7880 : Covered 7880 7881 :=
  one (certified_pair (j:=7880) (d:=525) p993888149 p993889199 (by decide +kernel))
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p8803 : Nat.Prime 8803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p994140397 : Nat.Prime 994140397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (3137, 1), (8803, 1)]) (.cons p2 (.cons p3 (.cons p3137 (.cons p8803 .nil)))) (by decide +kernel)
private theorem p297469 : Nat.Prime 297469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (8263, 1)]) (.cons p2 (.cons p3 (.cons p8263 .nil))) (by decide +kernel)
private theorem p994141399 : Nat.Prime 994141399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (557, 1), (297469, 1)]) (.cons p2 (.cons p3 (.cons p557 (.cons p297469 .nil)))) (by decide +kernel)
private theorem row7881 : Covered 7881 7882 :=
  one (certified_pair (j:=7881) (d:=501) p994140397 p994141399 (by decide +kernel))
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p994393031 : Nat.Prime 994393031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (8969, 1), (11087, 1)]) (.cons p2 (.cons p5 (.cons p8969 (.cons p11087 .nil)))) (by decide +kernel)
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p114773 : Nat.Prime 114773 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (4099, 1)]) (.cons p2 (.cons p7 (.cons p4099 .nil))) (by decide +kernel)
private theorem p248598319 : Nat.Prime 248598319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 2), (114773, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p114773 .nil)))) (by decide +kernel)
private theorem p994393277 : Nat.Prime 994393277 :=
  certified_prime (a:=2) (f:=[(2, 2), (248598319, 1)]) (.cons p2 (.cons p248598319 .nil)) (by decide +kernel)
private theorem row7882 : Covered 7882 7883 :=
  one (certified_pair (j:=7882) (d:=123) p994393031 p994393277 (by decide +kernel))
private theorem p47527 : Nat.Prime 47527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 2)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p62165317 : Nat.Prime 62165317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (109, 1), (47527, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p47527 .nil)))) (by decide +kernel)
private theorem p994645073 : Nat.Prime 994645073 :=
  certified_prime (a:=3) (f:=[(2, 4), (62165317, 1)]) (.cons p2 (.cons p62165317 .nil)) (by decide +kernel)
private theorem p2162273 : Nat.Prime 2162273 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 3), (197, 1)]) (.cons p2 (.cons p7 (.cons p197 .nil))) (by decide +kernel)
private theorem p4324547 : Nat.Prime 4324547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2162273, 1)]) (.cons p2 (.cons p2162273 .nil)) (by decide +kernel)
private theorem p994645811 : Nat.Prime 994645811 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (23, 1), (4324547, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p4324547 .nil)))) (by decide +kernel)
private theorem row7883 : Covered 7883 7884 :=
  one (certified_pair (j:=7883) (d:=369) p994645073 p994645811 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p994897621 : Nat.Prime 994897621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (1051, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1051 (.cons p1753 .nil))))) (by decide +kernel)
private theorem p23279 : Nat.Prime 23279 :=
  certified_prime (a:=7) (f:=[(2, 1), (103, 1), (113, 1)]) (.cons p2 (.cons p103 (.cons p113 .nil))) (by decide +kernel)
private theorem p994897903 : Nat.Prime 994897903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (419, 1), (23279, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p419 (.cons p23279 .nil))))) (by decide +kernel)
private theorem row7884 : Covered 7884 7885 :=
  one (certified_pair (j:=7884) (d:=141) p994897621 p994897903 (by decide +kernel))
private theorem p17770537 : Nat.Prime 17770537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 2), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p73 .nil))))) (by decide +kernel)
private theorem p71082149 : Nat.Prime 71082149 :=
  certified_prime (a:=2) (f:=[(2, 2), (17770537, 1)]) (.cons p2 (.cons p17770537 .nil)) (by decide +kernel)
private theorem p995150087 : Nat.Prime 995150087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71082149, 1)]) (.cons p2 (.cons p7 (.cons p71082149 .nil))) (by decide +kernel)
private theorem p995150141 : Nat.Prime 995150141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (149, 1), (419, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p419 (.cons p797 .nil))))) (by decide +kernel)
private theorem row7885 : Covered 7885 7886 :=
  one (certified_pair (j:=7885) (d:=27) p995150087 p995150141 (by decide +kernel))
private theorem p20287 : Nat.Prime 20287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6133 : Nat.Prime 6133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p24533 : Nat.Prime 24533 :=
  certified_prime (a:=2) (f:=[(2, 2), (6133, 1)]) (.cons p2 (.cons p6133 .nil)) (by decide +kernel)
private theorem p995401943 : Nat.Prime 995401943 :=
  certified_prime (a:=5) (f:=[(2, 1), (20287, 1), (24533, 1)]) (.cons p2 (.cons p20287 (.cons p24533 .nil))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p995403053 : Nat.Prime 995403053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (2029, 1), (2503, 1)]) (.cons p2 (.cons p7 (.cons p2029 (.cons p2503 .nil)))) (by decide +kernel)
private theorem row7886 : Covered 7886 7887 :=
  one (certified_pair (j:=7886) (d:=555) p995401943 p995403053 (by decide +kernel))
private theorem p995654857 : Nat.Prime 995654857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (103, 1), (163, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p163 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p995654971 : Nat.Prime 995654971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (29, 1), (101, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p101 (.cons p1259 .nil)))))) (by decide +kernel)
private theorem row7887 : Covered 7887 7888 :=
  one (certified_pair (j:=7887) (d:=57) p995654857 p995654971 (by decide +kernel))
private theorem p9613 : Nat.Prime 9613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p3556811 : Nat.Prime 3556811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (9613, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p9613 .nil)))) (by decide +kernel)
private theorem p497953541 : Nat.Prime 497953541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (3556811, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3556811 .nil)))) (by decide +kernel)
private theorem p995907083 : Nat.Prime 995907083 :=
  certified_prime (a:=2) (f:=[(2, 1), (497953541, 1)]) (.cons p2 (.cons p497953541 .nil)) (by decide +kernel)
private theorem p273601 : Nat.Prime 273601 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p995907641 : Nat.Prime 995907641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (13, 1), (273601, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p273601 .nil))))) (by decide +kernel)
private theorem row7888 : Covered 7888 7889 :=
  one (certified_pair (j:=7888) (d:=279) p995907083 p995907641 (by decide +kernel))
private theorem p87721 : Nat.Prime 87721 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p43 .nil))))) (by decide +kernel)
private theorem p996159677 : Nat.Prime 996159677 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (167, 1), (87721, 1)]) (.cons p2 (.cons p17 (.cons p167 (.cons p87721 .nil)))) (by decide +kernel)
private theorem p72617 : Nat.Prime 72617 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (313, 1)]) (.cons p2 (.cons p29 (.cons p313 .nil))) (by decide +kernel)
private theorem p996160007 : Nat.Prime 996160007 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 3), (72617, 1)]) (.cons p2 (.cons p19 (.cons p72617 .nil))) (by decide +kernel)
private theorem row7889 : Covered 7889 7890 :=
  one (certified_pair (j:=7889) (d:=165) p996159677 p996160007 (by decide +kernel))
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p996412201 : Nat.Prime 996412201 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (131, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 (.cons p1811 .nil)))))) (by decide +kernel)
private theorem p166068751 : Nat.Prime 166068751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 5), (17, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p521 .nil))))) (by decide +kernel)
private theorem p996412507 : Nat.Prime 996412507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (166068751, 1)]) (.cons p2 (.cons p3 (.cons p166068751 .nil))) (by decide +kernel)
private theorem row7890 : Covered 7890 7891 :=
  one (certified_pair (j:=7890) (d:=153) p996412201 p996412507 (by decide +kernel))
private theorem p3114577 : Nat.Prime 3114577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (43, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p503 .nil)))) (by decide +kernel)
private theorem p31145771 : Nat.Prime 31145771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3114577, 1)]) (.cons p2 (.cons p5 (.cons p3114577 .nil))) (by decide +kernel)
private theorem p996664673 : Nat.Prime 996664673 :=
  certified_prime (a:=3) (f:=[(2, 5), (31145771, 1)]) (.cons p2 (.cons p31145771 .nil)) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p86969 : Nat.Prime 86969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1553, 1)]) (.cons p2 (.cons p7 (.cons p1553 .nil))) (by decide +kernel)
private theorem p2609071 : Nat.Prime 2609071 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (86969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p86969 .nil)))) (by decide +kernel)
private theorem p996665123 : Nat.Prime 996665123 :=
  certified_prime (a:=2) (f:=[(2, 1), (191, 1), (2609071, 1)]) (.cons p2 (.cons p191 (.cons p2609071 .nil))) (by decide +kernel)
private theorem row7891 : Covered 7891 7892 :=
  one (certified_pair (j:=7891) (d:=225) p996664673 p996665123 (by decide +kernel))
private theorem p24922921 : Nat.Prime 24922921 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (79, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p79 (.cons p239 .nil)))))) (by decide +kernel)
private theorem p996916841 : Nat.Prime 996916841 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (24922921, 1)]) (.cons p2 (.cons p5 (.cons p24922921 .nil))) (by decide +kernel)
private theorem p996918107 : Nat.Prime 996918107 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 2), (43, 1), (163, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p163 (.cons p197 .nil))))) (by decide +kernel)
private theorem row7892 : Covered 7892 7893 :=
  one (certified_pair (j:=7892) (d:=633) p996916841 p996918107 (by decide +kernel))
private theorem p5011 : Nat.Prime 5011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p997168957 : Nat.Prime 997168957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (103, 1), (5011, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p103 (.cons p5011 .nil)))))) (by decide +kernel)
private theorem p5730869 : Nat.Prime 5730869 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (43, 1), (233, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p43 (.cons p233 .nil))))) (by decide +kernel)
private theorem p997171207 : Nat.Prime 997171207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (5730869, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p5730869 .nil)))) (by decide +kernel)
private theorem row7893 : Covered 7893 7894 :=
  one (certified_pair (j:=7893) (d:=1125) p997168957 p997171207 (by decide +kernel))
private theorem p1009537 : Nat.Prime 1009537 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (11, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p239 .nil)))) (by decide +kernel)
private theorem p997422557 : Nat.Prime 997422557 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (1009537, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p1009537 .nil)))) (by decide +kernel)
private theorem p775601 : Nat.Prime 775601 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (7, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p997422887 : Nat.Prime 997422887 :=
  certified_prime (a:=5) (f:=[(2, 1), (643, 1), (775601, 1)]) (.cons p2 (.cons p643 (.cons p775601 .nil))) (by decide +kernel)
private theorem row7894 : Covered 7894 7895 :=
  one (certified_pair (j:=7894) (d:=165) p997422557 p997422887 (by decide +kernel))
private theorem p84121 : Nat.Prime 84121 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p701 .nil)))) (by decide +kernel)
private theorem p997675061 : Nat.Prime 997675061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (593, 1), (84121, 1)]) (.cons p2 (.cons p5 (.cons p593 (.cons p84121 .nil)))) (by decide +kernel)
private theorem p805877 : Nat.Prime 805877 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (67, 1), (97, 1)]) (.cons p2 (.cons p31 (.cons p67 (.cons p97 .nil)))) (by decide +kernel)
private theorem p997675727 : Nat.Prime 997675727 :=
  certified_prime (a:=5) (f:=[(2, 1), (619, 1), (805877, 1)]) (.cons p2 (.cons p619 (.cons p805877 .nil))) (by decide +kernel)
private theorem row7895 : Covered 7895 7896 :=
  one (certified_pair (j:=7895) (d:=333) p997675061 p997675727 (by decide +kernel))
private theorem p880007 : Nat.Prime 880007 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1), (1753, 1)]) (.cons p2 (.cons p251 (.cons p1753 .nil))) (by decide +kernel)
private theorem p997927939 : Nat.Prime 997927939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (880007, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p880007 .nil)))) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p997928257 : Nat.Prime 997928257 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (13, 1), (83, 1), (4817, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p83 (.cons p4817 .nil))))) (by decide +kernel)
private theorem row7896 : Covered 7896 7897 :=
  one (certified_pair (j:=7896) (d:=159) p997927939 p997928257 (by decide +kernel))
private theorem p998180291 : Nat.Prime 998180291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (59, 1), (227, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p59 (.cons p227 (.cons p257 .nil)))))) (by decide +kernel)
private theorem p21191 : Nat.Prime 21191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p1949573 : Nat.Prime 1949573 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (21191, 1)]) (.cons p2 (.cons p23 (.cons p21191 .nil))) (by decide +kernel)
private theorem p998181377 : Nat.Prime 998181377 :=
  certified_prime (a:=3) (f:=[(2, 9), (1949573, 1)]) (.cons p2 (.cons p1949573 .nil)) (by decide +kernel)
private theorem row7897 : Covered 7897 7898 :=
  one (certified_pair (j:=7897) (d:=543) p998180291 p998181377 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p998433323 : Nat.Prime 998433323 :=
  certified_prime (a:=2) (f:=[(2, 1), (251, 1), (953, 1), (2087, 1)]) (.cons p2 (.cons p251 (.cons p953 (.cons p2087 .nil)))) (by decide +kernel)
private theorem p4160141 : Nat.Prime 4160141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (2633, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p2633 .nil)))) (by decide +kernel)
private theorem p24960847 : Nat.Prime 24960847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4160141, 1)]) (.cons p2 (.cons p3 (.cons p4160141 .nil))) (by decide +kernel)
private theorem p998433881 : Nat.Prime 998433881 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (24960847, 1)]) (.cons p2 (.cons p5 (.cons p24960847 .nil))) (by decide +kernel)
private theorem row7898 : Covered 7898 7899 :=
  one (certified_pair (j:=7898) (d:=279) p998433323 p998433881 (by decide +kernel))
private theorem p998686393 : Nat.Prime 998686393 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (59, 1), (97, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p97 (.cons p661 .nil)))))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p33091 : Nat.Prime 33091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p33289547 : Nat.Prime 33289547 :=
  certified_prime (a:=2) (f:=[(2, 1), (503, 1), (33091, 1)]) (.cons p2 (.cons p503 (.cons p33091 .nil))) (by decide +kernel)
private theorem p998686411 : Nat.Prime 998686411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (33289547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p33289547 .nil)))) (by decide +kernel)
private theorem row7899 : Covered 7899 7900 :=
  one (certified_pair (j:=7899) (d:=9) p998686393 p998686411 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p998939171 : Nat.Prime 998939171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (41, 1), (1097, 1), (2221, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1097 (.cons p2221 .nil))))) (by decide +kernel)
private theorem p20101 : Nat.Prime 20101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p998939297 : Nat.Prime 998939297 :=
  certified_prime (a:=3) (f:=[(2, 5), (1553, 1), (20101, 1)]) (.cons p2 (.cons p1553 (.cons p20101 .nil))) (by decide +kernel)
private theorem row7900 : Covered 7900 7901 :=
  one (certified_pair (j:=7900) (d:=63) p998939171 p998939297 (by decide +kernel))
private theorem p6287 : Nat.Prime 6287 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p449 .nil))) (by decide +kernel)
private theorem p88019 : Nat.Prime 88019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (6287, 1)]) (.cons p2 (.cons p7 (.cons p6287 .nil))) (by decide +kernel)
private theorem p249797923 : Nat.Prime 249797923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (43, 1), (88019, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p88019 .nil))))) (by decide +kernel)
private theorem p999191693 : Nat.Prime 999191693 :=
  certified_prime (a:=2) (f:=[(2, 2), (249797923, 1)]) (.cons p2 (.cons p249797923 .nil)) (by decide +kernel)
private theorem p6488263 : Nat.Prime 6488263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 2), (331, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p331 .nil)))) (by decide +kernel)
private theorem p999192503 : Nat.Prime 999192503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (6488263, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p6488263 .nil)))) (by decide +kernel)
private theorem row7901 : Covered 7901 7902 :=
  one (certified_pair (j:=7901) (d:=405) p999191693 p999192503 (by decide +kernel))
private theorem p841283 : Nat.Prime 841283 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (19, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p131 .nil)))) (by decide +kernel)
private theorem p1682567 : Nat.Prime 1682567 :=
  certified_prime (a:=5) (f:=[(2, 1), (841283, 1)]) (.cons p2 (.cons p841283 .nil)) (by decide +kernel)
private theorem p999444799 : Nat.Prime 999444799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (1682567, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1682567 .nil)))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p11898157 : Nat.Prime 11898157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (499, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p1987 .nil)))) (by decide +kernel)
private theorem p999445189 : Nat.Prime 999445189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (11898157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11898157 .nil)))) (by decide +kernel)
private theorem row7902 : Covered 7902 7903 :=
  one (certified_pair (j:=7902) (d:=195) p999444799 p999445189 (by decide +kernel))
private theorem p26387 : Nat.Prime 26387 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (167, 1)]) (.cons p2 (.cons p79 (.cons p167 .nil))) (by decide +kernel)
private theorem p999697883 : Nat.Prime 999697883 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (997, 1), (26387, 1)]) (.cons p2 (.cons p19 (.cons p997 (.cons p26387 .nil)))) (by decide +kernel)
private theorem p24992449 : Nat.Prime 24992449 :=
  certified_prime (a:=28) (f:=[(2, 6), (3, 1), (13, 1), (17, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p19 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p999697961 : Nat.Prime 999697961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (24992449, 1)]) (.cons p2 (.cons p5 (.cons p24992449 .nil))) (by decide +kernel)
private theorem row7903 : Covered 7903 7904 :=
  one (certified_pair (j:=7903) (d:=39) p999697883 p999697961 (by decide +kernel))
private theorem p20219 : Nat.Prime 20219 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (919, 1)]) (.cons p2 (.cons p11 (.cons p919 .nil))) (by decide +kernel)
private theorem p124993859 : Nat.Prime 124993859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (281, 1), (20219, 1)]) (.cons p2 (.cons p11 (.cons p281 (.cons p20219 .nil)))) (by decide +kernel)
private theorem p999950873 : Nat.Prime 999950873 :=
  certified_prime (a:=3) (f:=[(2, 3), (124993859, 1)]) (.cons p2 (.cons p124993859 .nil)) (by decide +kernel)
private theorem p20023 : Nat.Prime 20023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p71 .nil)))) (by decide +kernel)
private theorem p440507 : Nat.Prime 440507 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (20023, 1)]) (.cons p2 (.cons p11 (.cons p20023 .nil))) (by decide +kernel)
private theorem p999950891 : Nat.Prime 999950891 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (227, 1), (440507, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p440507 .nil)))) (by decide +kernel)
private theorem row7904 : Covered 7904 7905 :=
  one (certified_pair (j:=7904) (d:=9) p999950873 p999950891 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p39719 : Nat.Prime 39719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2837, 1)]) (.cons p2 (.cons p7 (.cons p2837 .nil))) (by decide +kernel)
private theorem p1000203859 : Nat.Prime 1000203859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1399, 1), (39719, 1)]) (.cons p2 (.cons p3 (.cons p1399 (.cons p39719 .nil)))) (by decide +kernel)
private theorem p20837581 : Nat.Prime 20837581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (31, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p659 .nil)))))) (by decide +kernel)
private theorem p1000203889 : Nat.Prime 1000203889 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (20837581, 1)]) (.cons p2 (.cons p3 (.cons p20837581 .nil))) (by decide +kernel)
private theorem row7905 : Covered 7905 7906 :=
  one (certified_pair (j:=7905) (d:=15) p1000203859 p1000203889 (by decide +kernel))
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p183301 : Nat.Prime 183301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 .nil))))) (by decide +kernel)
private theorem p1000456859 : Nat.Prime 1000456859 :=
  certified_prime (a:=2) (f:=[(2, 1), (2729, 1), (183301, 1)]) (.cons p2 (.cons p2729 (.cons p183301 .nil))) (by decide +kernel)
private theorem p67489 : Nat.Prime 67489 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1000456937 : Nat.Prime 1000456937 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (109, 1), (67489, 1)]) (.cons p2 (.cons p17 (.cons p109 (.cons p67489 .nil)))) (by decide +kernel)
private theorem row7906 : Covered 7906 7907 :=
  one (certified_pair (j:=7906) (d:=39) p1000456859 p1000456937 (by decide +kernel))
private theorem p13537 : Nat.Prime 13537 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p18481 : Nat.Prime 18481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1000709189 : Nat.Prime 1000709189 :=
  certified_prime (a:=2) (f:=[(2, 2), (13537, 1), (18481, 1)]) (.cons p2 (.cons p13537 (.cons p18481 .nil))) (by decide +kernel)
private theorem p1000710719 : Nat.Prime 1000710719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (73, 1), (577, 1), (1697, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p577 (.cons p1697 .nil))))) (by decide +kernel)
private theorem row7907 : Covered 7907 7908 :=
  one (certified_pair (j:=7907) (d:=765) p1000709189 p1000710719 (by decide +kernel))
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p166827121 : Nat.Prime 166827121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (31, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p1319 .nil)))))) (by decide +kernel)
private theorem p1000962727 : Nat.Prime 1000962727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (166827121, 1)]) (.cons p2 (.cons p3 (.cons p166827121 .nil))) (by decide +kernel)
private theorem p23017 : Nat.Prime 23017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p20853403 : Nat.Prime 20853403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (23017, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p23017 .nil)))) (by decide +kernel)
private theorem p83413613 : Nat.Prime 83413613 :=
  certified_prime (a:=2) (f:=[(2, 2), (20853403, 1)]) (.cons p2 (.cons p20853403 .nil)) (by decide +kernel)
private theorem p1000963357 : Nat.Prime 1000963357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (83413613, 1)]) (.cons p2 (.cons p3 (.cons p83413613 .nil))) (by decide +kernel)
private theorem row7908 : Covered 7908 7909 :=
  one (certified_pair (j:=7908) (d:=315) p1000962727 p1000963357 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p1001215823 : Nat.Prime 1001215823 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (1531, 1), (4139, 1)]) (.cons p2 (.cons p79 (.cons p1531 (.cons p4139 .nil)))) (by decide +kernel)
private theorem p7229 : Nat.Prime 7229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (139, 1)]) (.cons p2 (.cons p13 (.cons p139 .nil))) (by decide +kernel)
private theorem p1001216501 : Nat.Prime 1001216501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (277, 1), (7229, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p7229 .nil)))) (by decide +kernel)
private theorem row7909 : Covered 7909 7910 :=
  one (certified_pair (j:=7909) (d:=339) p1001215823 p1001216501 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p14563 : Nat.Prime 14563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p71533457 : Nat.Prime 71533457 :=
  certified_prime (a:=3) (f:=[(2, 4), (307, 1), (14563, 1)]) (.cons p2 (.cons p307 (.cons p14563 .nil))) (by decide +kernel)
private theorem p1001468399 : Nat.Prime 1001468399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (71533457, 1)]) (.cons p2 (.cons p7 (.cons p71533457 .nil))) (by decide +kernel)
private theorem p95233 : Nat.Prime 95233 :=
  certified_prime (a:=5) (f:=[(2, 10), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1001470229 : Nat.Prime 1001470229 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (239, 1), (95233, 1)]) (.cons p2 (.cons p11 (.cons p239 (.cons p95233 .nil)))) (by decide +kernel)
private theorem row7910 : Covered 7910 7911 :=
  one (certified_pair (j:=7910) (d:=915) p1001468399 p1001470229 (by decide +kernel))
private theorem p18869 : Nat.Prime 18869 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (89, 1)]) (.cons p2 (.cons p53 (.cons p89 .nil))) (by decide +kernel)
private theorem p264167 : Nat.Prime 264167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (18869, 1)]) (.cons p2 (.cons p7 (.cons p18869 .nil))) (by decide +kernel)
private theorem p2113337 : Nat.Prime 2113337 :=
  certified_prime (a:=3) (f:=[(2, 3), (264167, 1)]) (.cons p2 (.cons p264167 .nil)) (by decide +kernel)
private theorem p1001721739 : Nat.Prime 1001721739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (2113337, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2113337 .nil)))) (by decide +kernel)
private theorem p13912823 : Nat.Prime 13912823 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 2), (43, 1), (191, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 (.cons p191 .nil))))) (by decide +kernel)
private theorem p1001723257 : Nat.Prime 1001723257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13912823, 1)]) (.cons p2 (.cons p3 (.cons p13912823 .nil))) (by decide +kernel)
private theorem row7911 : Covered 7911 7912 :=
  one (certified_pair (j:=7911) (d:=759) p1001721739 p1001723257 (by decide +kernel))
private theorem p25049389 : Nat.Prime 25049389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (13, 1), (29, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 (.cons p113 .nil)))))) (by decide +kernel)
private theorem p1001975561 : Nat.Prime 1001975561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (25049389, 1)]) (.cons p2 (.cons p5 (.cons p25049389 .nil))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p219059 : Nat.Prime 219059 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (15647, 1)]) (.cons p2 (.cons p7 (.cons p15647 .nil))) (by decide +kernel)
private theorem p1001975867 : Nat.Prime 1001975867 :=
  certified_prime (a:=2) (f:=[(2, 1), (2287, 1), (219059, 1)]) (.cons p2 (.cons p2287 (.cons p219059 .nil))) (by decide +kernel)
private theorem row7912 : Covered 7912 7913 :=
  one (certified_pair (j:=7912) (d:=153) p1001975561 p1001975867 (by decide +kernel))
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p219787 : Nat.Prime 219787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (5233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5233 .nil)))) (by decide +kernel)
private theorem p13187221 : Nat.Prime 13187221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (219787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p219787 .nil)))) (by decide +kernel)
private theorem p1002228797 : Nat.Prime 1002228797 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (13187221, 1)]) (.cons p2 (.cons p19 (.cons p13187221 .nil))) (by decide +kernel)
private theorem p501114563 : Nat.Prime 501114563 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (131, 1), (167, 1), (881, 1)]) (.cons p2 (.cons p13 (.cons p131 (.cons p167 (.cons p881 .nil))))) (by decide +kernel)
private theorem p1002229127 : Nat.Prime 1002229127 :=
  certified_prime (a:=5) (f:=[(2, 1), (501114563, 1)]) (.cons p2 (.cons p501114563 .nil)) (by decide +kernel)
private theorem row7913 : Covered 7913 7914 :=
  one (certified_pair (j:=7913) (d:=165) p1002228797 p1002229127 (by decide +kernel))
private theorem p592483 : Nat.Prime 592483 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (47, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p191 .nil))))) (by decide +kernel)
private theorem p1002481237 : Nat.Prime 1002481237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (592483, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p592483 .nil)))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p95803 : Nat.Prime 95803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2281 .nil)))) (by decide +kernel)
private theorem p1532849 : Nat.Prime 1532849 :=
  certified_prime (a:=3) (f:=[(2, 4), (95803, 1)]) (.cons p2 (.cons p95803 .nil)) (by decide +kernel)
private theorem p1002483247 : Nat.Prime 1002483247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (1532849, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1532849 .nil)))) (by decide +kernel)
private theorem row7914 : Covered 7914 7915 :=
  one (certified_pair (j:=7914) (d:=1005) p1002481237 p1002483247 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p55621 : Nat.Prime 55621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1002735389 : Nat.Prime 1002735389 :=
  certified_prime (a:=2) (f:=[(2, 2), (4507, 1), (55621, 1)]) (.cons p2 (.cons p4507 (.cons p55621 .nil))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p44753 : Nat.Prime 44753 :=
  certified_prime (a:=3) (f:=[(2, 4), (2797, 1)]) (.cons p2 (.cons p2797 .nil)) (by decide +kernel)
private theorem p1002735719 : Nat.Prime 1002735719 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (659, 1), (44753, 1)]) (.cons p2 (.cons p17 (.cons p659 (.cons p44753 .nil)))) (by decide +kernel)
private theorem row7915 : Covered 7915 7916 :=
  one (certified_pair (j:=7915) (d:=165) p1002735389 p1002735719 (by decide +kernel))
private theorem p71642057 : Nat.Prime 71642057 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (353, 1), (1103, 1)]) (.cons p2 (.cons p23 (.cons p353 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p1002988799 : Nat.Prime 1002988799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (71642057, 1)]) (.cons p2 (.cons p7 (.cons p71642057 .nil))) (by decide +kernel)
private theorem p5223901 : Nat.Prime 5223901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (1583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1583 .nil))))) (by decide +kernel)
private theorem p250747249 : Nat.Prime 250747249 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5223901, 1)]) (.cons p2 (.cons p3 (.cons p5223901 .nil))) (by decide +kernel)
private theorem p1002988997 : Nat.Prime 1002988997 :=
  certified_prime (a:=2) (f:=[(2, 2), (250747249, 1)]) (.cons p2 (.cons p250747249 .nil)) (by decide +kernel)
private theorem row7916 : Covered 7916 7917 :=
  one (certified_pair (j:=7916) (d:=99) p1002988799 p1002988997 (by decide +kernel))
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p1003242067 : Nat.Prime 1003242067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (73, 1), (4157, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p73 (.cons p4157 .nil)))))) (by decide +kernel)
private theorem p25031 : Nat.Prime 25031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2503, 1)]) (.cons p2 (.cons p5 (.cons p2503 .nil))) (by decide +kernel)
private theorem p1003242481 : Nat.Prime 1003242481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (167, 1), (25031, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p25031 .nil))))) (by decide +kernel)
private theorem row7917 : Covered 7917 7918 :=
  one (certified_pair (j:=7917) (d:=207) p1003242067 p1003242481 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p275837 : Nat.Prime 275837 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (6269, 1)]) (.cons p2 (.cons p11 (.cons p6269 .nil))) (by decide +kernel)
private theorem p1003495007 : Nat.Prime 1003495007 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (107, 1), (275837, 1)]) (.cons p2 (.cons p17 (.cons p107 (.cons p275837 .nil)))) (by decide +kernel)
private theorem p10453087 : Nat.Prime 10453087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p3607 .nil))))) (by decide +kernel)
private theorem p250874089 : Nat.Prime 250874089 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (10453087, 1)]) (.cons p2 (.cons p3 (.cons p10453087 .nil))) (by decide +kernel)
private theorem p1003496357 : Nat.Prime 1003496357 :=
  certified_prime (a:=2) (f:=[(2, 2), (250874089, 1)]) (.cons p2 (.cons p250874089 .nil)) (by decide +kernel)
private theorem row7918 : Covered 7918 7919 :=
  one (certified_pair (j:=7918) (d:=675) p1003495007 p1003496357 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p528289 : Nat.Prime 528289 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5503, 1)]) (.cons p2 (.cons p3 (.cons p5503 .nil))) (by decide +kernel)
private theorem p1003749101 : Nat.Prime 1003749101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1), (528289, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p528289 .nil)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p43411 : Nat.Prime 43411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p1003749143 : Nat.Prime 1003749143 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1051, 1), (43411, 1)]) (.cons p2 (.cons p11 (.cons p1051 (.cons p43411 .nil)))) (by decide +kernel)
private theorem row7919 : Covered 7919 7920 :=
  one (certified_pair (j:=7919) (d:=21) p1003749101 p1003749143 (by decide +kernel))
private theorem p5647 : Nat.Prime 5647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p90353 : Nat.Prime 90353 :=
  certified_prime (a:=3) (f:=[(2, 4), (5647, 1)]) (.cons p2 (.cons p5647 .nil)) (by decide +kernel)
private theorem p1004002537 : Nat.Prime 1004002537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (463, 1), (90353, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p90353 .nil)))) (by decide +kernel)
private theorem p11383 : Nat.Prime 11383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 .nil)))) (by decide +kernel)
private theorem p45533 : Nat.Prime 45533 :=
  certified_prime (a:=2) (f:=[(2, 2), (11383, 1)]) (.cons p2 (.cons p11383 .nil)) (by decide +kernel)
private theorem p1004002651 : Nat.Prime 1004002651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (7, 2), (45533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p45533 .nil))))) (by decide +kernel)
private theorem row7920 : Covered 7920 7921 :=
  one (certified_pair (j:=7920) (d:=57) p1004002537 p1004002651 (by decide +kernel))
private theorem p1614559 : Nat.Prime 1614559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p1439 .nil))))) (by decide +kernel)
private theorem p1004255699 : Nat.Prime 1004255699 :=
  certified_prime (a:=2) (f:=[(2, 1), (311, 1), (1614559, 1)]) (.cons p2 (.cons p311 (.cons p1614559 .nil))) (by decide +kernel)
private theorem p5923 : Nat.Prime 5923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10597 : Nat.Prime 10597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p883 .nil))) (by decide +kernel)
private theorem p1004256497 : Nat.Prime 1004256497 :=
  certified_prime (a:=3) (f:=[(2, 4), (5923, 1), (10597, 1)]) (.cons p2 (.cons p5923 (.cons p10597 .nil))) (by decide +kernel)
private theorem row7921 : Covered 7921 7922 :=
  one (certified_pair (j:=7921) (d:=399) p1004255699 p1004256497 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p502254773 : Nat.Prime 502254773 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (1973, 1), (2767, 1)]) (.cons p2 (.cons p23 (.cons p1973 (.cons p2767 .nil)))) (by decide +kernel)
private theorem p1004509547 : Nat.Prime 1004509547 :=
  certified_prime (a:=2) (f:=[(2, 1), (502254773, 1)]) (.cons p2 (.cons p502254773 .nil)) (by decide +kernel)
private theorem p25112743 : Nat.Prime 25112743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1567, 1), (2671, 1)]) (.cons p2 (.cons p3 (.cons p1567 (.cons p2671 .nil)))) (by decide +kernel)
private theorem p1004509721 : Nat.Prime 1004509721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (25112743, 1)]) (.cons p2 (.cons p5 (.cons p25112743 .nil))) (by decide +kernel)
private theorem row7922 : Covered 7922 7923 :=
  one (certified_pair (j:=7922) (d:=87) p1004509547 p1004509721 (by decide +kernel))
private theorem p11549 : Nat.Prime 11549 :=
  certified_prime (a:=2) (f:=[(2, 2), (2887, 1)]) (.cons p2 (.cons p2887 .nil)) (by decide +kernel)
private theorem p33492101 : Nat.Prime 33492101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (29, 1), (11549, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p11549 .nil)))) (by decide +kernel)
private theorem p1004763031 : Nat.Prime 1004763031 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (33492101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p33492101 .nil)))) (by decide +kernel)
private theorem p3640447 : Nat.Prime 3640447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (263, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p769 .nil)))) (by decide +kernel)
private theorem p1004763373 : Nat.Prime 1004763373 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (3640447, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3640447 .nil)))) (by decide +kernel)
private theorem row7923 : Covered 7923 7924 :=
  one (certified_pair (j:=7923) (d:=171) p1004763031 p1004763373 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p16519 : Nat.Prime 16519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2753, 1)]) (.cons p2 (.cons p3 (.cons p2753 .nil))) (by decide +kernel)
private theorem p7730893 : Nat.Prime 7730893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (16519, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p16519 .nil)))) (by decide +kernel)
private theorem p1005016091 : Nat.Prime 1005016091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (7730893, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p7730893 .nil)))) (by decide +kernel)
private theorem p1082993 : Nat.Prime 1082993 :=
  certified_prime (a:=3) (f:=[(2, 4), (113, 1), (599, 1)]) (.cons p2 (.cons p113 (.cons p599 .nil))) (by decide +kernel)
private theorem p125627189 : Nat.Prime 125627189 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (1082993, 1)]) (.cons p2 (.cons p29 (.cons p1082993 .nil))) (by decide +kernel)
private theorem p1005017513 : Nat.Prime 1005017513 :=
  certified_prime (a:=3) (f:=[(2, 3), (125627189, 1)]) (.cons p2 (.cons p125627189 .nil)) (by decide +kernel)
private theorem row7924 : Covered 7924 7925 :=
  one (certified_pair (j:=7924) (d:=711) p1005016091 p1005017513 (by decide +kernel))
private theorem p6949 : Nat.Prime 6949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p1005270137 : Nat.Prime 1005270137 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (107, 1), (6949, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p6949 .nil)))) (by decide +kernel)
private theorem p32533 : Nat.Prime 32533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p2711 .nil))) (by decide +kernel)
private theorem p975991 : Nat.Prime 975991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (32533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32533 .nil)))) (by decide +kernel)
private theorem p1005270731 : Nat.Prime 1005270731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (103, 1), (975991, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p975991 .nil)))) (by decide +kernel)
private theorem row7925 : Covered 7925 7926 :=
  one (certified_pair (j:=7925) (d:=297) p1005270137 p1005270731 (by decide +kernel))
private theorem p1005523957 : Nat.Prime 1005523957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (17, 1), (311, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p311 (.cons p587 .nil))))) (by decide +kernel)
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p167587373 : Nat.Prime 167587373 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (439, 1), (5023, 1)]) (.cons p2 (.cons p19 (.cons p439 (.cons p5023 .nil)))) (by decide +kernel)
private theorem p1005524239 : Nat.Prime 1005524239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (167587373, 1)]) (.cons p2 (.cons p3 (.cons p167587373 .nil))) (by decide +kernel)
private theorem row7926 : Covered 7926 7927 :=
  one (certified_pair (j:=7926) (d:=141) p1005523957 p1005524239 (by decide +kernel))
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p1005777761 : Nat.Prime 1005777761 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1), (61, 1), (7927, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p61 (.cons p7927 .nil))))) (by decide +kernel)
private theorem p13009 : Nat.Prime 13009 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p1005777827 : Nat.Prime 1005777827 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (31, 1), (43, 1), (13009, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p43 (.cons p13009 .nil))))) (by decide +kernel)
private theorem row7927 : Covered 7927 7928 :=
  one (certified_pair (j:=7927) (d:=33) p1005777761 p1005777827 (by decide +kernel))
private theorem p14057 : Nat.Prime 14057 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p251 .nil))) (by decide +kernel)
private theorem p125753923 : Nat.Prime 125753923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (71, 1), (14057, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p14057 .nil))))) (by decide +kernel)
private theorem p503015693 : Nat.Prime 503015693 :=
  certified_prime (a:=2) (f:=[(2, 2), (125753923, 1)]) (.cons p2 (.cons p125753923 .nil)) (by decide +kernel)
private theorem p1006031387 : Nat.Prime 1006031387 :=
  certified_prime (a:=2) (f:=[(2, 1), (503015693, 1)]) (.cons p2 (.cons p503015693 .nil)) (by decide +kernel)
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p304489 : Nat.Prime 304489 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (4229, 1)]) (.cons p2 (.cons p3 (.cons p4229 .nil))) (by decide +kernel)
private theorem p1006031657 : Nat.Prime 1006031657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (59, 1), (304489, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p304489 .nil)))) (by decide +kernel)
private theorem row7928 : Covered 7928 7929 :=
  one (certified_pair (j:=7928) (d:=135) p1006031387 p1006031657 (by decide +kernel))
private theorem p132371 : Nat.Prime 132371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1006284343 : Nat.Prime 1006284343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (181, 1), (132371, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p132371 .nil))))) (by decide +kernel)
private theorem p155291 : Nat.Prime 155291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (53, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p293 .nil)))) (by decide +kernel)
private theorem p1863493 : Nat.Prime 1863493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (155291, 1)]) (.cons p2 (.cons p3 (.cons p155291 .nil))) (by decide +kernel)
private theorem p1006286221 : Nat.Prime 1006286221 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (1863493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1863493 .nil)))) (by decide +kernel)
private theorem row7929 : Covered 7929 7930 :=
  one (certified_pair (j:=7929) (d:=939) p1006284343 p1006286221 (by decide +kernel))
private theorem p486721 : Nat.Prime 486721 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1006539029 : Nat.Prime 1006539029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1), (486721, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p486721 .nil)))) (by decide +kernel)
private theorem p217489 : Nat.Prime 217489 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (23, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p197 .nil)))) (by decide +kernel)
private theorem p38713043 : Nat.Prime 38713043 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (217489, 1)]) (.cons p2 (.cons p89 (.cons p217489 .nil))) (by decide +kernel)
private theorem p1006539119 : Nat.Prime 1006539119 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (38713043, 1)]) (.cons p2 (.cons p13 (.cons p38713043 .nil))) (by decide +kernel)
private theorem row7930 : Covered 7930 7931 :=
  one (certified_pair (j:=7930) (d:=45) p1006539029 p1006539119 (by decide +kernel))
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p1154579 : Nat.Prime 1154579 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (3677, 1)]) (.cons p2 (.cons p157 (.cons p3677 .nil))) (by decide +kernel)
private theorem p1006792889 : Nat.Prime 1006792889 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (1154579, 1)]) (.cons p2 (.cons p109 (.cons p1154579 .nil))) (by decide +kernel)
private theorem p130043 : Nat.Prime 130043 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (257, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p257 .nil)))) (by decide +kernel)
private theorem p1006792907 : Nat.Prime 1006792907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (79, 1), (130043, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p130043 .nil)))) (by decide +kernel)
private theorem row7931 : Covered 7931 7932 :=
  one (certified_pair (j:=7931) (d:=9) p1006792889 p1006792907 (by decide +kernel))
private theorem p15137 : Nat.Prime 15137 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p90823 : Nat.Prime 90823 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (15137, 1)]) (.cons p2 (.cons p3 (.cons p15137 .nil))) (by decide +kernel)
private theorem p1998107 : Nat.Prime 1998107 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (90823, 1)]) (.cons p2 (.cons p11 (.cons p90823 .nil))) (by decide +kernel)
private theorem p1007045929 : Nat.Prime 1007045929 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (1998107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1998107 .nil)))) (by decide +kernel)
private theorem p1007047579 : Nat.Prime 1007047579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (163, 1), (353, 1), (2917, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p353 (.cons p2917 .nil))))) (by decide +kernel)
private theorem row7932 : Covered 7932 7933 :=
  one (certified_pair (j:=7932) (d:=825) p1007045929 p1007047579 (by decide +kernel))
private theorem p10639 : Nat.Prime 10639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p100730053 : Nat.Prime 100730053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (263, 1), (10639, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p10639 .nil)))) (by decide +kernel)
private theorem p1007300531 : Nat.Prime 1007300531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (100730053, 1)]) (.cons p2 (.cons p5 (.cons p100730053 .nil))) (by decide +kernel)
private theorem p452923 : Nat.Prime 452923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (29, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p137 .nil))))) (by decide +kernel)
private theorem p1007300753 : Nat.Prime 1007300753 :=
  certified_prime (a:=3) (f:=[(2, 4), (139, 1), (452923, 1)]) (.cons p2 (.cons p139 (.cons p452923 .nil))) (by decide +kernel)
private theorem row7933 : Covered 7933 7934 :=
  one (certified_pair (j:=7933) (d:=111) p1007300531 p1007300753 (by decide +kernel))
private theorem p1007554271 : Nat.Prime 1007554271 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (383, 1), (503, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p383 (.cons p503 (.cons p523 .nil))))) (by decide +kernel)
private theorem p84131 : Nat.Prime 84131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p179 .nil)))) (by decide +kernel)
private theorem p504787 : Nat.Prime 504787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (84131, 1)]) (.cons p2 (.cons p3 (.cons p84131 .nil))) (by decide +kernel)
private theorem p1007554853 : Nat.Prime 1007554853 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1), (504787, 1)]) (.cons p2 (.cons p499 (.cons p504787 .nil))) (by decide +kernel)
private theorem row7934 : Covered 7934 7935 :=
  one (certified_pair (j:=7934) (d:=291) p1007554271 p1007554853 (by decide +kernel))
private theorem p25913 : Nat.Prime 25913 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (79, 1)]) (.cons p2 (.cons p41 (.cons p79 .nil))) (by decide +kernel)
private theorem p1007808397 : Nat.Prime 1007808397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (463, 1), (25913, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p463 (.cons p25913 .nil))))) (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p781247 : Nat.Prime 781247 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (5351, 1)]) (.cons p2 (.cons p73 (.cons p5351 .nil))) (by decide +kernel)
private theorem p1007808631 : Nat.Prime 1007808631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (781247, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p781247 .nil))))) (by decide +kernel)
private theorem row7935 : Covered 7935 7936 :=
  one (certified_pair (j:=7935) (d:=117) p1007808397 p1007808631 (by decide +kernel))
private theorem p1008061619 : Nat.Prime 1008061619 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (103, 1), (137, 1), (1553, 1)]) (.cons p2 (.cons p23 (.cons p103 (.cons p137 (.cons p1553 .nil))))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p58337 : Nat.Prime 58337 :=
  certified_prime (a:=3) (f:=[(2, 5), (1823, 1)]) (.cons p2 (.cons p1823 .nil)) (by decide +kernel)
private theorem p63003961 : Nat.Prime 63003961 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (5, 1), (58337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p58337 .nil)))) (by decide +kernel)
private theorem p1008063377 : Nat.Prime 1008063377 :=
  certified_prime (a:=3) (f:=[(2, 4), (63003961, 1)]) (.cons p2 (.cons p63003961 .nil)) (by decide +kernel)
private theorem row7936 : Covered 7936 7937 :=
  one (certified_pair (j:=7936) (d:=879) p1008061619 p1008063377 (by decide +kernel))
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p25841 : Nat.Prime 25841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1008315821 : Nat.Prime 1008315821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1951, 1), (25841, 1)]) (.cons p2 (.cons p5 (.cons p1951 (.cons p25841 .nil)))) (by decide +kernel)
private theorem p7789 : Nat.Prime 7789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1008317207 : Nat.Prime 1008317207 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (383, 1), (7789, 1)]) (.cons p2 (.cons p13 (.cons p383 (.cons p7789 .nil)))) (by decide +kernel)
private theorem row7937 : Covered 7937 7938 :=
  one (certified_pair (j:=7937) (d:=693) p1008315821 p1008317207 (by decide +kernel))
private theorem p21011869 : Nat.Prime 21011869 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (661, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p661 (.cons p883 .nil)))) (by decide +kernel)
private theorem p1008569713 : Nat.Prime 1008569713 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (21011869, 1)]) (.cons p2 (.cons p3 (.cons p21011869 .nil))) (by decide +kernel)
private theorem p1008571411 : Nat.Prime 1008571411 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (5, 1), (7, 2), (11, 1), (17, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p1223 .nil))))))) (by decide +kernel)
private theorem row7938 : Covered 7938 7939 :=
  one (certified_pair (j:=7938) (d:=849) p1008569713 p1008571411 (by decide +kernel))
private theorem p15762881 : Nat.Prime 15762881 :=
  certified_prime (a:=11) (f:=[(2, 6), (5, 1), (7, 1), (31, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p227 .nil))))) (by decide +kernel)
private theorem p31525763 : Nat.Prime 31525763 :=
  certified_prime (a:=2) (f:=[(2, 1), (15762881, 1)]) (.cons p2 (.cons p15762881 .nil)) (by decide +kernel)
private theorem p1008824417 : Nat.Prime 1008824417 :=
  certified_prime (a:=3) (f:=[(2, 5), (31525763, 1)]) (.cons p2 (.cons p31525763 .nil)) (by decide +kernel)
private theorem p66109 : Nat.Prime 66109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p787 .nil)))) (by decide +kernel)
private theorem p661091 : Nat.Prime 661091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (66109, 1)]) (.cons p2 (.cons p5 (.cons p66109 .nil))) (by decide +kernel)
private theorem p1008824867 : Nat.Prime 1008824867 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (109, 1), (661091, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p661091 .nil)))) (by decide +kernel)
private theorem row7939 : Covered 7939 7940 :=
  one (certified_pair (j:=7939) (d:=225) p1008824417 p1008824867 (by decide +kernel))
private theorem p2119913 : Nat.Prime 2119913 :=
  certified_prime (a:=3) (f:=[(2, 3), (193, 1), (1373, 1)]) (.cons p2 (.cons p193 (.cons p1373 .nil))) (by decide +kernel)
private theorem p1009078589 : Nat.Prime 1009078589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (2119913, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2119913 .nil)))) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p504539459 : Nat.Prime 504539459 :=
  certified_prime (a:=2) (f:=[(2, 1), (197, 1), (613, 1), (2089, 1)]) (.cons p2 (.cons p197 (.cons p613 (.cons p2089 .nil)))) (by decide +kernel)
private theorem p1009078919 : Nat.Prime 1009078919 :=
  certified_prime (a:=7) (f:=[(2, 1), (504539459, 1)]) (.cons p2 (.cons p504539459 .nil)) (by decide +kernel)
private theorem row7940 : Covered 7940 7941 :=
  one (certified_pair (j:=7940) (d:=165) p1009078589 p1009078919 (by decide +kernel))
private theorem p366497 : Nat.Prime 366497 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (881, 1)]) (.cons p2 (.cons p13 (.cons p881 .nil))) (by decide +kernel)
private theorem p1009332739 : Nat.Prime 1009332739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (17, 1), (366497, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p366497 .nil)))) (by decide +kernel)
private theorem p5256943 : Nat.Prime 5256943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (331, 1), (2647, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p2647 .nil)))) (by decide +kernel)
private theorem p1009333057 : Nat.Prime 1009333057 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5256943, 1)]) (.cons p2 (.cons p3 (.cons p5256943 .nil))) (by decide +kernel)
private theorem row7941 : Covered 7941 7942 :=
  one (certified_pair (j:=7941) (d:=159) p1009332739 p1009333057 (by decide +kernel))
private theorem p682153 : Nat.Prime 682153 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (43, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p661 .nil)))) (by decide +kernel)
private theorem p1009586441 : Nat.Prime 1009586441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (37, 1), (682153, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p682153 .nil)))) (by decide +kernel)
private theorem p823481 : Nat.Prime 823481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (17, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p173 .nil))))) (by decide +kernel)
private theorem p1009587707 : Nat.Prime 1009587707 :=
  certified_prime (a:=2) (f:=[(2, 1), (613, 1), (823481, 1)]) (.cons p2 (.cons p613 (.cons p823481 .nil))) (by decide +kernel)
private theorem row7942 : Covered 7942 7943 :=
  one (certified_pair (j:=7942) (d:=633) p1009586441 p1009587707 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p30271 : Nat.Prime 30271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1009 .nil)))) (by decide +kernel)
private theorem p1816261 : Nat.Prime 1816261 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (30271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p30271 .nil)))) (by decide +kernel)
private theorem p1009841117 : Nat.Prime 1009841117 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (1816261, 1)]) (.cons p2 (.cons p139 (.cons p1816261 .nil))) (by decide +kernel)
private theorem p29701219 : Nat.Prime 29701219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (43, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p73 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p1009841447 : Nat.Prime 1009841447 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (29701219, 1)]) (.cons p2 (.cons p17 (.cons p29701219 .nil))) (by decide +kernel)
private theorem row7943 : Covered 7943 7944 :=
  one (certified_pair (j:=7943) (d:=165) p1009841117 p1009841447 (by decide +kernel))
private theorem p84174613 : Nat.Prime 84174613 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (101, 1), (199, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p199 (.cons p349 .nil))))) (by decide +kernel)
private theorem p1010095357 : Nat.Prime 1010095357 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (84174613, 1)]) (.cons p2 (.cons p3 (.cons p84174613 .nil))) (by decide +kernel)
private theorem p20563 : Nat.Prime 20563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p149 .nil)))) (by decide +kernel)
private theorem p1010095687 : Nat.Prime 1010095687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2729, 1), (20563, 1)]) (.cons p2 (.cons p3 (.cons p2729 (.cons p20563 .nil)))) (by decide +kernel)
private theorem row7944 : Covered 7944 7945 :=
  one (certified_pair (j:=7944) (d:=165) p1010095357 p1010095687 (by decide +kernel))
private theorem p1010349341 : Nat.Prime 1010349341 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (13, 1), (109, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p109 (.cons p463 .nil))))))) (by decide +kernel)
private theorem p1010350247 : Nat.Prime 1010350247 :=
  certified_prime (a:=5) (f:=[(2, 1), (353, 1), (409, 1), (3499, 1)]) (.cons p2 (.cons p353 (.cons p409 (.cons p3499 .nil)))) (by decide +kernel)
private theorem row7945 : Covered 7945 7946 :=
  one (certified_pair (j:=7945) (d:=453) p1010349341 p1010350247 (by decide +kernel))
private theorem p1340323 : Nat.Prime 1340323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (7703, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p7703 .nil)))) (by decide +kernel)
private theorem p1010603543 : Nat.Prime 1010603543 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (29, 1), (1340323, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p1340323 .nil)))) (by decide +kernel)
private theorem p2235851 : Nat.Prime 2235851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (97, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p461 .nil)))) (by decide +kernel)
private theorem p1010604653 : Nat.Prime 1010604653 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (2235851, 1)]) (.cons p2 (.cons p113 (.cons p2235851 .nil))) (by decide +kernel)
private theorem row7946 : Covered 7946 7947 :=
  one (certified_pair (j:=7946) (d:=555) p1010603543 p1010604653 (by decide +kernel))
private theorem p4999 : Nat.Prime 4999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1010857789 : Nat.Prime 1010857789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (41, 1), (137, 1), (4999, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p137 (.cons p4999 .nil))))) (by decide +kernel)
private theorem p10657 : Nat.Prime 10657 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p15809 : Nat.Prime 15809 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (19, 1)]) (.cons p2 (.cons p13 (.cons p19 .nil))) (by decide +kernel)
private theorem p1010859079 : Nat.Prime 1010859079 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (10657, 1), (15809, 1)]) (.cons p2 (.cons p3 (.cons p10657 (.cons p15809 .nil)))) (by decide +kernel)
private theorem row7947 : Covered 7947 7948 :=
  one (certified_pair (j:=7947) (d:=645) p1010857789 p1010859079 (by decide +kernel))
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p678599 : Nat.Prime 678599 :=
  certified_prime (a:=11) (f:=[(2, 1), (139, 1), (2441, 1)]) (.cons p2 (.cons p139 (.cons p2441 .nil))) (by decide +kernel)
private theorem p1011112511 : Nat.Prime 1011112511 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (149, 1), (678599, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p678599 .nil)))) (by decide +kernel)
private theorem p9349 : Nat.Prime 9349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p22979843 : Nat.Prime 22979843 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1), (9349, 1)]) (.cons p2 (.cons p1229 (.cons p9349 .nil))) (by decide +kernel)
private theorem p1011113093 : Nat.Prime 1011113093 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (22979843, 1)]) (.cons p2 (.cons p11 (.cons p22979843 .nil))) (by decide +kernel)
private theorem row7948 : Covered 7948 7949 :=
  one (certified_pair (j:=7948) (d:=291) p1011112511 p1011113093 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p5749 : Nat.Prime 5749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p344941 : Nat.Prime 344941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5749, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5749 .nil)))) (by decide +kernel)
private theorem p1011367013 : Nat.Prime 1011367013 :=
  certified_prime (a:=2) (f:=[(2, 2), (733, 1), (344941, 1)]) (.cons p2 (.cons p733 (.cons p344941 .nil))) (by decide +kernel)
private theorem p164183 : Nat.Prime 164183 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (797, 1)]) (.cons p2 (.cons p103 (.cons p797 .nil))) (by decide +kernel)
private theorem p9194249 : Nat.Prime 9194249 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (164183, 1)]) (.cons p2 (.cons p7 (.cons p164183 .nil))) (by decide +kernel)
private theorem p1011367391 : Nat.Prime 1011367391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (9194249, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p9194249 .nil)))) (by decide +kernel)
private theorem row7949 : Covered 7949 7950 :=
  one (certified_pair (j:=7949) (d:=189) p1011367013 p1011367391 (by decide +kernel))
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p1011621619 : Nat.Prime 1011621619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (41, 1), (11519, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p41 (.cons p11519 .nil)))))) (by decide +kernel)
private theorem p21075451 : Nat.Prime 21075451 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (53, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p53 (.cons p241 .nil)))))) (by decide +kernel)
private theorem p1011621649 : Nat.Prime 1011621649 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (21075451, 1)]) (.cons p2 (.cons p3 (.cons p21075451 .nil))) (by decide +kernel)
private theorem row7950 : Covered 7950 7951 :=
  one (certified_pair (j:=7950) (d:=15) p1011621619 p1011621649 (by decide +kernel))
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p65173 : Nat.Prime 65173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5431, 1)]) (.cons p2 (.cons p3 (.cons p5431 .nil))) (by decide +kernel)
private theorem p1011875999 : Nat.Prime 1011875999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (1109, 1), (65173, 1)]) (.cons p2 (.cons p7 (.cons p1109 (.cons p65173 .nil)))) (by decide +kernel)
private theorem p13831 : Nat.Prime 13831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 .nil)))) (by decide +kernel)
private theorem p4287611 : Nat.Prime 4287611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (13831, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p13831 .nil)))) (by decide +kernel)
private theorem p1011876197 : Nat.Prime 1011876197 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (4287611, 1)]) (.cons p2 (.cons p59 (.cons p4287611 .nil))) (by decide +kernel)
private theorem row7951 : Covered 7951 7952 :=
  one (certified_pair (j:=7951) (d:=99) p1011875999 p1011876197 (by decide +kernel))
private theorem p28901 : Nat.Prime 28901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 2)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p57803 : Nat.Prime 57803 :=
  certified_prime (a:=2) (f:=[(2, 1), (28901, 1)]) (.cons p2 (.cons p28901 .nil)) (by decide +kernel)
private theorem p1012130531 : Nat.Prime 1012130531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (17, 1), (103, 1), (57803, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p103 (.cons p57803 .nil))))) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p1020293 : Nat.Prime 1020293 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (2803, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2803 .nil)))) (by decide +kernel)
private theorem p1012130657 : Nat.Prime 1012130657 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (1020293, 1)]) (.cons p2 (.cons p31 (.cons p1020293 .nil))) (by decide +kernel)
private theorem row7952 : Covered 7952 7953 :=
  one (certified_pair (j:=7952) (d:=63) p1012130531 p1012130657 (by decide +kernel))
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p1012384981 : Nat.Prime 1012384981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 1), (19, 1), (31, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p31 (.cons p1061 .nil)))))) (by decide +kernel)
private theorem p24104411 : Nat.Prime 24104411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 3), (1811, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p1012385263 : Nat.Prime 1012385263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (24104411, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p24104411 .nil)))) (by decide +kernel)
private theorem row7953 : Covered 7953 7954 :=
  one (certified_pair (j:=7953) (d:=141) p1012384981 p1012385263 (by decide +kernel))
private theorem p510403 : Nat.Prime 510403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (257, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p331 .nil)))) (by decide +kernel)
private theorem p1012639553 : Nat.Prime 1012639553 :=
  certified_prime (a:=3) (f:=[(2, 6), (31, 1), (510403, 1)]) (.cons p2 (.cons p31 (.cons p510403 .nil))) (by decide +kernel)
private theorem p1012639811 : Nat.Prime 1012639811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (397, 1), (2803, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p397 (.cons p2803 .nil)))))) (by decide +kernel)
private theorem row7954 : Covered 7954 7955 :=
  one (certified_pair (j:=7954) (d:=129) p1012639553 p1012639811 (by decide +kernel))
private theorem p413089 : Nat.Prime 413089 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (13, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p331 .nil)))) (by decide +kernel)
private theorem p1012894229 : Nat.Prime 1012894229 :=
  certified_prime (a:=2) (f:=[(2, 2), (613, 1), (413089, 1)]) (.cons p2 (.cons p613 (.cons p413089 .nil))) (by decide +kernel)
private theorem p6101773 : Nat.Prime 6101773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (499, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p1012894319 : Nat.Prime 1012894319 :=
  certified_prime (a:=13) (f:=[(2, 1), (83, 1), (6101773, 1)]) (.cons p2 (.cons p83 (.cons p6101773 .nil))) (by decide +kernel)
private theorem row7955 : Covered 7955 7956 :=
  one (certified_pair (j:=7955) (d:=45) p1012894229 p1012894319 (by decide +kernel))
private theorem p44909 : Nat.Prime 44909 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (109, 1)]) (.cons p2 (.cons p103 (.cons p109 .nil))) (by decide +kernel)
private theorem p898181 : Nat.Prime 898181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (44909, 1)]) (.cons p2 (.cons p5 (.cons p44909 .nil))) (by decide +kernel)
private theorem p1796363 : Nat.Prime 1796363 :=
  certified_prime (a:=2) (f:=[(2, 1), (898181, 1)]) (.cons p2 (.cons p898181 .nil)) (by decide +kernel)
private theorem p1013148733 : Nat.Prime 1013148733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (1796363, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1796363 .nil)))) (by decide +kernel)
private theorem p954001 : Nat.Prime 954001 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 2), (5, 3), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1013149063 : Nat.Prime 1013149063 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (59, 1), (954001, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p954001 .nil)))) (by decide +kernel)
private theorem row7956 : Covered 7956 7957 :=
  one (certified_pair (j:=7956) (d:=165) p1013148733 p1013149063 (by decide +kernel))
private theorem p541927 : Nat.Prime 541927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p1013403491 : Nat.Prime 1013403491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (541927, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p541927 .nil))))) (by decide +kernel)
private theorem p15834431 : Nat.Prime 15834431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (73, 1), (109, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p109 (.cons p199 .nil))))) (by decide +kernel)
private theorem p31668863 : Nat.Prime 31668863 :=
  certified_prime (a:=5) (f:=[(2, 1), (15834431, 1)]) (.cons p2 (.cons p15834431 .nil)) (by decide +kernel)
private theorem p1013403617 : Nat.Prime 1013403617 :=
  certified_prime (a:=3) (f:=[(2, 5), (31668863, 1)]) (.cons p2 (.cons p31668863 .nil)) (by decide +kernel)
private theorem row7957 : Covered 7957 7958 :=
  one (certified_pair (j:=7957) (d:=63) p1013403491 p1013403617 (by decide +kernel))
private theorem p220169 : Nat.Prime 220169 :=
  certified_prime (a:=6) (f:=[(2, 3), (13, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1013658077 : Nat.Prime 1013658077 :=
  certified_prime (a:=2) (f:=[(2, 2), (1151, 1), (220169, 1)]) (.cons p2 (.cons p1151 (.cons p220169 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p62773 : Nat.Prime 62773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p5231 .nil))) (by decide +kernel)
private theorem p506829203 : Nat.Prime 506829203 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (367, 1), (62773, 1)]) (.cons p2 (.cons p11 (.cons p367 (.cons p62773 .nil)))) (by decide +kernel)
private theorem p1013658407 : Nat.Prime 1013658407 :=
  certified_prime (a:=5) (f:=[(2, 1), (506829203, 1)]) (.cons p2 (.cons p506829203 .nil)) (by decide +kernel)
private theorem row7958 : Covered 7958 7959 :=
  one (certified_pair (j:=7958) (d:=165) p1013658077 p1013658407 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1013912707 : Nat.Prime 1013912707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (349, 1), (443, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p443 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p880133 : Nat.Prime 880133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (83, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p83 (.cons p241 .nil)))) (by decide +kernel)
private theorem p1013913217 : Nat.Prime 1013913217 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (880133, 1)]) (.cons p2 (.cons p3 (.cons p880133 .nil))) (by decide +kernel)
private theorem row7959 : Covered 7959 7960 :=
  one (certified_pair (j:=7959) (d:=255) p1013912707 p1013913217 (by decide +kernel))
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p20743 : Nat.Prime 20743 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3457, 1)]) (.cons p2 (.cons p3 (.cons p3457 .nil))) (by decide +kernel)
private theorem p1014166757 : Nat.Prime 1014166757 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (719, 1), (20743, 1)]) (.cons p2 (.cons p17 (.cons p719 (.cons p20743 .nil)))) (by decide +kernel)
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1014168671 : Nat.Prime 1014168671 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (23, 1), (409, 1), (10781, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p409 (.cons p10781 .nil))))) (by decide +kernel)
private theorem row7960 : Covered 7960 7961 :=
  one (certified_pair (j:=7960) (d:=957) p1014166757 p1014168671 (by decide +kernel))
private theorem p1014422243 : Nat.Prime 1014422243 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1), (647, 1), (1223, 1)]) (.cons p2 (.cons p641 (.cons p647 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p16349 : Nat.Prime 16349 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (67, 1)]) (.cons p2 (.cons p61 (.cons p67 .nil))) (by decide +kernel)
private theorem p1014422753 : Nat.Prime 1014422753 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (277, 1), (16349, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p16349 .nil)))) (by decide +kernel)
private theorem row7961 : Covered 7961 7962 :=
  one (certified_pair (j:=7961) (d:=255) p1014422243 p1014422753 (by decide +kernel))
private theorem p51449 : Nat.Prime 51449 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (109, 1)]) (.cons p2 (.cons p59 (.cons p109 .nil))) (by decide +kernel)
private theorem p1014677179 : Nat.Prime 1014677179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (173, 1), (51449, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p173 (.cons p51449 .nil))))) (by decide +kernel)
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p12107 : Nat.Prime 12107 :=
  certified_prime (a:=2) (f:=[(2, 1), (6053, 1)]) (.cons p2 (.cons p6053 .nil)) (by decide +kernel)
private theorem p72643 : Nat.Prime 72643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (12107, 1)]) (.cons p2 (.cons p3 (.cons p12107 .nil))) (by decide +kernel)
private theorem p42278227 : Nat.Prime 42278227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (97, 1), (72643, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p72643 .nil)))) (by decide +kernel)
private theorem p1014677449 : Nat.Prime 1014677449 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (42278227, 1)]) (.cons p2 (.cons p3 (.cons p42278227 .nil))) (by decide +kernel)
private theorem row7962 : Covered 7962 7963 :=
  one (certified_pair (j:=7962) (d:=135) p1014677179 p1014677449 (by decide +kernel))
private theorem p23971 : Nat.Prime 23971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p1014932141 : Nat.Prime 1014932141 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (29, 1), (73, 1), (23971, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p73 (.cons p23971 .nil))))) (by decide +kernel)
private theorem p1072867 : Nat.Prime 1072867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1097 .nil)))) (by decide +kernel)
private theorem p1014932183 : Nat.Prime 1014932183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (43, 1), (1072867, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p1072867 .nil)))) (by decide +kernel)
private theorem row7963 : Covered 7963 7964 :=
  one (certified_pair (j:=7963) (d:=21) p1014932141 p1014932183 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p1015186961 : Nat.Prime 1015186961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (823, 1), (907, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p823 (.cons p907 .nil))))) (by decide +kernel)
private theorem p203771 : Nat.Prime 203771 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p71 .nil))))) (by decide +kernel)
private theorem p1015187123 : Nat.Prime 1015187123 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (53, 1), (203771, 1)]) (.cons p2 (.cons p47 (.cons p53 (.cons p203771 .nil)))) (by decide +kernel)
private theorem row7964 : Covered 7964 7965 :=
  one (certified_pair (j:=7964) (d:=81) p1015186961 p1015187123 (by decide +kernel))
private theorem p26053 : Nat.Prime 26053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p1015441729 : Nat.Prime 1015441729 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (7, 1), (29, 1), (26053, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p26053 .nil))))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p108557 : Nat.Prime 108557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3877, 1)]) (.cons p2 (.cons p7 (.cons p3877 .nil))) (by decide +kernel)
private theorem p1015442179 : Nat.Prime 1015442179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1559, 1), (108557, 1)]) (.cons p2 (.cons p3 (.cons p1559 (.cons p108557 .nil)))) (by decide +kernel)
private theorem row7965 : Covered 7965 7966 :=
  one (certified_pair (j:=7965) (d:=225) p1015441729 p1015442179 (by decide +kernel))
private theorem p15870247 : Nat.Prime 15870247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (379, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 (.cons p997 .nil))))) (by decide +kernel)
private theorem p1015695809 : Nat.Prime 1015695809 :=
  certified_prime (a:=3) (f:=[(2, 6), (15870247, 1)]) (.cons p2 (.cons p15870247 .nil)) (by decide +kernel)
private theorem p960017 : Nat.Prime 960017 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (2069, 1)]) (.cons p2 (.cons p29 (.cons p2069 .nil))) (by decide +kernel)
private theorem p1015697987 : Nat.Prime 1015697987 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 2), (960017, 1)]) (.cons p2 (.cons p23 (.cons p960017 .nil))) (by decide +kernel)
private theorem row7966 : Covered 7966 7967 :=
  one (certified_pair (j:=7966) (d:=1089) p1015695809 p1015697987 (by decide +kernel))
private theorem p1049537 : Nat.Prime 1049537 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 2), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p1015951817 : Nat.Prime 1015951817 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (1049537, 1)]) (.cons p2 (.cons p11 (.cons p1049537 .nil))) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p71849 : Nat.Prime 71849 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1283, 1)]) (.cons p2 (.cons p7 (.cons p1283 .nil))) (by decide +kernel)
private theorem p143699 : Nat.Prime 143699 :=
  certified_prime (a:=2) (f:=[(2, 1), (71849, 1)]) (.cons p2 (.cons p71849 .nil)) (by decide +kernel)
private theorem p1015951931 : Nat.Prime 1015951931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (101, 1), (143699, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p143699 .nil))))) (by decide +kernel)
private theorem row7967 : Covered 7967 7968 :=
  one (certified_pair (j:=7967) (d:=57) p1015951817 p1015951931 (by decide +kernel))
private theorem p6791 : Nat.Prime 6791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 .nil)))) (by decide +kernel)
private theorem p787757 : Nat.Prime 787757 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (6791, 1)]) (.cons p2 (.cons p29 (.cons p6791 .nil))) (by decide +kernel)
private theorem p1016206531 : Nat.Prime 1016206531 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (787757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p787757 .nil))))) (by decide +kernel)
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1016207233 : Nat.Prime 1016207233 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (17, 2), (9157, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p9157 .nil)))) (by decide +kernel)
private theorem row7968 : Covered 7968 7969 :=
  one (certified_pair (j:=7968) (d:=351) p1016206531 p1016207233 (by decide +kernel))
private theorem p37447 : Nat.Prime 37447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 2)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p17525197 : Nat.Prime 17525197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (37447, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37447 .nil)))) (by decide +kernel)
private theorem p1016461427 : Nat.Prime 1016461427 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (17525197, 1)]) (.cons p2 (.cons p29 (.cons p17525197 .nil))) (by decide +kernel)
private theorem p12721 : Nat.Prime 12721 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p279863 : Nat.Prime 279863 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (12721, 1)]) (.cons p2 (.cons p11 (.cons p12721 .nil))) (by decide +kernel)
private theorem p1016462417 : Nat.Prime 1016462417 :=
  certified_prime (a:=3) (f:=[(2, 4), (227, 1), (279863, 1)]) (.cons p2 (.cons p227 (.cons p279863 .nil))) (by decide +kernel)
private theorem row7969 : Covered 7969 7970 :=
  one (certified_pair (j:=7969) (d:=495) p1016461427 p1016462417 (by decide +kernel))
private theorem p81533 : Nat.Prime 81533 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1016716511 : Nat.Prime 1016716511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (29, 1), (43, 1), (81533, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p43 (.cons p81533 .nil))))) (by decide +kernel)
private theorem p428633 : Nat.Prime 428633 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1), (409, 1)]) (.cons p2 (.cons p131 (.cons p409 .nil))) (by decide +kernel)
private theorem p1016717477 : Nat.Prime 1016717477 :=
  certified_prime (a:=2) (f:=[(2, 2), (593, 1), (428633, 1)]) (.cons p2 (.cons p593 (.cons p428633 .nil))) (by decide +kernel)
private theorem row7970 : Covered 7970 7971 :=
  one (certified_pair (j:=7970) (d:=483) p1016716511 p1016717477 (by decide +kernel))
private theorem p352381 : Nat.Prime 352381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p839 .nil))))) (by decide +kernel)
private theorem p1016971567 : Nat.Prime 1016971567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (37, 1), (352381, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p352381 .nil))))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p189169 : Nat.Prime 189169 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p563 .nil)))) (by decide +kernel)
private theorem p12106817 : Nat.Prime 12106817 :=
  certified_prime (a:=3) (f:=[(2, 6), (189169, 1)]) (.cons p2 (.cons p189169 .nil)) (by decide +kernel)
private theorem p1016972629 : Nat.Prime 1016972629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (12106817, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12106817 .nil)))) (by decide +kernel)
private theorem row7971 : Covered 7971 7972 :=
  one (certified_pair (j:=7971) (d:=531) p1016971567 p1016972629 (by decide +kernel))
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p31013 : Nat.Prime 31013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7753, 1)]) (.cons p2 (.cons p7753 .nil)) (by decide +kernel)
private theorem p12715331 : Nat.Prime 12715331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (31013, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p31013 .nil)))) (by decide +kernel)
private theorem p1017226481 : Nat.Prime 1017226481 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 1), (12715331, 1)]) (.cons p2 (.cons p5 (.cons p12715331 .nil))) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4673 : Nat.Prime 4673 :=
  certified_prime (a:=3) (f:=[(2, 6), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p1017227987 : Nat.Prime 1017227987 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (3511, 1), (4673, 1)]) (.cons p2 (.cons p31 (.cons p3511 (.cons p4673 .nil)))) (by decide +kernel)
private theorem row7972 : Covered 7972 7973 :=
  one (certified_pair (j:=7972) (d:=753) p1017226481 p1017227987 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p240881 : Nat.Prime 240881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (3011, 1)]) (.cons p2 (.cons p5 (.cons p3011 .nil))) (by decide +kernel)
private theorem p1445287 : Nat.Prime 1445287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (240881, 1)]) (.cons p2 (.cons p3 (.cons p240881 .nil))) (by decide +kernel)
private theorem p127185257 : Nat.Prime 127185257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1445287, 1)]) (.cons p2 (.cons p11 (.cons p1445287 .nil))) (by decide +kernel)
private theorem p1017482057 : Nat.Prime 1017482057 :=
  certified_prime (a:=3) (f:=[(2, 3), (127185257, 1)]) (.cons p2 (.cons p127185257 .nil)) (by decide +kernel)
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1017482747 : Nat.Prime 1017482747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (331, 1), (4481, 1)]) (.cons p2 (.cons p7 (.cons p331 (.cons p4481 .nil)))) (by decide +kernel)
private theorem row7973 : Covered 7973 7974 :=
  one (certified_pair (j:=7973) (d:=345) p1017482057 p1017482747 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p1325179 : Nat.Prime 1325179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (83, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p887 .nil)))) (by decide +kernel)
private theorem p1017737473 : Nat.Prime 1017737473 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (1325179, 1)]) (.cons p2 (.cons p3 (.cons p1325179 .nil))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p3769399 : Nat.Prime 3769399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (197, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p1017737731 : Nat.Prime 1017737731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (3769399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3769399 .nil)))) (by decide +kernel)
private theorem row7974 : Covered 7974 7975 :=
  one (certified_pair (j:=7974) (d:=129) p1017737473 p1017737731 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p31319 : Nat.Prime 31319 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2237, 1)]) (.cons p2 (.cons p7 (.cons p2237 .nil))) (by decide +kernel)
private theorem p1017992777 : Nat.Prime 1017992777 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (239, 1), (31319, 1)]) (.cons p2 (.cons p17 (.cons p239 (.cons p31319 .nil)))) (by decide +kernel)
private theorem p101799289 : Nat.Prime 101799289 :=
  certified_prime (a:=37) (f:=[(2, 3), (3, 3), (23, 1), (31, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p661 .nil))))) (by decide +kernel)
private theorem p1017992891 : Nat.Prime 1017992891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (101799289, 1)]) (.cons p2 (.cons p5 (.cons p101799289 .nil))) (by decide +kernel)
private theorem row7975 : Covered 7975 7976 :=
  one (certified_pair (j:=7975) (d:=57) p1017992777 p1017992891 (by decide +kernel))
private theorem p1831381 : Nat.Prime 1831381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (131, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p233 .nil))))) (by decide +kernel)
private theorem p1018247837 : Nat.Prime 1018247837 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (1831381, 1)]) (.cons p2 (.cons p139 (.cons p1831381 .nil))) (by decide +kernel)
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p914047 : Nat.Prime 914047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (3109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3109 .nil)))) (by decide +kernel)
private theorem p1018248359 : Nat.Prime 1018248359 :=
  certified_prime (a:=7) (f:=[(2, 1), (557, 1), (914047, 1)]) (.cons p2 (.cons p557 (.cons p914047 .nil))) (by decide +kernel)
private theorem row7976 : Covered 7976 7977 :=
  one (certified_pair (j:=7976) (d:=261) p1018247837 p1018248359 (by decide +kernel))
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p673613 : Nat.Prime 673613 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (5807, 1)]) (.cons p2 (.cons p29 (.cons p5807 .nil))) (by decide +kernel)
private theorem p1018502857 : Nat.Prime 1018502857 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (7, 1), (673613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p673613 .nil)))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p1018503931 : Nat.Prime 1018503931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (701, 1), (2549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p701 (.cons p2549 .nil)))))) (by decide +kernel)
private theorem row7977 : Covered 7977 7978 :=
  one (certified_pair (j:=7977) (d:=537) p1018502857 p1018503931 (by decide +kernel))
private theorem p1018758707 : Nat.Prime 1018758707 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 4), (353, 1), (601, 1)]) (.cons p2 (.cons p7 (.cons p353 (.cons p601 .nil)))) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p78511 : Nat.Prime 78511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2617 .nil)))) (by decide +kernel)
private theorem p1018758737 : Nat.Prime 1018758737 :=
  certified_prime (a:=3) (f:=[(2, 4), (811, 1), (78511, 1)]) (.cons p2 (.cons p811 (.cons p78511 .nil))) (by decide +kernel)
private theorem row7978 : Covered 7978 7979 :=
  one (certified_pair (j:=7978) (d:=15) p1018758707 p1018758737 (by decide +kernel))
private theorem p254753441 : Nat.Prime 254753441 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (997, 1), (1597, 1)]) (.cons p2 (.cons p5 (.cons p997 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p509506883 : Nat.Prime 509506883 :=
  certified_prime (a:=2) (f:=[(2, 1), (254753441, 1)]) (.cons p2 (.cons p254753441 .nil)) (by decide +kernel)
private theorem p1019013767 : Nat.Prime 1019013767 :=
  certified_prime (a:=5) (f:=[(2, 1), (509506883, 1)]) (.cons p2 (.cons p509506883 .nil)) (by decide +kernel)
private theorem p665153 : Nat.Prime 665153 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1), (547, 1)]) (.cons p2 (.cons p19 (.cons p547 .nil))) (by decide +kernel)
private theorem p1019014397 : Nat.Prime 1019014397 :=
  certified_prime (a:=2) (f:=[(2, 2), (383, 1), (665153, 1)]) (.cons p2 (.cons p383 (.cons p665153 .nil))) (by decide +kernel)
private theorem row7979 : Covered 7979 7980 :=
  one (certified_pair (j:=7979) (d:=315) p1019013767 p1019014397 (by decide +kernel))
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p4718837 : Nat.Prime 4718837 :=
  certified_prime (a:=2) (f:=[(2, 2), (443, 1), (2663, 1)]) (.cons p2 (.cons p443 (.cons p2663 .nil))) (by decide +kernel)
private theorem p169878133 : Nat.Prime 169878133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4718837, 1)]) (.cons p2 (.cons p3 (.cons p4718837 .nil))) (by decide +kernel)
private theorem p1019268799 : Nat.Prime 1019268799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (169878133, 1)]) (.cons p2 (.cons p3 (.cons p169878133 .nil))) (by decide +kernel)
private theorem p13669 : Nat.Prime 13669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6533783 : Nat.Prime 6533783 :=
  certified_prime (a:=5) (f:=[(2, 1), (239, 1), (13669, 1)]) (.cons p2 (.cons p239 (.cons p13669 .nil))) (by decide +kernel)
private theorem p1019270149 : Nat.Prime 1019270149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (6533783, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6533783 .nil)))) (by decide +kernel)
private theorem row7980 : Covered 7980 7981 :=
  one (certified_pair (j:=7980) (d:=675) p1019268799 p1019270149 (by decide +kernel))
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p46342039 : Nat.Prime 46342039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1451, 1), (5323, 1)]) (.cons p2 (.cons p3 (.cons p1451 (.cons p5323 .nil)))) (by decide +kernel)
private theorem p1019524859 : Nat.Prime 1019524859 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (46342039, 1)]) (.cons p2 (.cons p11 (.cons p46342039 .nil))) (by decide +kernel)
private theorem p172217 : Nat.Prime 172217 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p3444341 : Nat.Prime 3444341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (172217, 1)]) (.cons p2 (.cons p5 (.cons p172217 .nil))) (by decide +kernel)
private theorem p1019524937 : Nat.Prime 1019524937 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (3444341, 1)]) (.cons p2 (.cons p37 (.cons p3444341 .nil))) (by decide +kernel)
private theorem row7981 : Covered 7981 7982 :=
  one (certified_pair (j:=7981) (d:=39) p1019524859 p1019524937 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p24247 : Nat.Prime 24247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (449, 1)]) (.cons p2 (.cons p3 (.cons p449 .nil))) (by decide +kernel)
private theorem p1019780327 : Nat.Prime 1019780327 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1237, 1), (24247, 1)]) (.cons p2 (.cons p17 (.cons p1237 (.cons p24247 .nil)))) (by decide +kernel)
private theorem p51713 : Nat.Prime 51713 :=
  certified_prime (a:=3) (f:=[(2, 9), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p50989019 : Nat.Prime 50989019 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (51713, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p51713 .nil)))) (by decide +kernel)
private theorem p1019780381 : Nat.Prime 1019780381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (50989019, 1)]) (.cons p2 (.cons p5 (.cons p50989019 .nil))) (by decide +kernel)
private theorem row7982 : Covered 7982 7983 :=
  one (certified_pair (j:=7982) (d:=27) p1019780327 p1019780381 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p128113 : Nat.Prime 128113 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (17, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p157 .nil)))) (by decide +kernel)
private theorem p1020035707 : Nat.Prime 1020035707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1327, 1), (128113, 1)]) (.cons p2 (.cons p3 (.cons p1327 (.cons p128113 .nil)))) (by decide +kernel)
private theorem p2236921 : Nat.Prime 2236921 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (2663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2663 .nil))))) (by decide +kernel)
private theorem p1020035977 : Nat.Prime 1020035977 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (19, 1), (2236921, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2236921 .nil)))) (by decide +kernel)
private theorem row7983 : Covered 7983 7984 :=
  one (certified_pair (j:=7983) (d:=135) p1020035707 p1020035977 (by decide +kernel))
private theorem p33191 : Nat.Prime 33191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3319, 1)]) (.cons p2 (.cons p5 (.cons p3319 .nil))) (by decide +kernel)
private theorem p1020291341 : Nat.Prime 1020291341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (53, 1), (33191, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p53 (.cons p33191 .nil))))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p22993 : Nat.Prime 22993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p1020291383 : Nat.Prime 1020291383 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2017, 1), (22993, 1)]) (.cons p2 (.cons p11 (.cons p2017 (.cons p22993 .nil)))) (by decide +kernel)
private theorem row7984 : Covered 7984 7985 :=
  one (certified_pair (j:=7984) (d:=21) p1020291341 p1020291383 (by decide +kernel))
private theorem p20149 : Nat.Prime 20149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1020546851 : Nat.Prime 1020546851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (1013, 1), (20149, 1)]) (.cons p2 (.cons p5 (.cons p1013 (.cons p20149 .nil)))) (by decide +kernel)
private theorem p1020546977 : Nat.Prime 1020546977 :=
  certified_prime (a:=3) (f:=[(2, 5), (137, 1), (271, 1), (859, 1)]) (.cons p2 (.cons p137 (.cons p271 (.cons p859 .nil)))) (by decide +kernel)
private theorem row7985 : Covered 7985 7986 :=
  one (certified_pair (j:=7985) (d:=63) p1020546851 p1020546977 (by decide +kernel))
private theorem p18731 : Nat.Prime 18731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1873, 1)]) (.cons p2 (.cons p5 (.cons p1873 .nil))) (by decide +kernel)
private theorem p1020802039 : Nat.Prime 1020802039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (293, 1), (18731, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p293 (.cons p18731 .nil))))) (by decide +kernel)
private theorem p131479 : Nat.Prime 131479 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (17, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p1020802957 : Nat.Prime 1020802957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (647, 1), (131479, 1)]) (.cons p2 (.cons p3 (.cons p647 (.cons p131479 .nil)))) (by decide +kernel)
private theorem row7986 : Covered 7986 7987 :=
  one (certified_pair (j:=7986) (d:=459) p1020802039 p1020802957 (by decide +kernel))
private theorem p135347 : Nat.Prime 135347 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (37, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1021057769 : Nat.Prime 1021057769 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (41, 1), (135347, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p135347 .nil)))) (by decide +kernel)
private theorem p1021058459 : Nat.Prime 1021058459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (1693, 1), (1873, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1693 (.cons p1873 .nil))))) (by decide +kernel)
private theorem row7987 : Covered 7987 7988 :=
  one (certified_pair (j:=7987) (d:=345) p1021057769 p1021058459 (by decide +kernel))
private theorem p8707 : Nat.Prime 8707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p1021313687 : Nat.Prime 1021313687 :=
  certified_prime (a:=5) (f:=[(2, 1), (223, 1), (263, 1), (8707, 1)]) (.cons p2 (.cons p223 (.cons p263 (.cons p8707 .nil)))) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p1021313837 : Nat.Prime 1021313837 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (1009, 1), (4289, 1)]) (.cons p2 (.cons p59 (.cons p1009 (.cons p4289 .nil)))) (by decide +kernel)
private theorem row7988 : Covered 7988 7989 :=
  one (certified_pair (j:=7988) (d:=75) p1021313687 p1021313837 (by decide +kernel))
private theorem p7094231 : Nat.Prime 7094231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 3), (13, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p14188463 : Nat.Prime 14188463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7094231, 1)]) (.cons p2 (.cons p7094231 .nil)) (by decide +kernel)
private theorem p1021569337 : Nat.Prime 1021569337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (14188463, 1)]) (.cons p2 (.cons p3 (.cons p14188463 .nil))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p369331 : Nat.Prime 369331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p947 .nil))))) (by decide +kernel)
private theorem p1021569547 : Nat.Prime 1021569547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (461, 1), (369331, 1)]) (.cons p2 (.cons p3 (.cons p461 (.cons p369331 .nil)))) (by decide +kernel)
private theorem row7989 : Covered 7989 7990 :=
  one (certified_pair (j:=7989) (d:=105) p1021569337 p1021569547 (by decide +kernel))
private theorem p102019 : Nat.Prime 102019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p347 .nil)))) (by decide +kernel)
private theorem p408077 : Nat.Prime 408077 :=
  certified_prime (a:=2) (f:=[(2, 2), (102019, 1)]) (.cons p2 (.cons p102019 .nil)) (by decide +kernel)
private theorem p1021824809 : Nat.Prime 1021824809 :=
  certified_prime (a:=3) (f:=[(2, 3), (313, 1), (408077, 1)]) (.cons p2 (.cons p313 (.cons p408077 .nil))) (by decide +kernel)
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p6451 : Nat.Prime 6451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1021825499 : Nat.Prime 1021825499 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (2731, 1), (6451, 1)]) (.cons p2 (.cons p29 (.cons p2731 (.cons p6451 .nil)))) (by decide +kernel)
private theorem row7990 : Covered 7990 7991 :=
  one (certified_pair (j:=7990) (d:=345) p1021824809 p1021825499 (by decide +kernel))
private theorem p26261 : Nat.Prime 26261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p525221 : Nat.Prime 525221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (26261, 1)]) (.cons p2 (.cons p5 (.cons p26261 .nil))) (by decide +kernel)
private theorem p1022080067 : Nat.Prime 1022080067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (139, 1), (525221, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p525221 .nil)))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p694349 : Nat.Prime 694349 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (10211, 1)]) (.cons p2 (.cons p17 (.cons p10211 .nil))) (by decide +kernel)
private theorem p1022081729 : Nat.Prime 1022081729 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (694349, 1)]) (.cons p2 (.cons p23 (.cons p694349 .nil))) (by decide +kernel)
private theorem row7991 : Covered 7991 7992 :=
  one (certified_pair (j:=7991) (d:=831) p1022080067 p1022081729 (by decide +kernel))
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p6271 : Nat.Prime 6271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p1022336047 : Nat.Prime 1022336047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (3019, 1), (6271, 1)]) (.cons p2 (.cons p3 (.cons p3019 (.cons p6271 .nil)))) (by decide +kernel)
private theorem p26833 : Nat.Prime 26833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1022337301 : Nat.Prime 1022337301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (127, 1), (26833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p26833 .nil))))) (by decide +kernel)
private theorem row7992 : Covered 7992 7993 :=
  one (certified_pair (j:=7992) (d:=627) p1022336047 p1022337301 (by decide +kernel))
private theorem p76771 : Nat.Prime 76771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p853 .nil)))) (by decide +kernel)
private theorem p2763757 : Nat.Prime 2763757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (76771, 1)]) (.cons p2 (.cons p3 (.cons p76771 .nil))) (by decide +kernel)
private theorem p1022590091 : Nat.Prime 1022590091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (2763757, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p2763757 .nil)))) (by decide +kernel)
private theorem p15859 : Nat.Prime 15859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (881, 1)]) (.cons p2 (.cons p3 (.cons p881 .nil))) (by decide +kernel)
private theorem p158591 : Nat.Prime 158591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (15859, 1)]) (.cons p2 (.cons p5 (.cons p15859 .nil))) (by decide +kernel)
private theorem p9832643 : Nat.Prime 9832643 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (158591, 1)]) (.cons p2 (.cons p31 (.cons p158591 .nil))) (by decide +kernel)
private theorem p1022594873 : Nat.Prime 1022594873 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (9832643, 1)]) (.cons p2 (.cons p13 (.cons p9832643 .nil))) (by decide +kernel)
private theorem row7993 : Covered 7993 7994 :=
  one (certified_pair (j:=7993) (d:=2391) p1022590091 p1022594873 (by decide +kernel))
private theorem p1022847977 : Nat.Prime 1022847977 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (19, 1), (31, 1), (113, 2)]) (.cons p2 (.cons p17 (.cons p19 (.cons p31 (.cons p113 .nil))))) (by decide +kernel)
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p1090457 : Nat.Prime 1090457 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (4397, 1)]) (.cons p2 (.cons p31 (.cons p4397 .nil))) (by decide +kernel)
private theorem p1022848667 : Nat.Prime 1022848667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (67, 1), (1090457, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p1090457 .nil)))) (by decide +kernel)
private theorem row7994 : Covered 7994 7995 :=
  one (certified_pair (j:=7994) (d:=345) p1022847977 p1022848667 (by decide +kernel))
private theorem p1023104161 : Nat.Prime 1023104161 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 2), (5, 1), (13, 1), (31, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p31 (.cons p41 (.cons p43 .nil))))))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p90749 : Nat.Prime 90749 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (463, 1)]) (.cons p2 (.cons p7 (.cons p463 .nil))) (by decide +kernel)
private theorem p1023104227 : Nat.Prime 1023104227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1879, 1), (90749, 1)]) (.cons p2 (.cons p3 (.cons p1879 (.cons p90749 .nil)))) (by decide +kernel)
private theorem row7995 : Covered 7995 7996 :=
  one (certified_pair (j:=7995) (d:=33) p1023104161 p1023104227 (by decide +kernel))
private theorem p418381 : Nat.Prime 418381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p367 .nil))))) (by decide +kernel)
private theorem p1023359927 : Nat.Prime 1023359927 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1), (418381, 1)]) (.cons p2 (.cons p1223 (.cons p418381 .nil))) (by decide +kernel)
private theorem p849967 : Nat.Prime 849967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p641 .nil))))) (by decide +kernel)
private theorem p1023360269 : Nat.Prime 1023360269 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (43, 1), (849967, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p849967 .nil)))) (by decide +kernel)
private theorem row7996 : Covered 7996 7997 :=
  one (certified_pair (j:=7996) (d:=171) p1023359927 p1023360269 (by decide +kernel))
private theorem p233489 : Nat.Prime 233489 :=
  certified_prime (a:=3) (f:=[(2, 4), (14593, 1)]) (.cons p2 (.cons p14593 .nil)) (by decide +kernel)
private theorem p511807889 : Nat.Prime 511807889 :=
  certified_prime (a:=3) (f:=[(2, 4), (137, 1), (233489, 1)]) (.cons p2 (.cons p137 (.cons p233489 .nil))) (by decide +kernel)
private theorem p1023615779 : Nat.Prime 1023615779 :=
  certified_prime (a:=2) (f:=[(2, 1), (511807889, 1)]) (.cons p2 (.cons p511807889 .nil)) (by decide +kernel)
private theorem p7993 : Nat.Prime 7993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p1390783 : Nat.Prime 1390783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (7993, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p7993 .nil)))) (by decide +kernel)
private theorem p1023616289 : Nat.Prime 1023616289 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (1390783, 1)]) (.cons p2 (.cons p23 (.cons p1390783 .nil))) (by decide +kernel)
private theorem row7997 : Covered 7997 7998 :=
  one (certified_pair (j:=7997) (d:=255) p1023615779 p1023616289 (by decide +kernel))
private theorem p17064529 : Nat.Prime 17064529 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (23, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p29 (.cons p41 .nil)))))) (by decide +kernel)
private theorem p1023871741 : Nat.Prime 1023871741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17064529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17064529 .nil)))) (by decide +kernel)
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p812597 : Nat.Prime 812597 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (3833, 1)]) (.cons p2 (.cons p53 (.cons p3833 .nil))) (by decide +kernel)
private theorem p24377911 : Nat.Prime 24377911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (812597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p812597 .nil)))) (by decide +kernel)
private theorem p1023872263 : Nat.Prime 1023872263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (24377911, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p24377911 .nil)))) (by decide +kernel)
private theorem row7998 : Covered 7998 7999 :=
  one (certified_pair (j:=7998) (d:=261) p1023871741 p1023872263 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p46551223 : Nat.Prime 46551223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1153, 1), (2243, 1)]) (.cons p2 (.cons p3 (.cons p1153 (.cons p2243 .nil)))) (by decide +kernel)
private theorem p1024126907 : Nat.Prime 1024126907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (46551223, 1)]) (.cons p2 (.cons p11 (.cons p46551223 .nil))) (by decide +kernel)
private theorem p327407 : Nat.Prime 327407 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (1289, 1)]) (.cons p2 (.cons p127 (.cons p1289 .nil))) (by decide +kernel)
private theorem p1024129097 : Nat.Prime 1024129097 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (23, 1), (327407, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p327407 .nil)))) (by decide +kernel)
private theorem row7999 : Covered 7999 8000 :=
  one (certified_pair (j:=7999) (d:=1095) p1024126907 p1024129097 (by decide +kernel))
private theorem p3085493 : Nat.Prime 3085493 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (149, 1), (167, 1)]) (.cons p2 (.cons p31 (.cons p149 (.cons p167 .nil)))) (by decide +kernel)
private theorem p1024383677 : Nat.Prime 1024383677 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (3085493, 1)]) (.cons p2 (.cons p83 (.cons p3085493 .nil))) (by decide +kernel)
private theorem p6091 : Nat.Prime 6091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p102438439 : Nat.Prime 102438439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2803, 1), (6091, 1)]) (.cons p2 (.cons p3 (.cons p2803 (.cons p6091 .nil)))) (by decide +kernel)
private theorem p1024384391 : Nat.Prime 1024384391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (102438439, 1)]) (.cons p2 (.cons p5 (.cons p102438439 .nil))) (by decide +kernel)
private theorem row8000 : Covered 8000 8001 :=
  one (certified_pair (j:=8000) (d:=357) p1024383677 p1024384391 (by decide +kernel))
private theorem p215351 : Nat.Prime 215351 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (59, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1024640059 : Nat.Prime 1024640059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (61, 1), (215351, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p215351 .nil))))) (by decide +kernel)
private theorem p1094701 : Nat.Prime 1094701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (41, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p89 .nil))))) (by decide +kernel)
private theorem p1024640137 : Nat.Prime 1024640137 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (13, 1), (1094701, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1094701 .nil)))) (by decide +kernel)
private theorem row8001 : Covered 8001 8002 :=
  one (certified_pair (j:=8001) (d:=39) p1024640059 p1024640137 (by decide +kernel))
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p1024896107 : Nat.Prime 1024896107 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 3), (41, 1), (5689, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p5689 .nil)))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p17093 : Nat.Prime 17093 :=
  certified_prime (a:=2) (f:=[(2, 2), (4273, 1)]) (.cons p2 (.cons p4273 .nil)) (by decide +kernel)
private theorem p1024896281 : Nat.Prime 1024896281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1499, 1), (17093, 1)]) (.cons p2 (.cons p5 (.cons p1499 (.cons p17093 .nil)))) (by decide +kernel)
private theorem row8002 : Covered 8002 8003 :=
  one (certified_pair (j:=8002) (d:=87) p1024896107 p1024896281 (by decide +kernel))
private theorem p624331 : Nat.Prime 624331 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p991 .nil))))) (by decide +kernel)
private theorem p1025151503 : Nat.Prime 1025151503 :=
  certified_prime (a:=5) (f:=[(2, 1), (821, 1), (624331, 1)]) (.cons p2 (.cons p821 (.cons p624331 .nil))) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p423617 : Nat.Prime 423617 :=
  certified_prime (a:=3) (f:=[(2, 6), (6619, 1)]) (.cons p2 (.cons p6619 .nil)) (by decide +kernel)
private theorem p1025153141 : Nat.Prime 1025153141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 2), (423617, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p423617 .nil)))) (by decide +kernel)
private theorem row8003 : Covered 8003 8004 :=
  one (certified_pair (j:=8003) (d:=819) p1025151503 p1025153141 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p10053023 : Nat.Prime 10053023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (307, 1), (2339, 1)]) (.cons p2 (.cons p7 (.cons p307 (.cons p2339 .nil)))) (by decide +kernel)
private theorem p1025408347 : Nat.Prime 1025408347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (10053023, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p10053023 .nil)))) (by decide +kernel)
private theorem p1025408617 : Nat.Prime 1025408617 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (43, 1), (283, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p283 (.cons p3511 .nil))))) (by decide +kernel)
private theorem row8004 : Covered 8004 8005 :=
  one (certified_pair (j:=8004) (d:=135) p1025408347 p1025408617 (by decide +kernel))
private theorem p64817 : Nat.Prime 64817 :=
  certified_prime (a:=3) (f:=[(2, 4), (4051, 1)]) (.cons p2 (.cons p4051 .nil)) (by decide +kernel)
private theorem p1025664209 : Nat.Prime 1025664209 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (43, 1), (64817, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p64817 .nil)))) (by decide +kernel)
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p64104071 : Nat.Prime 64104071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (691, 1), (9277, 1)]) (.cons p2 (.cons p5 (.cons p691 (.cons p9277 .nil)))) (by decide +kernel)
private theorem p512832569 : Nat.Prime 512832569 :=
  certified_prime (a:=3) (f:=[(2, 3), (64104071, 1)]) (.cons p2 (.cons p64104071 .nil)) (by decide +kernel)
private theorem p1025665139 : Nat.Prime 1025665139 :=
  certified_prime (a:=2) (f:=[(2, 1), (512832569, 1)]) (.cons p2 (.cons p512832569 .nil)) (by decide +kernel)
private theorem row8005 : Covered 8005 8006 :=
  one (certified_pair (j:=8005) (d:=465) p1025664209 p1025665139 (by decide +kernel))
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p235519 : Nat.Prime 235519 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (17, 1), (2309, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2309 .nil)))) (by decide +kernel)
private theorem p46632763 : Nat.Prime 46632763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (235519, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p235519 .nil)))) (by decide +kernel)
private theorem p1025920787 : Nat.Prime 1025920787 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (46632763, 1)]) (.cons p2 (.cons p11 (.cons p46632763 .nil))) (by decide +kernel)
private theorem p9160009 : Nat.Prime 9160009 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (17, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 (.cons p157 .nil)))))) (by decide +kernel)
private theorem p1025921009 : Nat.Prime 1025921009 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (9160009, 1)]) (.cons p2 (.cons p7 (.cons p9160009 .nil))) (by decide +kernel)
private theorem row8006 : Covered 8006 8007 :=
  one (certified_pair (j:=8006) (d:=111) p1025920787 p1025921009 (by decide +kernel))
private theorem p1012009 : Nat.Prime 1012009 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (149, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1026177127 : Nat.Prime 1026177127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (1012009, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1012009 .nil)))) (by decide +kernel)
private theorem p1026177181 : Nat.Prime 1026177181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (29, 1), (173, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p173 (.cons p487 .nil))))))) (by decide +kernel)
private theorem row8007 : Covered 8007 8008 :=
  one (certified_pair (j:=8007) (d:=27) p1026177127 p1026177181 (by decide +kernel))
private theorem p30189199 : Nat.Prime 30189199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (349, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p349 (.cons p1109 .nil))))) (by decide +kernel)
private theorem p1026432767 : Nat.Prime 1026432767 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (30189199, 1)]) (.cons p2 (.cons p17 (.cons p30189199 .nil))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p11279 : Nat.Prime 11279 :=
  certified_prime (a:=7) (f:=[(2, 1), (5639, 1)]) (.cons p2 (.cons p5639 .nil)) (by decide +kernel)
private theorem p22751 : Nat.Prime 22751 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1026434117 : Nat.Prime 1026434117 :=
  certified_prime (a:=2) (f:=[(2, 2), (11279, 1), (22751, 1)]) (.cons p2 (.cons p11279 (.cons p22751 .nil))) (by decide +kernel)
private theorem row8008 : Covered 8008 8009 :=
  one (certified_pair (j:=8008) (d:=675) p1026432767 p1026434117 (by decide +kernel))
private theorem p3774593 : Nat.Prime 3774593 :=
  certified_prime (a:=3) (f:=[(2, 7), (37, 1), (797, 1)]) (.cons p2 (.cons p37 (.cons p797 .nil))) (by decide +kernel)
private theorem p1026689297 : Nat.Prime 1026689297 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (3774593, 1)]) (.cons p2 (.cons p17 (.cons p3774593 .nil))) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p513345113 : Nat.Prime 513345113 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2777, 1), (3301, 1)]) (.cons p2 (.cons p7 (.cons p2777 (.cons p3301 .nil)))) (by decide +kernel)
private theorem p1026690227 : Nat.Prime 1026690227 :=
  certified_prime (a:=2) (f:=[(2, 1), (513345113, 1)]) (.cons p2 (.cons p513345113 .nil)) (by decide +kernel)
private theorem row8009 : Covered 8009 8010 :=
  one (certified_pair (j:=8009) (d:=465) p1026689297 p1026690227 (by decide +kernel))
private theorem p30091 : Nat.Prime 30091 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p59 .nil))))) (by decide +kernel)
private theorem p9508757 : Nat.Prime 9508757 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (30091, 1)]) (.cons p2 (.cons p79 (.cons p30091 .nil))) (by decide +kernel)
private theorem p1026945757 : Nat.Prime 1026945757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (9508757, 1)]) (.cons p2 (.cons p3 (.cons p9508757 .nil))) (by decide +kernel)
private theorem p1026946471 : Nat.Prime 1026946471 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37, 1), (151, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p151 (.cons p557 .nil))))))) (by decide +kernel)
private theorem row8010 : Covered 8010 8011 :=
  one (certified_pair (j:=8010) (d:=357) p1026945757 p1026946471 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p191143 : Nat.Prime 191143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1027202483 : Nat.Prime 1027202483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2687, 1), (191143, 1)]) (.cons p2 (.cons p2687 (.cons p191143 .nil))) (by decide +kernel)
private theorem p50671 : Nat.Prime 50671 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p563 .nil)))) (by decide +kernel)
private theorem p1027202513 : Nat.Prime 1027202513 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (181, 1), (50671, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p50671 .nil)))) (by decide +kernel)
private theorem row8011 : Covered 8011 8012 :=
  one (certified_pair (j:=8011) (d:=15) p1027202483 p1027202513 (by decide +kernel))
private theorem p3057913 : Nat.Prime 3057913 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (11, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p128432347 : Nat.Prime 128432347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (3057913, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3057913 .nil)))) (by decide +kernel)
private theorem p513729389 : Nat.Prime 513729389 :=
  certified_prime (a:=2) (f:=[(2, 2), (128432347, 1)]) (.cons p2 (.cons p128432347 .nil)) (by decide +kernel)
private theorem p1027458779 : Nat.Prime 1027458779 :=
  certified_prime (a:=2) (f:=[(2, 1), (513729389, 1)]) (.cons p2 (.cons p513729389 .nil)) (by decide +kernel)
private theorem p12541 : Nat.Prime 12541 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p1027459049 : Nat.Prime 1027459049 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (11, 1), (19, 1), (12541, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p12541 .nil))))) (by decide +kernel)
private theorem row8012 : Covered 8012 8013 :=
  one (certified_pair (j:=8012) (d:=135) p1027458779 p1027459049 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p285953 : Nat.Prime 285953 :=
  certified_prime (a:=3) (f:=[(2, 8), (1117, 1)]) (.cons p2 (.cons p1117 .nil)) (by decide +kernel)
private theorem p1027715083 : Nat.Prime 1027715083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (599, 1), (285953, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p285953 .nil)))) (by decide +kernel)
private theorem p122347 : Nat.Prime 122347 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (7, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p971 .nil)))) (by decide +kernel)
private theorem p1223471 : Nat.Prime 1223471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (122347, 1)]) (.cons p2 (.cons p5 (.cons p122347 .nil))) (by decide +kernel)
private theorem p1027715641 : Nat.Prime 1027715641 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (1223471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1223471 .nil))))) (by decide +kernel)
private theorem row8013 : Covered 8013 8014 :=
  one (certified_pair (j:=8013) (d:=279) p1027715083 p1027715641 (by decide +kernel))
private theorem p11261 : Nat.Prime 11261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (563, 1)]) (.cons p2 (.cons p5 (.cons p563 .nil))) (by decide +kernel)
private theorem p1027971647 : Nat.Prime 1027971647 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (3511, 1), (11261, 1)]) (.cons p2 (.cons p13 (.cons p3511 (.cons p11261 .nil)))) (by decide +kernel)
private theorem p1027972037 : Nat.Prime 1027972037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (37, 1), (127, 1), (601, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p127 (.cons p601 .nil)))))) (by decide +kernel)
private theorem row8014 : Covered 8014 8015 :=
  one (certified_pair (j:=8014) (d:=195) p1027971647 p1027972037 (by decide +kernel))
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p1028228231 : Nat.Prime 1028228231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (67, 1), (461, 1), (3329, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p461 (.cons p3329 .nil))))) (by decide +kernel)
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1028228477 : Nat.Prime 1028228477 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (17, 2), (7351, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p7351 .nil)))) (by decide +kernel)
private theorem row8015 : Covered 8015 8016 :=
  one (certified_pair (j:=8015) (d:=123) p1028228231 p1028228477 (by decide +kernel))
private theorem p2169799 : Nat.Prime 2169799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p3511 .nil)))) (by decide +kernel)
private theorem p1028484727 : Nat.Prime 1028484727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (79, 1), (2169799, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2169799 .nil)))) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p74077 : Nat.Prime 74077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (6173, 1)]) (.cons p2 (.cons p3 (.cons p6173 .nil))) (by decide +kernel)
private theorem p1028485069 : Nat.Prime 1028485069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (89, 1), (74077, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p89 (.cons p74077 .nil))))) (by decide +kernel)
private theorem row8016 : Covered 8016 8017 :=
  one (certified_pair (j:=8016) (d:=171) p1028484727 p1028485069 (by decide +kernel))
private theorem p1028740781 : Nat.Prime 1028740781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (29, 1), (67, 1), (1151, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p29 (.cons p67 (.cons p1151 .nil)))))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p848797 : Nat.Prime 848797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (5441, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5441 .nil)))) (by decide +kernel)
private theorem p5092783 : Nat.Prime 5092783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (848797, 1)]) (.cons p2 (.cons p3 (.cons p848797 .nil))) (by decide +kernel)
private theorem p1028742167 : Nat.Prime 1028742167 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (5092783, 1)]) (.cons p2 (.cons p101 (.cons p5092783 .nil))) (by decide +kernel)
private theorem row8017 : Covered 8017 8018 :=
  one (certified_pair (j:=8017) (d:=693) p1028740781 p1028742167 (by decide +kernel))
private theorem p99709 : Nat.Prime 99709 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (1187, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p997091 : Nat.Prime 997091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (99709, 1)]) (.cons p2 (.cons p5 (.cons p99709 .nil))) (by decide +kernel)
private theorem p257249479 : Nat.Prime 257249479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (997091, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p997091 .nil)))) (by decide +kernel)
private theorem p1028997917 : Nat.Prime 1028997917 :=
  certified_prime (a:=2) (f:=[(2, 2), (257249479, 1)]) (.cons p2 (.cons p257249479 .nil)) (by decide +kernel)
private theorem p6431239 : Nat.Prime 6431239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 6), (11, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p401 .nil)))) (by decide +kernel)
private theorem p257249561 : Nat.Prime 257249561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (6431239, 1)]) (.cons p2 (.cons p5 (.cons p6431239 .nil))) (by decide +kernel)
private theorem p514499123 : Nat.Prime 514499123 :=
  certified_prime (a:=2) (f:=[(2, 1), (257249561, 1)]) (.cons p2 (.cons p257249561 .nil)) (by decide +kernel)
private theorem p1028998247 : Nat.Prime 1028998247 :=
  certified_prime (a:=5) (f:=[(2, 1), (514499123, 1)]) (.cons p2 (.cons p514499123 .nil)) (by decide +kernel)
private theorem row8018 : Covered 8018 8019 :=
  one (certified_pair (j:=8018) (d:=165) p1028997917 p1028998247 (by decide +kernel))
private theorem p42885613 : Nat.Prime 42885613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6), (7, 1), (11, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p191 .nil))))) (by decide +kernel)
private theorem p1029254713 : Nat.Prime 1029254713 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (42885613, 1)]) (.cons p2 (.cons p3 (.cons p42885613 .nil))) (by decide +kernel)
private theorem p1225303 : Nat.Prime 1225303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p683 .nil))))) (by decide +kernel)
private theorem p4901213 : Nat.Prime 4901213 :=
  certified_prime (a:=2) (f:=[(2, 2), (1225303, 1)]) (.cons p2 (.cons p1225303 .nil)) (by decide +kernel)
private theorem p1029254731 : Nat.Prime 1029254731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (4901213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p4901213 .nil))))) (by decide +kernel)
private theorem row8019 : Covered 8019 8020 :=
  one (certified_pair (j:=8019) (d:=9) p1029254713 p1029254731 (by decide +kernel))
private theorem p1029510737 : Nat.Prime 1029510737 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1), (431, 1), (443, 1)]) (.cons p2 (.cons p337 (.cons p431 (.cons p443 .nil)))) (by decide +kernel)
private theorem p1029512051 : Nat.Prime 1029512051 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (37, 1), (41, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p41 (.cons p277 .nil)))))) (by decide +kernel)
private theorem row8020 : Covered 8020 8021 :=
  one (certified_pair (j:=8020) (d:=657) p1029510737 p1029512051 (by decide +kernel))
private theorem p46807633 : Nat.Prime 46807633 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 6), (4013, 1)]) (.cons p2 (.cons p3 (.cons p4013 .nil))) (by decide +kernel)
private theorem p1029767927 : Nat.Prime 1029767927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (46807633, 1)]) (.cons p2 (.cons p11 (.cons p46807633 .nil))) (by decide +kernel)
private theorem p890803 : Nat.Prime 890803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 2), (409, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p409 .nil)))) (by decide +kernel)
private theorem p1029768269 : Nat.Prime 1029768269 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (890803, 1)]) (.cons p2 (.cons p17 (.cons p890803 .nil))) (by decide +kernel)
private theorem row8021 : Covered 8021 8022 :=
  one (certified_pair (j:=8021) (d:=171) p1029767927 p1029768269 (by decide +kernel))
private theorem p365257 : Nat.Prime 365257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (19, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p89 .nil)))) (by decide +kernel)
private theorem p1030024741 : Nat.Prime 1030024741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (365257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p365257 .nil))))) (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p79367 : Nat.Prime 79367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (5669, 1)]) (.cons p2 (.cons p7 (.cons p5669 .nil))) (by decide +kernel)
private theorem p1030024927 : Nat.Prime 1030024927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (103, 1), (79367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p79367 .nil))))) (by decide +kernel)
private theorem row8022 : Covered 8022 8023 :=
  one (certified_pair (j:=8022) (d:=93) p1030024741 p1030024927 (by decide +kernel))
private theorem p12157 : Nat.Prime 12157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p21187 : Nat.Prime 21187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1030281437 : Nat.Prime 1030281437 :=
  certified_prime (a:=2) (f:=[(2, 2), (12157, 1), (21187, 1)]) (.cons p2 (.cons p12157 (.cons p21187 .nil))) (by decide +kernel)
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p49117 : Nat.Prime 49117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4093, 1)]) (.cons p2 (.cons p3 (.cons p4093 .nil))) (by decide +kernel)
private theorem p294703 : Nat.Prime 294703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (49117, 1)]) (.cons p2 (.cons p3 (.cons p49117 .nil))) (by decide +kernel)
private theorem p13556339 : Nat.Prime 13556339 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (294703, 1)]) (.cons p2 (.cons p23 (.cons p294703 .nil))) (by decide +kernel)
private theorem p515140883 : Nat.Prime 515140883 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (13556339, 1)]) (.cons p2 (.cons p19 (.cons p13556339 .nil))) (by decide +kernel)
private theorem p1030281767 : Nat.Prime 1030281767 :=
  certified_prime (a:=5) (f:=[(2, 1), (515140883, 1)]) (.cons p2 (.cons p515140883 .nil)) (by decide +kernel)
private theorem row8023 : Covered 8023 8024 :=
  one (certified_pair (j:=8023) (d:=165) p1030281437 p1030281767 (by decide +kernel))
private theorem p31793 : Nat.Prime 31793 :=
  certified_prime (a:=3) (f:=[(2, 4), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p1030538303 : Nat.Prime 1030538303 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (853, 1), (31793, 1)]) (.cons p2 (.cons p19 (.cons p853 (.cons p31793 .nil)))) (by decide +kernel)
private theorem p2061077 : Nat.Prime 2061077 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (43, 1), (521, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p521 .nil)))) (by decide +kernel)
private theorem p1030538501 : Nat.Prime 1030538501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (2061077, 1)]) (.cons p2 (.cons p5 (.cons p2061077 .nil))) (by decide +kernel)
private theorem row8024 : Covered 8024 8025 :=
  one (certified_pair (j:=8024) (d:=99) p1030538303 p1030538501 (by decide +kernel))
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p1030795231 : Nat.Prime 1030795231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (3719, 1), (9239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3719 (.cons p9239 .nil))))) (by decide +kernel)
private theorem p1030795237 : Nat.Prime 1030795237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5351, 2)]) (.cons p2 (.cons p3 (.cons p5351 .nil))) (by decide +kernel)
private theorem row8025 : Covered 8025 8026 :=
  one (certified_pair (j:=8025) (d:=3) p1030795231 p1030795237 (by decide +kernel))
private theorem p64440751 : Nat.Prime 64440751 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 3), (11, 1), (73, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p1031052017 : Nat.Prime 1031052017 :=
  certified_prime (a:=3) (f:=[(2, 4), (64440751, 1)]) (.cons p2 (.cons p64440751 .nil)) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p8291 : Nat.Prime 8291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p1031052179 : Nat.Prime 1031052179 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (4783, 1), (8291, 1)]) (.cons p2 (.cons p13 (.cons p4783 (.cons p8291 .nil)))) (by decide +kernel)
private theorem row8026 : Covered 8026 8027 :=
  one (certified_pair (j:=8026) (d:=81) p1031052017 p1031052179 (by decide +kernel))
private theorem p515654213 : Nat.Prime 515654213 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (463, 1), (6791, 1)]) (.cons p2 (.cons p41 (.cons p463 (.cons p6791 .nil)))) (by decide +kernel)
private theorem p1031308427 : Nat.Prime 1031308427 :=
  certified_prime (a:=2) (f:=[(2, 1), (515654213, 1)]) (.cons p2 (.cons p515654213 .nil)) (by decide +kernel)
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p384817 : Nat.Prime 384817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (8017, 1)]) (.cons p2 (.cons p3 (.cons p8017 .nil))) (by decide +kernel)
private theorem p1031309561 : Nat.Prime 1031309561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (67, 1), (384817, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p384817 .nil)))) (by decide +kernel)
private theorem row8027 : Covered 8027 8028 :=
  one (certified_pair (j:=8027) (d:=567) p1031308427 p1031309561 (by decide +kernel))
private theorem p34385521 : Nat.Prime 34385521 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (103, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p103 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p1031565631 : Nat.Prime 1031565631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (34385521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p34385521 .nil)))) (by decide +kernel)
private theorem p1031566213 : Nat.Prime 1031566213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (73, 1), (130843, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p130843 .nil)))) (by decide +kernel)
private theorem row8028 : Covered 8028 8029 :=
  one (certified_pair (j:=8028) (d:=291) p1031565631 p1031566213 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p1425169 : Nat.Prime 1425169 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (3299, 1)]) (.cons p2 (.cons p3 (.cons p3299 .nil))) (by decide +kernel)
private theorem p1031822357 : Nat.Prime 1031822357 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (1425169, 1)]) (.cons p2 (.cons p181 (.cons p1425169 .nil))) (by decide +kernel)
private theorem p2080289 : Nat.Prime 2080289 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (37, 1), (251, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p251 .nil)))) (by decide +kernel)
private theorem p16642313 : Nat.Prime 16642313 :=
  certified_prime (a:=3) (f:=[(2, 3), (2080289, 1)]) (.cons p2 (.cons p2080289 .nil)) (by decide +kernel)
private theorem p1031823407 : Nat.Prime 1031823407 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (16642313, 1)]) (.cons p2 (.cons p31 (.cons p16642313 .nil))) (by decide +kernel)
private theorem row8029 : Covered 8029 8030 :=
  one (certified_pair (j:=8029) (d:=525) p1031822357 p1031823407 (by decide +kernel))
private theorem p60497 : Nat.Prime 60497 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (199, 1)]) (.cons p2 (.cons p19 (.cons p199 .nil))) (by decide +kernel)
private theorem p1032078821 : Nat.Prime 1032078821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (853, 1), (60497, 1)]) (.cons p2 (.cons p5 (.cons p853 (.cons p60497 .nil)))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p33997 : Nat.Prime 33997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p2833 .nil))) (by decide +kernel)
private theorem p1032080927 : Nat.Prime 1032080927 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (353, 1), (33997, 1)]) (.cons p2 (.cons p43 (.cons p353 (.cons p33997 .nil)))) (by decide +kernel)
private theorem row8030 : Covered 8030 8031 :=
  one (certified_pair (j:=8030) (d:=1053) p1032078821 p1032080927 (by decide +kernel))
private theorem p307243 : Nat.Prime 307243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p3072431 : Nat.Prime 3072431 :=
  certified_prime (a:=26) (f:=[(2, 1), (5, 1), (307243, 1)]) (.cons p2 (.cons p5 (.cons p307243 .nil))) (by decide +kernel)
private theorem p1032336817 : Nat.Prime 1032336817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (3072431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3072431 .nil)))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p28676027 : Nat.Prime 28676027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3413, 1), (4201, 1)]) (.cons p2 (.cons p3413 (.cons p4201 .nil))) (by decide +kernel)
private theorem p172056163 : Nat.Prime 172056163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (28676027, 1)]) (.cons p2 (.cons p3 (.cons p28676027 .nil))) (by decide +kernel)
private theorem p1032336979 : Nat.Prime 1032336979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (172056163, 1)]) (.cons p2 (.cons p3 (.cons p172056163 .nil))) (by decide +kernel)
private theorem row8031 : Covered 8031 8032 :=
  one (certified_pair (j:=8031) (d:=81) p1032336817 p1032336979 (by decide +kernel))
private theorem p15107 : Nat.Prime 15107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 .nil)))) (by decide +kernel)
private theorem p16134277 : Nat.Prime 16134277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (15107, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p15107 .nil)))) (by decide +kernel)
private theorem p1032593729 : Nat.Prime 1032593729 :=
  certified_prime (a:=3) (f:=[(2, 6), (16134277, 1)]) (.cons p2 (.cons p16134277 .nil)) (by decide +kernel)
private theorem p20759 : Nat.Prime 20759 :=
  certified_prime (a:=7) (f:=[(2, 1), (97, 1), (107, 1)]) (.cons p2 (.cons p97 (.cons p107 .nil))) (by decide +kernel)
private theorem p1032594179 : Nat.Prime 1032594179 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (19, 1), (20759, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p19 (.cons p20759 .nil)))))) (by decide +kernel)
private theorem row8032 : Covered 8032 8033 :=
  one (certified_pair (j:=8032) (d:=225) p1032593729 p1032594179 (by decide +kernel))
private theorem p114001 : Nat.Prime 114001 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p684007 : Nat.Prime 684007 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (114001, 1)]) (.cons p2 (.cons p3 (.cons p114001 .nil))) (by decide +kernel)
private theorem p1032850571 : Nat.Prime 1032850571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (151, 1), (684007, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p684007 .nil)))) (by decide +kernel)
private theorem p27487 : Nat.Prime 27487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (509, 1)]) (.cons p2 (.cons p3 (.cons p509 .nil))) (by decide +kernel)
private theorem p1032851513 : Nat.Prime 1032851513 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (61, 1), (27487, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p61 (.cons p27487 .nil))))) (by decide +kernel)
private theorem row8033 : Covered 8033 8034 :=
  one (certified_pair (j:=8033) (d:=471) p1032850571 p1032851513 (by decide +kernel))
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p17218463 : Nat.Prime 17218463 :=
  certified_prime (a:=5) (f:=[(2, 1), (1289, 1), (6679, 1)]) (.cons p2 (.cons p1289 (.cons p6679 .nil))) (by decide +kernel)
private theorem p1033107781 : Nat.Prime 1033107781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17218463, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17218463 .nil)))) (by decide +kernel)
private theorem p1033108543 : Nat.Prime 1033108543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (53, 1), (181, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 (.cons p181 (.cons p193 .nil)))))) (by decide +kernel)
private theorem row8034 : Covered 8034 8035 :=
  one (certified_pair (j:=8034) (d:=381) p1033107781 p1033108543 (by decide +kernel))
private theorem p411371 : Nat.Prime 411371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (1327, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p822743 : Nat.Prime 822743 :=
  certified_prime (a:=5) (f:=[(2, 1), (411371, 1)]) (.cons p2 (.cons p411371 .nil)) (by decide +kernel)
private theorem p1033365209 : Nat.Prime 1033365209 :=
  certified_prime (a:=3) (f:=[(2, 3), (157, 1), (822743, 1)]) (.cons p2 (.cons p157 (.cons p822743 .nil))) (by decide +kernel)
private theorem p1150741 : Nat.Prime 1150741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2131 .nil)))) (by decide +kernel)
private theorem p1033365419 : Nat.Prime 1033365419 :=
  certified_prime (a:=2) (f:=[(2, 1), (449, 1), (1150741, 1)]) (.cons p2 (.cons p449 (.cons p1150741 .nil))) (by decide +kernel)
private theorem row8035 : Covered 8035 8036 :=
  one (certified_pair (j:=8035) (d:=105) p1033365209 p1033365419 (by decide +kernel))
private theorem p41213 : Nat.Prime 41213 :=
  certified_prime (a:=2) (f:=[(2, 2), (10303, 1)]) (.cons p2 (.cons p10303 .nil)) (by decide +kernel)
private theorem p2472781 : Nat.Prime 2472781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (41213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41213 .nil)))) (by decide +kernel)
private theorem p1033622459 : Nat.Prime 1033622459 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (2472781, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p2472781 .nil)))) (by decide +kernel)
private theorem p16361 : Nat.Prime 16361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p1033622537 : Nat.Prime 1033622537 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (149, 1), (16361, 1)]) (.cons p2 (.cons p53 (.cons p149 (.cons p16361 .nil)))) (by decide +kernel)
private theorem row8036 : Covered 8036 8037 :=
  one (certified_pair (j:=8036) (d:=39) p1033622459 p1033622537 (by decide +kernel))
private theorem p4102697 : Nat.Prime 4102697 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (103, 1), (383, 1)]) (.cons p2 (.cons p13 (.cons p103 (.cons p383 .nil)))) (by decide +kernel)
private theorem p24616183 : Nat.Prime 24616183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4102697, 1)]) (.cons p2 (.cons p3 (.cons p4102697 .nil))) (by decide +kernel)
private theorem p1033879687 : Nat.Prime 1033879687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (24616183, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p24616183 .nil)))) (by decide +kernel)
private theorem p17231329 : Nat.Prime 17231329 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (19, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 (.cons p67 .nil))))) (by decide +kernel)
private theorem p1033879741 : Nat.Prime 1033879741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (17231329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17231329 .nil)))) (by decide +kernel)
private theorem row8037 : Covered 8037 8038 :=
  one (certified_pair (j:=8037) (d:=27) p1033879687 p1033879741 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p1034135873 : Nat.Prime 1034135873 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (11, 1), (173, 1), (1213, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p173 (.cons p1213 .nil))))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p110603 : Nat.Prime 110603 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (3253, 1)]) (.cons p2 (.cons p17 (.cons p3253 .nil))) (by decide +kernel)
private theorem p1034138051 : Nat.Prime 1034138051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (11, 1), (17, 1), (110603, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p110603 .nil))))) (by decide +kernel)
private theorem row8038 : Covered 8038 8039 :=
  one (certified_pair (j:=8038) (d:=1089) p1034135873 p1034138051 (by decide +kernel))
private theorem p36942641 : Nat.Prime 36942641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (41, 1), (1609, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p1609 .nil))))) (by decide +kernel)
private theorem p73885283 : Nat.Prime 73885283 :=
  certified_prime (a:=2) (f:=[(2, 1), (36942641, 1)]) (.cons p2 (.cons p36942641 .nil)) (by decide +kernel)
private theorem p1034393963 : Nat.Prime 1034393963 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (73885283, 1)]) (.cons p2 (.cons p7 (.cons p73885283 .nil))) (by decide +kernel)
private theorem p40343 : Nat.Prime 40343 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (877, 1)]) (.cons p2 (.cons p23 (.cons p877 .nil))) (by decide +kernel)
private theorem p1034394521 : Nat.Prime 1034394521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (641, 1), (40343, 1)]) (.cons p2 (.cons p5 (.cons p641 (.cons p40343 .nil)))) (by decide +kernel)
private theorem row8039 : Covered 8039 8040 :=
  one (certified_pair (j:=8039) (d:=279) p1034393963 p1034394521 (by decide +kernel))
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p447901 : Nat.Prime 447901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (1493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p1034651311 : Nat.Prime 1034651311 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (447901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p447901 .nil)))))) (by decide +kernel)
private theorem p34613 : Nat.Prime 34613 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (509, 1)]) (.cons p2 (.cons p17 (.cons p509 .nil))) (by decide +kernel)
private theorem p1034651797 : Nat.Prime 1034651797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (53, 1), (34613, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p53 (.cons p34613 .nil))))) (by decide +kernel)
private theorem row8040 : Covered 8040 8041 :=
  one (certified_pair (j:=8040) (d:=243) p1034651311 p1034651797 (by decide +kernel))
private theorem p1034908799 : Nat.Prime 1034908799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (41, 1), (61, 1), (2687, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 (.cons p61 (.cons p2687 .nil)))))) (by decide +kernel)
private theorem p23520659 : Nat.Prime 23520659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (31699, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p31699 .nil)))) (by decide +kernel)
private theorem p1034908997 : Nat.Prime 1034908997 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23520659, 1)]) (.cons p2 (.cons p11 (.cons p23520659 .nil))) (by decide +kernel)
private theorem row8041 : Covered 8041 8042 :=
  one (certified_pair (j:=8041) (d:=99) p1034908799 p1034908997 (by decide +kernel))
private theorem p73940417 : Nat.Prime 73940417 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (127, 1), (827, 1)]) (.cons p2 (.cons p11 (.cons p127 (.cons p827 .nil)))) (by decide +kernel)
private theorem p1035165839 : Nat.Prime 1035165839 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (73940417, 1)]) (.cons p2 (.cons p7 (.cons p73940417 .nil))) (by decide +kernel)
private theorem p1587679 : Nat.Prime 1587679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 2), (733, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p733 .nil)))) (by decide +kernel)
private theorem p1035166709 : Nat.Prime 1035166709 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1), (1587679, 1)]) (.cons p2 (.cons p163 (.cons p1587679 .nil))) (by decide +kernel)
private theorem row8042 : Covered 8042 8043 :=
  one (certified_pair (j:=8042) (d:=435) p1035165839 p1035166709 (by decide +kernel))
private theorem p21017 : Nat.Prime 21017 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (71, 1)]) (.cons p2 (.cons p37 (.cons p71 .nil))) (by decide +kernel)
private theorem p1035423523 : Nat.Prime 1035423523 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (23, 1), (21017, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23 (.cons p21017 .nil)))))) (by decide +kernel)
private theorem p1035423841 : Nat.Prime 1035423841 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (11, 1), (41, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 (.cons p4783 .nil)))))) (by decide +kernel)
private theorem row8043 : Covered 8043 8044 :=
  one (certified_pair (j:=8043) (d:=159) p1035423523 p1035423841 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p30461209 : Nat.Prime 30461209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (857, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p857 (.cons p1481 .nil)))) (by decide +kernel)
private theorem p1035681107 : Nat.Prime 1035681107 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (30461209, 1)]) (.cons p2 (.cons p17 (.cons p30461209 .nil))) (by decide +kernel)
private theorem p56731 : Nat.Prime 56731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1035681137 : Nat.Prime 1035681137 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (163, 1), (56731, 1)]) (.cons p2 (.cons p7 (.cons p163 (.cons p56731 .nil)))) (by decide +kernel)
private theorem row8044 : Covered 8044 8045 :=
  one (certified_pair (j:=8044) (d:=15) p1035681107 p1035681137 (by decide +kernel))
private theorem p8821 : Nat.Prime 8821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12949229 : Nat.Prime 12949229 :=
  certified_prime (a:=2) (f:=[(2, 2), (367, 1), (8821, 1)]) (.cons p2 (.cons p367 (.cons p8821 .nil))) (by decide +kernel)
private theorem p25898459 : Nat.Prime 25898459 :=
  certified_prime (a:=2) (f:=[(2, 1), (12949229, 1)]) (.cons p2 (.cons p12949229 .nil)) (by decide +kernel)
private theorem p51796919 : Nat.Prime 51796919 :=
  certified_prime (a:=11) (f:=[(2, 1), (25898459, 1)]) (.cons p2 (.cons p25898459 .nil)) (by decide +kernel)
private theorem p1035938381 : Nat.Prime 1035938381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (51796919, 1)]) (.cons p2 (.cons p5 (.cons p51796919 .nil))) (by decide +kernel)
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p155453 : Nat.Prime 155453 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (3533, 1)]) (.cons p2 (.cons p11 (.cons p3533 .nil))) (by decide +kernel)
private theorem p73995629 : Nat.Prime 73995629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (155453, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p155453 .nil)))) (by decide +kernel)
private theorem p1035938807 : Nat.Prime 1035938807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (73995629, 1)]) (.cons p2 (.cons p7 (.cons p73995629 .nil))) (by decide +kernel)
private theorem row8045 : Covered 8045 8046 :=
  one (certified_pair (j:=8045) (d:=213) p1035938381 p1035938807 (by decide +kernel))
private theorem p1036195843 : Nat.Prime 1036195843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (523, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p523 (.cons p2729 .nil))))) (by decide +kernel)
private theorem p224869 : Nat.Prime 224869 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (2677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2677 .nil)))) (by decide +kernel)
private theorem p1036196353 : Nat.Prime 1036196353 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 2), (224869, 1)]) (.cons p2 (.cons p3 (.cons p224869 .nil))) (by decide +kernel)
private theorem row8046 : Covered 8046 8047 :=
  one (certified_pair (j:=8046) (d:=255) p1036195843 p1036196353 (by decide +kernel))
private theorem p70373 : Nat.Prime 70373 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (241, 1)]) (.cons p2 (.cons p73 (.cons p241 .nil))) (by decide +kernel)
private theorem p74032397 : Nat.Prime 74032397 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (70373, 1)]) (.cons p2 (.cons p263 (.cons p70373 .nil))) (by decide +kernel)
private theorem p1036453559 : Nat.Prime 1036453559 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (74032397, 1)]) (.cons p2 (.cons p7 (.cons p74032397 .nil))) (by decide +kernel)
private theorem p60161 : Nat.Prime 60161 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p1036453709 : Nat.Prime 1036453709 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (73, 1), (60161, 1)]) (.cons p2 (.cons p59 (.cons p73 (.cons p60161 .nil)))) (by decide +kernel)
private theorem row8047 : Covered 8047 8048 :=
  one (certified_pair (j:=8047) (d:=75) p1036453559 p1036453709 (by decide +kernel))
private theorem p107209 : Nat.Prime 107209 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (1489, 1)]) (.cons p2 (.cons p3 (.cons p1489 .nil))) (by decide +kernel)
private theorem p1036711031 : Nat.Prime 1036711031 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (967, 1), (107209, 1)]) (.cons p2 (.cons p5 (.cons p967 (.cons p107209 .nil)))) (by decide +kernel)
private theorem p8937167 : Nat.Prime 8937167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (239, 1), (2671, 1)]) (.cons p2 (.cons p7 (.cons p239 (.cons p2671 .nil)))) (by decide +kernel)
private theorem p1036711373 : Nat.Prime 1036711373 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (8937167, 1)]) (.cons p2 (.cons p29 (.cons p8937167 .nil))) (by decide +kernel)
private theorem row8048 : Covered 8048 8049 :=
  one (certified_pair (j:=8048) (d:=171) p1036711031 p1036711373 (by decide +kernel))
private theorem p1694393 : Nat.Prime 1694393 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (79, 1), (383, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p383 .nil)))) (by decide +kernel)
private theorem p172828087 : Nat.Prime 172828087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (1694393, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1694393 .nil)))) (by decide +kernel)
private theorem p1036968523 : Nat.Prime 1036968523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (172828087, 1)]) (.cons p2 (.cons p3 (.cons p172828087 .nil))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p1036969081 : Nat.Prime 1036969081 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (19, 1), (43, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p43 (.cons p1511 .nil))))))) (by decide +kernel)
private theorem row8049 : Covered 8049 8050 :=
  one (certified_pair (j:=8049) (d:=279) p1036968523 p1036969081 (by decide +kernel))
private theorem p47146633 : Nat.Prime 47146633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (137, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 (.cons p1103 .nil))))) (by decide +kernel)
private theorem p1037225927 : Nat.Prime 1037225927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (47146633, 1)]) (.cons p2 (.cons p11 (.cons p47146633 .nil))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1037226941 : Nat.Prime 1037226941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2861, 1), (18127, 1)]) (.cons p2 (.cons p5 (.cons p2861 (.cons p18127 .nil)))) (by decide +kernel)
private theorem row8050 : Covered 8050 8051 :=
  one (certified_pair (j:=8050) (d:=507) p1037225927 p1037226941 (by decide +kernel))
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p1037484029 : Nat.Prime 1037484029 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (4679, 1), (7919, 1)]) (.cons p2 (.cons p7 (.cons p4679 (.cons p7919 .nil)))) (by decide +kernel)
private theorem p1486367 : Nat.Prime 1486367 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (29, 1), (523, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p523 .nil)))) (by decide +kernel)
private theorem p1037484167 : Nat.Prime 1037484167 :=
  certified_prime (a:=5) (f:=[(2, 1), (349, 1), (1486367, 1)]) (.cons p2 (.cons p349 (.cons p1486367 .nil))) (by decide +kernel)
private theorem row8051 : Covered 8051 8052 :=
  one (certified_pair (j:=8051) (d:=69) p1037484029 p1037484167 (by decide +kernel))
private theorem p1037741167 : Nat.Prime 1037741167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (17, 1), (53, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p53 (.cons p277 .nil))))))) (by decide +kernel)
private theorem p1037742421 : Nat.Prime 1037742421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (13, 1), (79, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p79 (.cons p1531 .nil))))))) (by decide +kernel)
private theorem row8052 : Covered 8052 8053 :=
  one (certified_pair (j:=8052) (d:=627) p1037741167 p1037742421 (by decide +kernel))
private theorem p1009727 : Nat.Prime 1009727 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (59, 1), (199, 1)]) (.cons p2 (.cons p43 (.cons p59 (.cons p199 .nil)))) (by decide +kernel)
private theorem p1037999357 : Nat.Prime 1037999357 :=
  certified_prime (a:=2) (f:=[(2, 2), (257, 1), (1009727, 1)]) (.cons p2 (.cons p257 (.cons p1009727 .nil))) (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p72883 : Nat.Prime 72883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4049, 1)]) (.cons p2 (.cons p3 (.cons p4049 .nil))) (by decide +kernel)
private theorem p1037999687 : Nat.Prime 1037999687 :=
  certified_prime (a:=5) (f:=[(2, 1), (7121, 1), (72883, 1)]) (.cons p2 (.cons p7121 (.cons p72883 .nil))) (by decide +kernel)
private theorem row8053 : Covered 8053 8054 :=
  one (certified_pair (j:=8053) (d:=165) p1037999357 p1037999687 (by decide +kernel))
private theorem p895049 : Nat.Prime 895049 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (11, 1), (1453, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1453 .nil)))) (by decide +kernel)
private theorem p1038256841 : Nat.Prime 1038256841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (895049, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p895049 .nil)))) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p1038257723 : Nat.Prime 1038257723 :=
  certified_prime (a:=2) (f:=[(2, 1), (449, 1), (647, 1), (1787, 1)]) (.cons p2 (.cons p449 (.cons p647 (.cons p1787 .nil)))) (by decide +kernel)
private theorem row8054 : Covered 8054 8055 :=
  one (certified_pair (j:=8054) (d:=441) p1038256841 p1038257723 (by decide +kernel))
private theorem p19231759 : Nat.Prime 19231759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (59, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p59 (.cons p199 .nil)))))) (by decide +kernel)
private theorem p1038514987 : Nat.Prime 1038514987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (19231759, 1)]) (.cons p2 (.cons p3 (.cons p19231759 .nil))) (by decide +kernel)
private theorem p12671 : Nat.Prime 12671 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p1038515161 : Nat.Prime 1038515161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (683, 1), (12671, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p683 (.cons p12671 .nil))))) (by decide +kernel)
private theorem row8055 : Covered 8055 8056 :=
  one (certified_pair (j:=8055) (d:=87) p1038514987 p1038515161 (by decide +kernel))
private theorem p92401 : Nat.Prime 92401 :=
  certified_prime (a:=34) (f:=[(2, 4), (3, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1038772043 : Nat.Prime 1038772043 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (73, 1), (92401, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p73 (.cons p92401 .nil))))) (by decide +kernel)
private theorem p574543 : Nat.Prime 574543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (59, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p541 .nil)))) (by decide +kernel)
private theorem p129846719 : Nat.Prime 129846719 :=
  certified_prime (a:=7) (f:=[(2, 1), (113, 1), (574543, 1)]) (.cons p2 (.cons p113 (.cons p574543 .nil))) (by decide +kernel)
private theorem p1038773753 : Nat.Prime 1038773753 :=
  certified_prime (a:=3) (f:=[(2, 3), (129846719, 1)]) (.cons p2 (.cons p129846719 .nil)) (by decide +kernel)
private theorem row8056 : Covered 8056 8057 :=
  one (certified_pair (j:=8056) (d:=855) p1038772043 p1038773753 (by decide +kernel))
private theorem p1039030631 : Nat.Prime 1039030631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 2), (457, 1), (1879, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p457 (.cons p1879 .nil))))) (by decide +kernel)
private theorem p36529 : Nat.Prime 36529 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p1039030877 : Nat.Prime 1039030877 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (547, 1), (36529, 1)]) (.cons p2 (.cons p13 (.cons p547 (.cons p36529 .nil)))) (by decide +kernel)
private theorem row8057 : Covered 8057 8058 :=
  one (certified_pair (j:=8057) (d:=123) p1039030631 p1039030877 (by decide +kernel))
private theorem p1039288633 : Nat.Prime 1039288633 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (239, 1), (409, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p409 (.cons p443 .nil))))) (by decide +kernel)
private theorem p83477 : Nat.Prime 83477 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (509, 1)]) (.cons p2 (.cons p41 (.cons p509 .nil))) (by decide +kernel)
private theorem p1039288651 : Nat.Prime 1039288651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (83, 1), (83477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 (.cons p83477 .nil))))) (by decide +kernel)
private theorem row8058 : Covered 8058 8059 :=
  one (certified_pair (j:=8058) (d:=9) p1039288633 p1039288651 (by decide +kernel))
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p13523 : Nat.Prime 13523 :=
  certified_prime (a:=2) (f:=[(2, 1), (6761, 1)]) (.cons p2 (.cons p6761 .nil)) (by decide +kernel)
private theorem p162277 : Nat.Prime 162277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13523, 1)]) (.cons p2 (.cons p3 (.cons p13523 .nil))) (by decide +kernel)
private theorem p1039546463 : Nat.Prime 1039546463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3203, 1), (162277, 1)]) (.cons p2 (.cons p3203 (.cons p162277 .nil))) (by decide +kernel)
private theorem p51977333 : Nat.Prime 51977333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (51361, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p51361 .nil)))) (by decide +kernel)
private theorem p1039546661 : Nat.Prime 1039546661 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (51977333, 1)]) (.cons p2 (.cons p5 (.cons p51977333 .nil))) (by decide +kernel)
private theorem row8059 : Covered 8059 8060 :=
  one (certified_pair (j:=8059) (d:=99) p1039546463 p1039546661 (by decide +kernel))
private theorem p23631917 : Nat.Prime 23631917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (11, 1), (97, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p97 (.cons p113 .nil))))) (by decide +kernel)
private theorem p1039804349 : Nat.Prime 1039804349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23631917, 1)]) (.cons p2 (.cons p11 (.cons p23631917 .nil))) (by decide +kernel)
private theorem p2487571 : Nat.Prime 2487571 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (283, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 (.cons p293 .nil))))) (by decide +kernel)
private theorem p1039804679 : Nat.Prime 1039804679 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (19, 1), (2487571, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p2487571 .nil)))) (by decide +kernel)
private theorem row8060 : Covered 8060 8061 :=
  one (certified_pair (j:=8060) (d:=165) p1039804349 p1039804679 (by decide +kernel))
private theorem p1040062249 : Nat.Prime 1040062249 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (47, 1), (53, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p53 (.cons p1933 .nil))))) (by decide +kernel)
private theorem p173343791 : Nat.Prime 173343791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (109, 2), (1459, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p1459 .nil)))) (by decide +kernel)
private theorem p1040062747 : Nat.Prime 1040062747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (173343791, 1)]) (.cons p2 (.cons p3 (.cons p173343791 .nil))) (by decide +kernel)
private theorem row8061 : Covered 8061 8062 :=
  one (certified_pair (j:=8061) (d:=249) p1040062249 p1040062747 (by decide +kernel))
private theorem p8669333 : Nat.Prime 8669333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (269, 1), (1151, 1)]) (.cons p2 (.cons p7 (.cons p269 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p17338667 : Nat.Prime 17338667 :=
  certified_prime (a:=2) (f:=[(2, 1), (8669333, 1)]) (.cons p2 (.cons p8669333 .nil)) (by decide +kernel)
private theorem p104032003 : Nat.Prime 104032003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17338667, 1)]) (.cons p2 (.cons p3 (.cons p17338667 .nil))) (by decide +kernel)
private theorem p1040320031 : Nat.Prime 1040320031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (104032003, 1)]) (.cons p2 (.cons p5 (.cons p104032003 .nil))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p909371 : Nat.Prime 909371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (1181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1181 .nil))))) (by decide +kernel)
private theorem p1818743 : Nat.Prime 1818743 :=
  certified_prime (a:=5) (f:=[(2, 1), (909371, 1)]) (.cons p2 (.cons p909371 .nil)) (by decide +kernel)
private theorem p1040320997 : Nat.Prime 1040320997 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (1818743, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1818743 .nil)))) (by decide +kernel)
private theorem row8062 : Covered 8062 8063 :=
  one (certified_pair (j:=8062) (d:=483) p1040320031 p1040320997 (by decide +kernel))
private theorem p1040578421 : Nat.Prime 1040578421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (23, 1), (461, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p461 (.cons p701 .nil)))))) (by decide +kernel)
private theorem p520289351 : Nat.Prime 520289351 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 2), (7, 2), (19, 1), (11177, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p11177 .nil))))) (by decide +kernel)
private theorem p1040578703 : Nat.Prime 1040578703 :=
  certified_prime (a:=5) (f:=[(2, 1), (520289351, 1)]) (.cons p2 (.cons p520289351 .nil)) (by decide +kernel)
private theorem row8063 : Covered 8063 8064 :=
  one (certified_pair (j:=8063) (d:=141) p1040578421 p1040578703 (by decide +kernel))
private theorem p53327 : Nat.Prime 53327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p293 .nil)))) (by decide +kernel)
private theorem p1040836387 : Nat.Prime 1040836387 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3253, 1), (53327, 1)]) (.cons p2 (.cons p3 (.cons p3253 (.cons p53327 .nil)))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6199 : Nat.Prime 6199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p1033 .nil))) (by decide +kernel)
private theorem p1040836897 : Nat.Prime 1040836897 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (11, 1), (53, 1), (6199, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p6199 .nil))))) (by decide +kernel)
private theorem row8064 : Covered 8064 8065 :=
  one (certified_pair (j:=8064) (d:=255) p1040836387 p1040836897 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p759923 : Nat.Prime 759923 :=
  certified_prime (a:=2) (f:=[(2, 1), (409, 1), (929, 1)]) (.cons p2 (.cons p409 (.cons p929 .nil))) (by decide +kernel)
private theorem p1041094511 : Nat.Prime 1041094511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (137, 1), (759923, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p759923 .nil)))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p3098497 : Nat.Prime 3098497 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (8069, 1)]) (.cons p2 (.cons p3 (.cons p8069 .nil))) (by decide +kernel)
private theorem p260273749 : Nat.Prime 260273749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (3098497, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3098497 .nil)))) (by decide +kernel)
private theorem p1041094997 : Nat.Prime 1041094997 :=
  certified_prime (a:=2) (f:=[(2, 2), (260273749, 1)]) (.cons p2 (.cons p260273749 .nil)) (by decide +kernel)
private theorem row8065 : Covered 8065 8066 :=
  one (certified_pair (j:=8065) (d:=243) p1041094511 p1041094997 (by decide +kernel))
private theorem p26141 : Nat.Prime 26141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1307, 1)]) (.cons p2 (.cons p5 (.cons p1307 .nil))) (by decide +kernel)
private theorem p1041352877 : Nat.Prime 1041352877 :=
  certified_prime (a:=3) (f:=[(2, 2), (23, 1), (433, 1), (26141, 1)]) (.cons p2 (.cons p23 (.cons p433 (.cons p26141 .nil)))) (by decide +kernel)
private theorem p58787 : Nat.Prime 58787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p1041352919 : Nat.Prime 1041352919 :=
  certified_prime (a:=19) (f:=[(2, 1), (17, 1), (521, 1), (58787, 1)]) (.cons p2 (.cons p17 (.cons p521 (.cons p58787 .nil)))) (by decide +kernel)
private theorem row8066 : Covered 8066 8067 :=
  one (certified_pair (j:=8066) (d:=21) p1041352877 p1041352919 (by decide +kernel))
private theorem p76781 : Nat.Prime 76781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p349 .nil)))) (by decide +kernel)
private theorem p1041611047 : Nat.Prime 1041611047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (19, 1), (76781, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 (.cons p76781 .nil)))))) (by decide +kernel)
private theorem p7499 : Nat.Prime 7499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p23 (.cons p163 .nil))) (by decide +kernel)
private theorem p1041611101 : Nat.Prime 1041611101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (463, 1), (7499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p463 (.cons p7499 .nil))))) (by decide +kernel)
private theorem row8067 : Covered 8067 8068 :=
  one (certified_pair (j:=8067) (d:=27) p1041611047 p1041611101 (by decide +kernel))
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p11423 : Nat.Prime 11423 :=
  certified_prime (a:=5) (f:=[(2, 1), (5711, 1)]) (.cons p2 (.cons p5711 .nil)) (by decide +kernel)
private theorem p20035943 : Nat.Prime 20035943 :=
  certified_prime (a:=5) (f:=[(2, 1), (877, 1), (11423, 1)]) (.cons p2 (.cons p877 (.cons p11423 .nil))) (by decide +kernel)
private theorem p40071887 : Nat.Prime 40071887 :=
  certified_prime (a:=5) (f:=[(2, 1), (20035943, 1)]) (.cons p2 (.cons p20035943 .nil)) (by decide +kernel)
private theorem p1041869063 : Nat.Prime 1041869063 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (40071887, 1)]) (.cons p2 (.cons p13 (.cons p40071887 .nil))) (by decide +kernel)
private theorem p1041869501 : Nat.Prime 1041869501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (7, 1), (179, 1), (1663, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p179 (.cons p1663 .nil))))) (by decide +kernel)
private theorem row8068 : Covered 8068 8069 :=
  one (certified_pair (j:=8068) (d:=219) p1041869063 p1041869501 (by decide +kernel))
private theorem p405497 : Nat.Prime 405497 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (557, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p557 .nil)))) (by decide +kernel)
private theorem p1042127291 : Nat.Prime 1042127291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (257, 1), (405497, 1)]) (.cons p2 (.cons p5 (.cons p257 (.cons p405497 .nil)))) (by decide +kernel)
private theorem p47699 : Nat.Prime 47699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3407, 1)]) (.cons p2 (.cons p7 (.cons p3407 .nil))) (by decide +kernel)
private theorem p1042127753 : Nat.Prime 1042127753 :=
  certified_prime (a:=3) (f:=[(2, 3), (2731, 1), (47699, 1)]) (.cons p2 (.cons p2731 (.cons p47699 .nil))) (by decide +kernel)
private theorem row8069 : Covered 8069 8070 :=
  one (certified_pair (j:=8069) (d:=231) p1042127291 p1042127753 (by decide +kernel))
private theorem p198323 : Nat.Prime 198323 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (307, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p307 .nil)))) (by decide +kernel)
private theorem p1042385689 : Nat.Prime 1042385689 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (73, 1), (198323, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p198323 .nil)))) (by decide +kernel)
private theorem p7553521 : Nat.Prime 7553521 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 3), (5, 1), (13, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p269 .nil))))) (by decide +kernel)
private theorem p1042385899 : Nat.Prime 1042385899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (7553521, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p7553521 .nil)))) (by decide +kernel)
private theorem row8070 : Covered 8070 8071 :=
  one (certified_pair (j:=8070) (d:=105) p1042385689 p1042385899 (by decide +kernel))
private theorem p1493759 : Nat.Prime 1493759 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (4639, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p4639 .nil)))) (by decide +kernel)
private theorem p1042643783 : Nat.Prime 1042643783 :=
  certified_prime (a:=5) (f:=[(2, 1), (349, 1), (1493759, 1)]) (.cons p2 (.cons p349 (.cons p1493759 .nil))) (by decide +kernel)
private theorem p2580803 : Nat.Prime 2580803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (83, 1), (2221, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p2221 .nil)))) (by decide +kernel)
private theorem p1042644413 : Nat.Prime 1042644413 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (2580803, 1)]) (.cons p2 (.cons p101 (.cons p2580803 .nil))) (by decide +kernel)
private theorem row8071 : Covered 8071 8072 :=
  one (certified_pair (j:=8071) (d:=315) p1042643783 p1042644413 (by decide +kernel))
private theorem p219097 : Nat.Prime 219097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p179 .nil)))) (by decide +kernel)
private theorem p2190971 : Nat.Prime 2190971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (219097, 1)]) (.cons p2 (.cons p5 (.cons p219097 .nil))) (by decide +kernel)
private theorem p1042902197 : Nat.Prime 1042902197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (2190971, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2190971 .nil)))) (by decide +kernel)
private theorem p367219 : Nat.Prime 367219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p887 .nil)))) (by decide +kernel)
private theorem p1468877 : Nat.Prime 1468877 :=
  certified_prime (a:=2) (f:=[(2, 2), (367219, 1)]) (.cons p2 (.cons p367219 .nil)) (by decide +kernel)
private theorem p1042902671 : Nat.Prime 1042902671 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (71, 1), (1468877, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p1468877 .nil)))) (by decide +kernel)
private theorem row8072 : Covered 8072 8073 :=
  one (certified_pair (j:=8072) (d:=237) p1042902197 p1042902671 (by decide +kernel))
private theorem p5413 : Nat.Prime 5413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p32479 : Nat.Prime 32479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5413, 1)]) (.cons p2 (.cons p3 (.cons p5413 .nil))) (by decide +kernel)
private theorem p1043160523 : Nat.Prime 1043160523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (101, 1), (32479, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p101 (.cons p32479 .nil))))) (by decide +kernel)
private theorem p15551 : Nat.Prime 15551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p1043161081 : Nat.Prime 1043161081 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (43, 1), (15551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p43 (.cons p15551 .nil)))))) (by decide +kernel)
private theorem row8073 : Covered 8073 8074 :=
  one (certified_pair (j:=8073) (d:=279) p1043160523 p1043161081 (by decide +kernel))
private theorem p518083 : Nat.Prime 518083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p1043419163 : Nat.Prime 1043419163 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (53, 1), (518083, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p518083 .nil)))) (by decide +kernel)
private theorem p705013 : Nat.Prime 705013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p109 .nil))))) (by decide +kernel)
private theorem p1043419241 : Nat.Prime 1043419241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (705013, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p705013 .nil)))) (by decide +kernel)
private theorem row8074 : Covered 8074 8075 :=
  one (certified_pair (j:=8074) (d:=39) p1043419163 p1043419241 (by decide +kernel))
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p1043676719 : Nat.Prime 1043676719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (7237, 1), (10301, 1)]) (.cons p2 (.cons p7 (.cons p7237 (.cons p10301 .nil)))) (by decide +kernel)
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p23719967 : Nat.Prime 23719967 :=
  certified_prime (a:=5) (f:=[(2, 1), (2239, 1), (5297, 1)]) (.cons p2 (.cons p2239 (.cons p5297 .nil))) (by decide +kernel)
private theorem p1043678549 : Nat.Prime 1043678549 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23719967, 1)]) (.cons p2 (.cons p11 (.cons p23719967 .nil))) (by decide +kernel)
private theorem row8075 : Covered 8075 8076 :=
  one (certified_pair (j:=8075) (d:=915) p1043676719 p1043678549 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p94201 : Nat.Prime 94201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p1043935483 : Nat.Prime 1043935483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1847, 1), (94201, 1)]) (.cons p2 (.cons p3 (.cons p1847 (.cons p94201 .nil)))) (by decide +kernel)
private theorem p1043936713 : Nat.Prime 1043936713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (13, 1), (137, 1), (1163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p137 (.cons p1163 .nil)))))) (by decide +kernel)
private theorem row8076 : Covered 8076 8077 :=
  one (certified_pair (j:=8076) (d:=615) p1043935483 p1043936713 (by decide +kernel))
private theorem p99713 : Nat.Prime 99713 :=
  certified_prime (a:=3) (f:=[(2, 7), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p1044194537 : Nat.Prime 1044194537 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (17, 1), (99713, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p99713 .nil))))) (by decide +kernel)
private theorem p5220973 : Nat.Prime 5220973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (19, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p449 .nil))))) (by decide +kernel)
private theorem p20883893 : Nat.Prime 20883893 :=
  certified_prime (a:=2) (f:=[(2, 2), (5220973, 1)]) (.cons p2 (.cons p5220973 .nil)) (by decide +kernel)
private theorem p1044194651 : Nat.Prime 1044194651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (20883893, 1)]) (.cons p2 (.cons p5 (.cons p20883893 .nil))) (by decide +kernel)
private theorem row8077 : Covered 8077 8078 :=
  one (certified_pair (j:=8077) (d:=57) p1044194537 p1044194651 (by decide +kernel))
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1044453071 : Nat.Prime 1044453071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (167, 1), (311, 1), (2011, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p311 (.cons p2011 .nil))))) (by decide +kernel)
private theorem p25153 : Nat.Prime 25153 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p1044453173 : Nat.Prime 1044453173 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (1483, 1), (25153, 1)]) (.cons p2 (.cons p7 (.cons p1483 (.cons p25153 .nil)))) (by decide +kernel)
private theorem row8078 : Covered 8078 8079 :=
  one (certified_pair (j:=8078) (d:=51) p1044453071 p1044453173 (by decide +kernel))
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p144737 : Nat.Prime 144737 :=
  certified_prime (a:=3) (f:=[(2, 5), (4523, 1)]) (.cons p2 (.cons p4523 .nil)) (by decide +kernel)
private theorem p1044711667 : Nat.Prime 1044711667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1), (144737, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p144737 .nil)))) (by decide +kernel)
private theorem p30187 : Nat.Prime 30187 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1044711697 : Nat.Prime 1044711697 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (103, 1), (30187, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p30187 .nil))))) (by decide +kernel)
private theorem row8079 : Covered 8079 8080 :=
  one (certified_pair (j:=8079) (d:=15) p1044711667 p1044711697 (by decide +kernel))
private theorem p1004779 : Nat.Prime 1004779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p809 .nil)))) (by decide +kernel)
private theorem p40191161 : Nat.Prime 40191161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1004779, 1)]) (.cons p2 (.cons p5 (.cons p1004779 .nil))) (by decide +kernel)
private theorem p1044970187 : Nat.Prime 1044970187 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (40191161, 1)]) (.cons p2 (.cons p13 (.cons p40191161 .nil))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p1044970361 : Nat.Prime 1044970361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (19, 1), (89, 1), (2207, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p89 (.cons p2207 .nil)))))) (by decide +kernel)
private theorem row8080 : Covered 8080 8081 :=
  one (certified_pair (j:=8080) (d:=87) p1044970187 p1044970361 (by decide +kernel))
private theorem p241951 : Nat.Prime 241951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (1613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p65326771 : Nat.Prime 65326771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (241951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241951 .nil)))) (by decide +kernel)
private theorem p1045228337 : Nat.Prime 1045228337 :=
  certified_prime (a:=3) (f:=[(2, 4), (65326771, 1)]) (.cons p2 (.cons p65326771 .nil)) (by decide +kernel)
private theorem p69193 : Nat.Prime 69193 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (31, 2)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1045229459 : Nat.Prime 1045229459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (83, 1), (69193, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p83 (.cons p69193 .nil))))) (by decide +kernel)
private theorem row8081 : Covered 8081 8082 :=
  one (certified_pair (j:=8081) (d:=561) p1045228337 p1045229459 (by decide +kernel))
private theorem p44417 : Nat.Prime 44417 :=
  certified_prime (a:=3) (f:=[(2, 7), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p1045487347 : Nat.Prime 1045487347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3923, 1), (44417, 1)]) (.cons p2 (.cons p3 (.cons p3923 (.cons p44417 .nil)))) (by decide +kernel)
private theorem p1045487761 : Nat.Prime 1045487761 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (151, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p151 (.cons p1697 .nil)))))) (by decide +kernel)
private theorem row8082 : Covered 8082 8083 :=
  one (certified_pair (j:=8082) (d:=207) p1045487347 p1045487761 (by decide +kernel))
private theorem p1045746131 : Nat.Prime 1045746131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (13, 1), (19, 1), (3499, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p19 (.cons p3499 .nil)))))) (by decide +kernel)
private theorem p9337021 : Nat.Prime 9337021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p43 (.cons p47 .nil))))))) (by decide +kernel)
private theorem p1045746353 : Nat.Prime 1045746353 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (9337021, 1)]) (.cons p2 (.cons p7 (.cons p9337021 .nil))) (by decide +kernel)
private theorem row8083 : Covered 8083 8084 :=
  one (certified_pair (j:=8083) (d:=111) p1045746131 p1045746353 (by decide +kernel))
private theorem p13649 : Nat.Prime 13649 :=
  certified_prime (a:=3) (f:=[(2, 4), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p10673519 : Nat.Prime 10673519 :=
  certified_prime (a:=23) (f:=[(2, 1), (17, 1), (23, 1), (13649, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p13649 .nil)))) (by decide +kernel)
private theorem p1046004863 : Nat.Prime 1046004863 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (10673519, 1)]) (.cons p2 (.cons p7 (.cons p10673519 .nil))) (by decide +kernel)
private theorem p1803457 : Nat.Prime 1803457 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1046005061 : Nat.Prime 1046005061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (1803457, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1803457 .nil)))) (by decide +kernel)
private theorem row8084 : Covered 8084 8085 :=
  one (certified_pair (j:=8084) (d:=99) p1046004863 p1046005061 (by decide +kernel))
private theorem p20071 : Nat.Prime 20071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p1046261089 : Nat.Prime 1046261089 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (181, 1), (20071, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p20071 .nil)))) (by decide +kernel)
private theorem p9791 : Nat.Prime 9791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p13413671 : Nat.Prime 13413671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (137, 1), (9791, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p9791 .nil)))) (by decide +kernel)
private theorem p1046266339 : Nat.Prime 1046266339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (13413671, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p13413671 .nil)))) (by decide +kernel)
private theorem row8085 : Covered 8085 8086 :=
  one (certified_pair (j:=8085) (d:=2625) p1046261089 p1046266339 (by decide +kernel))
private theorem p7809869 : Nat.Prime 7809869 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (53, 1), (197, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p53 (.cons p197 .nil))))) (by decide +kernel)
private theorem p1046522447 : Nat.Prime 1046522447 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (7809869, 1)]) (.cons p2 (.cons p67 (.cons p7809869 .nil))) (by decide +kernel)
private theorem p8087 : Nat.Prime 8087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p13 (.cons p311 .nil))) (by decide +kernel)
private theorem p21802553 : Nat.Prime 21802553 :=
  certified_prime (a:=3) (f:=[(2, 3), (337, 1), (8087, 1)]) (.cons p2 (.cons p337 (.cons p8087 .nil))) (by decide +kernel)
private theorem p261630637 : Nat.Prime 261630637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (21802553, 1)]) (.cons p2 (.cons p3 (.cons p21802553 .nil))) (by decide +kernel)
private theorem p1046522549 : Nat.Prime 1046522549 :=
  certified_prime (a:=2) (f:=[(2, 2), (261630637, 1)]) (.cons p2 (.cons p261630637 .nil)) (by decide +kernel)
private theorem row8086 : Covered 8086 8087 :=
  one (certified_pair (j:=8086) (d:=51) p1046522447 p1046522549 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p31337 : Nat.Prime 31337 :=
  certified_prime (a:=3) (f:=[(2, 3), (3917, 1)]) (.cons p2 (.cons p3917 .nil)) (by decide +kernel)
private theorem p1046781149 : Nat.Prime 1046781149 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (1193, 1), (31337, 1)]) (.cons p2 (.cons p7 (.cons p1193 (.cons p31337 .nil)))) (by decide +kernel)
private theorem p99089 : Nat.Prime 99089 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (563, 1)]) (.cons p2 (.cons p11 (.cons p563 .nil))) (by decide +kernel)
private theorem p198179 : Nat.Prime 198179 :=
  certified_prime (a:=2) (f:=[(2, 1), (99089, 1)]) (.cons p2 (.cons p99089 .nil)) (by decide +kernel)
private theorem p1046781479 : Nat.Prime 1046781479 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (139, 1), (198179, 1)]) (.cons p2 (.cons p19 (.cons p139 (.cons p198179 .nil)))) (by decide +kernel)
private theorem row8087 : Covered 8087 8088 :=
  one (certified_pair (j:=8087) (d:=165) p1046781149 p1046781479 (by decide +kernel))
private theorem p32173 : Nat.Prime 32173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 .nil)))) (by decide +kernel)
private theorem p514769 : Nat.Prime 514769 :=
  certified_prime (a:=3) (f:=[(2, 4), (32173, 1)]) (.cons p2 (.cons p32173 .nil)) (by decide +kernel)
private theorem p1047040147 : Nat.Prime 1047040147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (113, 1), (514769, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p514769 .nil)))) (by decide +kernel)
private theorem p18439 : Nat.Prime 18439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p1047040177 : Nat.Prime 1047040177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 2), (18439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p18439 .nil))))) (by decide +kernel)
private theorem row8088 : Covered 8088 8089 :=
  one (certified_pair (j:=8088) (d:=15) p1047040147 p1047040177 (by decide +kernel))
private theorem p317171 : Nat.Prime 317171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (197, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p197 .nil))))) (by decide +kernel)
private theorem p1047298643 : Nat.Prime 1047298643 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (127, 1), (317171, 1)]) (.cons p2 (.cons p13 (.cons p127 (.cons p317171 .nil)))) (by decide +kernel)
private theorem p1047299441 : Nat.Prime 1047299441 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (229, 1), (5197, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p229 (.cons p5197 .nil))))) (by decide +kernel)
private theorem row8089 : Covered 8089 8090 :=
  one (certified_pair (j:=8089) (d:=399) p1047298643 p1047299441 (by decide +kernel))
private theorem p261889447 : Nat.Prime 261889447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (227, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p227 (.cons p2113 .nil)))))) (by decide +kernel)
private theorem p1047557789 : Nat.Prime 1047557789 :=
  certified_prime (a:=2) (f:=[(2, 2), (261889447, 1)]) (.cons p2 (.cons p261889447 .nil)) (by decide +kernel)
private theorem p304169 : Nat.Prime 304169 :=
  certified_prime (a:=3) (f:=[(2, 3), (193, 1), (197, 1)]) (.cons p2 (.cons p193 (.cons p197 .nil))) (by decide +kernel)
private theorem p12775099 : Nat.Prime 12775099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (304169, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p304169 .nil)))) (by decide +kernel)
private theorem p1047558119 : Nat.Prime 1047558119 :=
  certified_prime (a:=11) (f:=[(2, 1), (41, 1), (12775099, 1)]) (.cons p2 (.cons p41 (.cons p12775099 .nil))) (by decide +kernel)
private theorem row8090 : Covered 8090 8091 :=
  one (certified_pair (j:=8090) (d:=165) p1047557789 p1047558119 (by decide +kernel))
private theorem p2862887 : Nat.Prime 2862887 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (149, 1), (739, 1)]) (.cons p2 (.cons p13 (.cons p149 (.cons p739 .nil)))) (by decide +kernel)
private theorem p1047816643 : Nat.Prime 1047816643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (2862887, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2862887 .nil)))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p1047817153 : Nat.Prime 1047817153 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (463, 1), (3929, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p3929 .nil)))) (by decide +kernel)
private theorem row8091 : Covered 8091 8092 :=
  one (certified_pair (j:=8091) (d:=255) p1047816643 p1047817153 (by decide +kernel))
private theorem p38377 : Nat.Prime 38377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1048075871 : Nat.Prime 1048075871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2731, 1), (38377, 1)]) (.cons p2 (.cons p5 (.cons p2731 (.cons p38377 .nil)))) (by decide +kernel)
private theorem p8093 : Nat.Prime 8093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p16187 : Nat.Prime 16187 :=
  certified_prime (a:=2) (f:=[(2, 1), (8093, 1)]) (.cons p2 (.cons p8093 .nil)) (by decide +kernel)
private theorem p1048075877 : Nat.Prime 1048075877 :=
  certified_prime (a:=2) (f:=[(2, 2), (16187, 2)]) (.cons p2 (.cons p16187 .nil)) (by decide +kernel)
private theorem row8092 : Covered 8092 8093 :=
  one (certified_pair (j:=8092) (d:=3) p1048075871 p1048075877 (by decide +kernel))
private theorem p5591 : Nat.Prime 5591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p11719 : Nat.Prime 11719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p524167433 : Nat.Prime 524167433 :=
  certified_prime (a:=3) (f:=[(2, 3), (5591, 1), (11719, 1)]) (.cons p2 (.cons p5591 (.cons p11719 .nil))) (by decide +kernel)
private theorem p1048334867 : Nat.Prime 1048334867 :=
  certified_prime (a:=2) (f:=[(2, 1), (524167433, 1)]) (.cons p2 (.cons p524167433 .nil)) (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p128221 : Nat.Prime 128221 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2137 .nil)))) (by decide +kernel)
private theorem p1048334897 : Nat.Prime 1048334897 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (73, 1), (128221, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p128221 .nil)))) (by decide +kernel)
private theorem row8093 : Covered 8093 8094 :=
  one (certified_pair (j:=8093) (d:=15) p1048334867 p1048334897 (by decide +kernel))
private theorem p1048593811 : Nat.Prime 1048593811 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (829, 1), (3833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p829 (.cons p3833 .nil)))))) (by decide +kernel)
private theorem p2427301 : Nat.Prime 2427301 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 3), (5, 2), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p31 .nil))))) (by decide +kernel)
private theorem p1048594033 : Nat.Prime 1048594033 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 3), (2427301, 1)]) (.cons p2 (.cons p3 (.cons p2427301 .nil))) (by decide +kernel)
private theorem row8094 : Covered 8094 8095 :=
  one (certified_pair (j:=8094) (d:=111) p1048593811 p1048594033 (by decide +kernel))
private theorem p15607 : Nat.Prime 15607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1048852829 : Nat.Prime 1048852829 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (317, 1), (15607, 1)]) (.cons p2 (.cons p53 (.cons p317 (.cons p15607 .nil)))) (by decide +kernel)
private theorem p5042563 : Nat.Prime 5042563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (71, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p71 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p20170253 : Nat.Prime 20170253 :=
  certified_prime (a:=2) (f:=[(2, 2), (5042563, 1)]) (.cons p2 (.cons p5042563 .nil)) (by decide +kernel)
private theorem p524426579 : Nat.Prime 524426579 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (20170253, 1)]) (.cons p2 (.cons p13 (.cons p20170253 .nil))) (by decide +kernel)
private theorem p1048853159 : Nat.Prime 1048853159 :=
  certified_prime (a:=7) (f:=[(2, 1), (524426579, 1)]) (.cons p2 (.cons p524426579 .nil)) (by decide +kernel)
private theorem row8095 : Covered 8095 8096 :=
  one (certified_pair (j:=8095) (d:=165) p1048852829 p1048853159 (by decide +kernel))
private theorem p18734141 : Nat.Prime 18734141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1), (5233, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p5233 .nil)))) (by decide +kernel)
private theorem p1049111897 : Nat.Prime 1049111897 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (18734141, 1)]) (.cons p2 (.cons p7 (.cons p18734141 .nil))) (by decide +kernel)
private theorem p294529 : Nat.Prime 294529 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1049112299 : Nat.Prime 1049112299 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (137, 1), (294529, 1)]) (.cons p2 (.cons p13 (.cons p137 (.cons p294529 .nil)))) (by decide +kernel)
private theorem row8096 : Covered 8096 8097 :=
  one (certified_pair (j:=8096) (d:=201) p1049111897 p1049112299 (by decide +kernel))
private theorem p1049371069 : Nat.Prime 1049371069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (389, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p389 (.cons p4783 .nil))))) (by decide +kernel)
private theorem p1355777 : Nat.Prime 1355777 :=
  certified_prime (a:=3) (f:=[(2, 12), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p1049371399 : Nat.Prime 1049371399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (43, 1), (1355777, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1355777 .nil)))) (by decide +kernel)
private theorem row8097 : Covered 8097 8098 :=
  one (certified_pair (j:=8097) (d:=165) p1049371069 p1049371399 (by decide +kernel))
private theorem p15443 : Nat.Prime 15443 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1103, 1)]) (.cons p2 (.cons p7 (.cons p1103 .nil))) (by decide +kernel)
private theorem p8895169 : Nat.Prime 8895169 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (15443, 1)]) (.cons p2 (.cons p3 (.cons p15443 .nil))) (by decide +kernel)
private theorem p1049629943 : Nat.Prime 1049629943 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (8895169, 1)]) (.cons p2 (.cons p59 (.cons p8895169 .nil))) (by decide +kernel)
private theorem p39371 : Nat.Prime 39371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p127 .nil)))) (by decide +kernel)
private theorem p1049630861 : Nat.Prime 1049630861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (43, 1), (39371, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p43 (.cons p39371 .nil))))) (by decide +kernel)
private theorem row8098 : Covered 8098 8099 :=
  one (certified_pair (j:=8098) (d:=459) p1049629943 p1049630861 (by decide +kernel))
private theorem p262472321 : Nat.Prime 262472321 :=
  certified_prime (a:=7) (f:=[(2, 7), (5, 1), (11, 1), (23, 1), (1621, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p1621 .nil))))) (by decide +kernel)
private theorem p524944643 : Nat.Prime 524944643 :=
  certified_prime (a:=2) (f:=[(2, 1), (262472321, 1)]) (.cons p2 (.cons p262472321 .nil)) (by decide +kernel)
private theorem p1049889287 : Nat.Prime 1049889287 :=
  certified_prime (a:=5) (f:=[(2, 1), (524944643, 1)]) (.cons p2 (.cons p524944643 .nil)) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p12791 : Nat.Prime 12791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p1279 .nil))) (by decide +kernel)
private theorem p230239 : Nat.Prime 230239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (12791, 1)]) (.cons p2 (.cons p3 (.cons p12791 .nil))) (by decide +kernel)
private theorem p13814341 : Nat.Prime 13814341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (230239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p230239 .nil)))) (by decide +kernel)
private theorem p1049889917 : Nat.Prime 1049889917 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (13814341, 1)]) (.cons p2 (.cons p19 (.cons p13814341 .nil))) (by decide +kernel)
private theorem row8099 : Covered 8099 8100 :=
  one (certified_pair (j:=8099) (d:=315) p1049889287 p1049889917 (by decide +kernel))
private theorem p627329 : Nat.Prime 627329 :=
  certified_prime (a:=3) (f:=[(2, 7), (13, 2), (29, 1)]) (.cons p2 (.cons p13 (.cons p29 .nil))) (by decide +kernel)
private theorem p1050148747 : Nat.Prime 1050148747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (31, 1), (627329, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p627329 .nil)))) (by decide +kernel)
private theorem p1050148921 : Nat.Prime 1050148921 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (2477, 1), (3533, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2477 (.cons p3533 .nil))))) (by decide +kernel)
private theorem row8100 : Covered 8100 8101 :=
  one (certified_pair (j:=8100) (d:=87) p1050148747 p1050148921 (by decide +kernel))
private theorem p9419 : Nat.Prime 9419 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (277, 1)]) (.cons p2 (.cons p17 (.cons p277 .nil))) (by decide +kernel)
private theorem p1601231 : Nat.Prime 1601231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (9419, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p9419 .nil)))) (by decide +kernel)
private theorem p1050407537 : Nat.Prime 1050407537 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (1601231, 1)]) (.cons p2 (.cons p41 (.cons p1601231 .nil))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1050408659 : Nat.Prime 1050408659 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (83, 1), (643, 1), (757, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p643 (.cons p757 .nil))))) (by decide +kernel)
private theorem row8101 : Covered 8101 8102 :=
  one (certified_pair (j:=8101) (d:=561) p1050407537 p1050408659 (by decide +kernel))
private theorem p172807 : Nat.Prime 172807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p347 .nil)))) (by decide +kernel)
private theorem p1728071 : Nat.Prime 1728071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (172807, 1)]) (.cons p2 (.cons p5 (.cons p172807 .nil))) (by decide +kernel)
private theorem p1050667169 : Nat.Prime 1050667169 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (1728071, 1)]) (.cons p2 (.cons p19 (.cons p1728071 .nil))) (by decide +kernel)
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p1050667619 : Nat.Prime 1050667619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (83, 1), (6323, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p83 (.cons p6323 .nil)))))) (by decide +kernel)
private theorem row8102 : Covered 8102 8103 :=
  one (certified_pair (j:=8102) (d:=225) p1050667169 p1050667619 (by decide +kernel))
private theorem p26339 : Nat.Prime 26339 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1013, 1)]) (.cons p2 (.cons p13 (.cons p1013 .nil))) (by decide +kernel)
private theorem p1050926101 : Nat.Prime 1050926101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (19, 1), (26339, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p26339 .nil)))))) (by decide +kernel)
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1050927343 : Nat.Prime 1050927343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (2179, 1), (2593, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p2179 (.cons p2593 .nil))))) (by decide +kernel)
private theorem row8103 : Covered 8103 8104 :=
  one (certified_pair (j:=8103) (d:=621) p1050926101 p1050927343 (by decide +kernel))
private theorem p1142593 : Nat.Prime 1142593 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p541 .nil)))) (by decide +kernel)
private theorem p52559279 : Nat.Prime 52559279 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (1142593, 1)]) (.cons p2 (.cons p23 (.cons p1142593 .nil))) (by decide +kernel)
private theorem p1051185581 : Nat.Prime 1051185581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (52559279, 1)]) (.cons p2 (.cons p5 (.cons p52559279 .nil))) (by decide +kernel)
private theorem p276337 : Nat.Prime 276337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (19, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1658023 : Nat.Prime 1658023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (276337, 1)]) (.cons p2 (.cons p3 (.cons p276337 .nil))) (by decide +kernel)
private theorem p1051186583 : Nat.Prime 1051186583 :=
  certified_prime (a:=5) (f:=[(2, 1), (317, 1), (1658023, 1)]) (.cons p2 (.cons p317 (.cons p1658023 .nil))) (by decide +kernel)
private theorem row8104 : Covered 8104 8105 :=
  one (certified_pair (j:=8104) (d:=501) p1051185581 p1051186583 (by decide +kernel))
private theorem p8111 : Nat.Prime 8111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p5 (.cons p811 .nil))) (by decide +kernel)
private theorem p16223 : Nat.Prime 16223 :=
  certified_prime (a:=5) (f:=[(2, 1), (8111, 1)]) (.cons p2 (.cons p8111 .nil)) (by decide +kernel)
private theorem p47792959 : Nat.Prime 47792959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (491, 1), (16223, 1)]) (.cons p2 (.cons p3 (.cons p491 (.cons p16223 .nil)))) (by decide +kernel)
private theorem p1051445099 : Nat.Prime 1051445099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (47792959, 1)]) (.cons p2 (.cons p11 (.cons p47792959 .nil))) (by decide +kernel)
private theorem p42397 : Nat.Prime 42397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3533, 1)]) (.cons p2 (.cons p3 (.cons p3533 .nil))) (by decide +kernel)
private theorem p4239701 : Nat.Prime 4239701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (42397, 1)]) (.cons p2 (.cons p5 (.cons p42397 .nil))) (by decide +kernel)
private theorem p1051445849 : Nat.Prime 1051445849 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (4239701, 1)]) (.cons p2 (.cons p31 (.cons p4239701 .nil))) (by decide +kernel)
private theorem row8105 : Covered 8105 8106 :=
  one (certified_pair (j:=8105) (d:=375) p1051445099 p1051445849 (by decide +kernel))
private theorem p30757 : Nat.Prime 30757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p233 .nil)))) (by decide +kernel)
private theorem p1051704859 : Nat.Prime 1051704859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (139, 1), (30757, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p139 (.cons p30757 .nil))))) (by decide +kernel)
private theorem p14607013 : Nat.Prime 14607013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (53, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p53 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p1051704937 : Nat.Prime 1051704937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (14607013, 1)]) (.cons p2 (.cons p3 (.cons p14607013 .nil))) (by decide +kernel)
private theorem row8106 : Covered 8106 8107 :=
  one (certified_pair (j:=8106) (d:=39) p1051704859 p1051704937 (by decide +kernel))
private theorem p23908277 : Nat.Prime 23908277 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (223, 1), (547, 1)]) (.cons p2 (.cons p7 (.cons p223 (.cons p547 .nil)))) (by decide +kernel)
private theorem p1051964189 : Nat.Prime 1051964189 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23908277, 1)]) (.cons p2 (.cons p11 (.cons p23908277 .nil))) (by decide +kernel)
private theorem p198409 : Nat.Prime 198409 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p1051964519 : Nat.Prime 1051964519 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (241, 1), (198409, 1)]) (.cons p2 (.cons p11 (.cons p241 (.cons p198409 .nil)))) (by decide +kernel)
private theorem row8107 : Covered 8107 8108 :=
  one (certified_pair (j:=8107) (d:=165) p1051964189 p1051964519 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p12379 : Nat.Prime 12379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p2063 .nil))) (by decide +kernel)
private theorem p123791 : Nat.Prime 123791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (12379, 1)]) (.cons p2 (.cons p5 (.cons p12379 .nil))) (by decide +kernel)
private theorem p6189551 : Nat.Prime 6189551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (123791, 1)]) (.cons p2 (.cons p5 (.cons p123791 .nil))) (by decide +kernel)
private theorem p1052223671 : Nat.Prime 1052223671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (6189551, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p6189551 .nil)))) (by decide +kernel)
private theorem p93481 : Nat.Prime 93481 :=
  certified_prime (a:=35) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41 .nil))))) (by decide +kernel)
private theorem p560887 : Nat.Prime 560887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (93481, 1)]) (.cons p2 (.cons p3 (.cons p93481 .nil))) (by decide +kernel)
private theorem p1052224013 : Nat.Prime 1052224013 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (67, 1), (560887, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p560887 .nil)))) (by decide +kernel)
private theorem row8108 : Covered 8108 8109 :=
  one (certified_pair (j:=8108) (d:=171) p1052223671 p1052224013 (by decide +kernel))
private theorem p4176521 : Nat.Prime 4176521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (193, 1), (541, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p541 .nil)))) (by decide +kernel)
private theorem p1052483293 : Nat.Prime 1052483293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (4176521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4176521 .nil)))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p7817 : Nat.Prime 7817 :=
  certified_prime (a:=3) (f:=[(2, 3), (977, 1)]) (.cons p2 (.cons p977 .nil)) (by decide +kernel)
private theorem p515923 : Nat.Prime 515923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (7817, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7817 .nil)))) (by decide +kernel)
private theorem p2063693 : Nat.Prime 2063693 :=
  certified_prime (a:=2) (f:=[(2, 2), (515923, 1)]) (.cons p2 (.cons p515923 .nil)) (by decide +kernel)
private theorem p1052483431 : Nat.Prime 1052483431 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (2063693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p2063693 .nil))))) (by decide +kernel)
private theorem row8109 : Covered 8109 8110 :=
  one (certified_pair (j:=8109) (d:=69) p1052483293 p1052483431 (by decide +kernel))
private theorem p1052742419 : Nat.Prime 1052742419 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (71, 1), (257, 1), (317, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71 (.cons p257 (.cons p317 .nil)))))) (by decide +kernel)
private theorem p220793 : Nat.Prime 220793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (193, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p193 .nil)))) (by decide +kernel)
private theorem p441587 : Nat.Prime 441587 :=
  certified_prime (a:=2) (f:=[(2, 1), (220793, 1)]) (.cons p2 (.cons p220793 .nil)) (by decide +kernel)
private theorem p1052743409 : Nat.Prime 1052743409 :=
  certified_prime (a:=3) (f:=[(2, 4), (149, 1), (441587, 1)]) (.cons p2 (.cons p149 (.cons p441587 .nil))) (by decide +kernel)
private theorem row8110 : Covered 8110 8111 :=
  one (certified_pair (j:=8110) (d:=495) p1052742419 p1052743409 (by decide +kernel))
private theorem p15679 : Nat.Prime 15679 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7212341 : Nat.Prime 7212341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (15679, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p15679 .nil)))) (by decide +kernel)
private theorem p1053001787 : Nat.Prime 1053001787 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (7212341, 1)]) (.cons p2 (.cons p73 (.cons p7212341 .nil))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p123941 : Nat.Prime 123941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6197, 1)]) (.cons p2 (.cons p5 (.cons p6197 .nil))) (by decide +kernel)
private theorem p2230939 : Nat.Prime 2230939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (123941, 1)]) (.cons p2 (.cons p3 (.cons p123941 .nil))) (by decide +kernel)
private theorem p1053003209 : Nat.Prime 1053003209 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (2230939, 1)]) (.cons p2 (.cons p59 (.cons p2230939 .nil))) (by decide +kernel)
private theorem row8111 : Covered 8111 8112 :=
  one (certified_pair (j:=8111) (d:=711) p1053001787 p1053003209 (by decide +kernel))
private theorem p81953 : Nat.Prime 81953 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (197, 1)]) (.cons p2 (.cons p13 (.cons p197 .nil))) (by decide +kernel)
private theorem p491719 : Nat.Prime 491719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (81953, 1)]) (.cons p2 (.cons p3 (.cons p81953 .nil))) (by decide +kernel)
private theorem p1053262099 : Nat.Prime 1053262099 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (491719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p491719 .nil))))) (by decide +kernel)
private theorem p7507 : Nat.Prime 7507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p1053262129 : Nat.Prime 1053262129 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (37, 1), (79, 1), (7507, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p79 (.cons p7507 .nil))))) (by decide +kernel)
private theorem row8112 : Covered 8112 8113 :=
  one (certified_pair (j:=8112) (d:=15) p1053262099 p1053262129 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p711839 : Nat.Prime 711839 :=
  certified_prime (a:=7) (f:=[(2, 1), (157, 1), (2267, 1)]) (.cons p2 (.cons p157 (.cons p2267 .nil))) (by decide +kernel)
private theorem p52676087 : Nat.Prime 52676087 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (711839, 1)]) (.cons p2 (.cons p37 (.cons p711839 .nil))) (by decide +kernel)
private theorem p1053521741 : Nat.Prime 1053521741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (52676087, 1)]) (.cons p2 (.cons p5 (.cons p52676087 .nil))) (by decide +kernel)
private theorem p384497 : Nat.Prime 384497 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (3433, 1)]) (.cons p2 (.cons p7 (.cons p3433 .nil))) (by decide +kernel)
private theorem p526760891 : Nat.Prime 526760891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (137, 1), (384497, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p384497 .nil)))) (by decide +kernel)
private theorem p1053521783 : Nat.Prime 1053521783 :=
  certified_prime (a:=5) (f:=[(2, 1), (526760891, 1)]) (.cons p2 (.cons p526760891 .nil)) (by decide +kernel)
private theorem row8113 : Covered 8113 8114 :=
  one (certified_pair (j:=8113) (d:=21) p1053521741 p1053521783 (by decide +kernel))
private theorem p3371 : Nat.Prime 3371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p337 .nil))) (by decide +kernel)
private theorem p1053781343 : Nat.Prime 1053781343 :=
  certified_prime (a:=5) (f:=[(2, 1), (149, 1), (1049, 1), (3371, 1)]) (.cons p2 (.cons p149 (.cons p1049 (.cons p3371 .nil)))) (by decide +kernel)
private theorem p752701 : Nat.Prime 752701 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p193 .nil))))) (by decide +kernel)
private theorem p7527011 : Nat.Prime 7527011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (752701, 1)]) (.cons p2 (.cons p5 (.cons p752701 .nil))) (by decide +kernel)
private theorem p1053781541 : Nat.Prime 1053781541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (7527011, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7527011 .nil)))) (by decide +kernel)
private theorem row8114 : Covered 8114 8115 :=
  one (certified_pair (j:=8114) (d:=99) p1053781343 p1053781541 (by decide +kernel))
private theorem p1054040149 : Nat.Prime 1054040149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (7, 1), (29, 1), (131, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p131 (.cons p367 .nil)))))) (by decide +kernel)
private theorem p139313 : Nat.Prime 139313 :=
  certified_prime (a:=3) (f:=[(2, 4), (8707, 1)]) (.cons p2 (.cons p8707 .nil)) (by decide +kernel)
private theorem p1054042159 : Nat.Prime 1054042159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (97, 1), (139313, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 (.cons p139313 .nil))))) (by decide +kernel)
private theorem row8115 : Covered 8115 8116 :=
  one (certified_pair (j:=8115) (d:=1005) p1054040149 p1054042159 (by decide +kernel))
private theorem p60149 : Nat.Prime 60149 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1367, 1)]) (.cons p2 (.cons p11 (.cons p1367 .nil))) (by decide +kernel)
private theorem p120299 : Nat.Prime 120299 :=
  certified_prime (a:=2) (f:=[(2, 1), (60149, 1)]) (.cons p2 (.cons p60149 .nil)) (by decide +kernel)
private theorem p527150219 : Nat.Prime 527150219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (313, 1), (120299, 1)]) (.cons p2 (.cons p7 (.cons p313 (.cons p120299 .nil)))) (by decide +kernel)
private theorem p1054300439 : Nat.Prime 1054300439 :=
  certified_prime (a:=11) (f:=[(2, 1), (527150219, 1)]) (.cons p2 (.cons p527150219 .nil)) (by decide +kernel)
private theorem p22679 : Nat.Prime 22679 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p263575339 : Nat.Prime 263575339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (149, 1), (22679, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p149 (.cons p22679 .nil))))) (by decide +kernel)
private theorem p1054301357 : Nat.Prime 1054301357 :=
  certified_prime (a:=2) (f:=[(2, 2), (263575339, 1)]) (.cons p2 (.cons p263575339 .nil)) (by decide +kernel)
private theorem row8116 : Covered 8116 8117 :=
  one (certified_pair (j:=8116) (d:=459) p1054300439 p1054301357 (by decide +kernel))
private theorem p8117 : Nat.Prime 8117 :=
  certified_prime (a:=2) (f:=[(2, 2), (2029, 1)]) (.cons p2 (.cons p2029 .nil)) (by decide +kernel)
private theorem p1054560641 : Nat.Prime 1054560641 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (7, 1), (29, 1), (8117, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p8117 .nil))))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p527280353 : Nat.Prime 527280353 :=
  certified_prime (a:=3) (f:=[(2, 5), (67, 1), (331, 1), (743, 1)]) (.cons p2 (.cons p67 (.cons p331 (.cons p743 .nil)))) (by decide +kernel)
private theorem p1054560707 : Nat.Prime 1054560707 :=
  certified_prime (a:=2) (f:=[(2, 1), (527280353, 1)]) (.cons p2 (.cons p527280353 .nil)) (by decide +kernel)
private theorem row8117 : Covered 8117 8118 :=
  one (certified_pair (j:=8117) (d:=33) p1054560641 p1054560707 (by decide +kernel))
private theorem p16111 : Nat.Prime 16111 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p1054819393 : Nat.Prime 1054819393 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1), (31, 1), (16111, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p16111 .nil))))) (by decide +kernel)
private theorem p266369 : Nat.Prime 266369 :=
  certified_prime (a:=3) (f:=[(2, 7), (2081, 1)]) (.cons p2 (.cons p2081 .nil)) (by decide +kernel)
private theorem p3196429 : Nat.Prime 3196429 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (266369, 1)]) (.cons p2 (.cons p3 (.cons p266369 .nil))) (by decide +kernel)
private theorem p1054821571 : Nat.Prime 1054821571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (3196429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3196429 .nil))))) (by decide +kernel)
private theorem row8118 : Covered 8118 8119 :=
  one (certified_pair (j:=8118) (d:=1089) p1054819393 p1054821571 (by decide +kernel))
private theorem p185819 : Nat.Prime 185819 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (1753, 1)]) (.cons p2 (.cons p53 (.cons p1753 .nil))) (by decide +kernel)
private theorem p1055080283 : Nat.Prime 1055080283 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (167, 1), (185819, 1)]) (.cons p2 (.cons p17 (.cons p167 (.cons p185819 .nil)))) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p1055080361 : Nat.Prime 1055080361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (4733, 1), (5573, 1)]) (.cons p2 (.cons p5 (.cons p4733 (.cons p5573 .nil)))) (by decide +kernel)
private theorem row8119 : Covered 8119 8120 :=
  one (certified_pair (j:=8119) (d:=39) p1055080283 p1055080361 (by decide +kernel))
private theorem p3297937 : Nat.Prime 3297937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (127, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p541 .nil)))) (by decide +kernel)
private theorem p52766993 : Nat.Prime 52766993 :=
  certified_prime (a:=3) (f:=[(2, 4), (3297937, 1)]) (.cons p2 (.cons p3297937 .nil)) (by decide +kernel)
private theorem p1055339861 : Nat.Prime 1055339861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (52766993, 1)]) (.cons p2 (.cons p5 (.cons p52766993 .nil))) (by decide +kernel)
private theorem p6389 : Nat.Prime 6389 :=
  certified_prime (a:=2) (f:=[(2, 2), (1597, 1)]) (.cons p2 (.cons p1597 .nil)) (by decide +kernel)
private theorem p191671 : Nat.Prime 191671 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (5, 1), (6389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6389 .nil)))) (by decide +kernel)
private theorem p1055340527 : Nat.Prime 1055340527 :=
  certified_prime (a:=5) (f:=[(2, 1), (2753, 1), (191671, 1)]) (.cons p2 (.cons p2753 (.cons p191671 .nil))) (by decide +kernel)
private theorem row8120 : Covered 8120 8121 :=
  one (certified_pair (j:=8120) (d:=333) p1055339861 p1055340527 (by decide +kernel))
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p7333 : Nat.Prime 7333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1055600017 : Nat.Prime 1055600017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2999, 1), (7333, 1)]) (.cons p2 (.cons p3 (.cons p2999 (.cons p7333 .nil)))) (by decide +kernel)
private theorem p27481 : Nat.Prime 27481 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p175933363 : Nat.Prime 175933363 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (97, 1), (27481, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 (.cons p27481 .nil))))) (by decide +kernel)
private theorem p1055600179 : Nat.Prime 1055600179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (175933363, 1)]) (.cons p2 (.cons p3 (.cons p175933363 .nil))) (by decide +kernel)
private theorem row8121 : Covered 8121 8122 :=
  one (certified_pair (j:=8121) (d:=81) p1055600017 p1055600179 (by decide +kernel))
private theorem p89057 : Nat.Prime 89057 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 2), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p6946447 : Nat.Prime 6946447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (89057, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p89057 .nil)))) (by decide +kernel)
private theorem p527929973 : Nat.Prime 527929973 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (6946447, 1)]) (.cons p2 (.cons p19 (.cons p6946447 .nil))) (by decide +kernel)
private theorem p1055859947 : Nat.Prime 1055859947 :=
  certified_prime (a:=2) (f:=[(2, 1), (527929973, 1)]) (.cons p2 (.cons p527929973 .nil)) (by decide +kernel)
private theorem p101917 : Nat.Prime 101917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (19, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p149 .nil)))) (by decide +kernel)
private theorem p1055860121 : Nat.Prime 1055860121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (37, 1), (101917, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p101917 .nil))))) (by decide +kernel)
private theorem row8122 : Covered 8122 8123 :=
  one (certified_pair (j:=8122) (d:=87) p1055859947 p1055860121 (by decide +kernel))
private theorem p1400689 : Nat.Prime 1400689 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (71, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p137 .nil)))) (by decide +kernel)
private theorem p1056119507 : Nat.Prime 1056119507 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (1400689, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p1400689 .nil)))) (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p66007531 : Nat.Prime 66007531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (97, 1), (7561, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p7561 .nil))))) (by decide +kernel)
private theorem p1056120497 : Nat.Prime 1056120497 :=
  certified_prime (a:=3) (f:=[(2, 4), (66007531, 1)]) (.cons p2 (.cons p66007531 .nil)) (by decide +kernel)
private theorem row8123 : Covered 8123 8124 :=
  one (certified_pair (j:=8123) (d:=495) p1056119507 p1056120497 (by decide +kernel))
private theorem p4514443 : Nat.Prime 4514443 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (139, 1), (5413, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p5413 .nil)))) (by decide +kernel)
private theorem p1056379663 : Nat.Prime 1056379663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (4514443, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4514443 .nil)))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p1056380341 : Nat.Prime 1056380341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (23, 1), (37, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 (.cons p37 (.cons p1217 .nil))))))) (by decide +kernel)
private theorem row8124 : Covered 8124 8125 :=
  one (certified_pair (j:=8124) (d:=339) p1056379663 p1056380341 (by decide +kernel))
private theorem p21341 : Nat.Prime 21341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p256093 : Nat.Prime 256093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (21341, 1)]) (.cons p2 (.cons p3 (.cons p21341 .nil))) (by decide +kernel)
private theorem p1056639719 : Nat.Prime 1056639719 :=
  certified_prime (a:=7) (f:=[(2, 1), (2063, 1), (256093, 1)]) (.cons p2 (.cons p2063 (.cons p256093 .nil))) (by decide +kernel)
private theorem p12517 : Nat.Prime 12517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p200273 : Nat.Prime 200273 :=
  certified_prime (a:=3) (f:=[(2, 4), (12517, 1)]) (.cons p2 (.cons p12517 .nil)) (by decide +kernel)
private theorem p1056640349 : Nat.Prime 1056640349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1319, 1), (200273, 1)]) (.cons p2 (.cons p1319 (.cons p200273 .nil))) (by decide +kernel)
private theorem row8125 : Covered 8125 8126 :=
  one (certified_pair (j:=8125) (d:=315) p1056639719 p1056640349 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p50989 : Nat.Prime 50989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p607 .nil)))) (by decide +kernel)
private theorem p1056899993 : Nat.Prime 1056899993 :=
  certified_prime (a:=3) (f:=[(2, 3), (2591, 1), (50989, 1)]) (.cons p2 (.cons p2591 (.cons p50989 .nil))) (by decide +kernel)
private theorem p32693 : Nat.Prime 32693 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (743, 1)]) (.cons p2 (.cons p11 (.cons p743 .nil))) (by decide +kernel)
private theorem p1176949 : Nat.Prime 1176949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (32693, 1)]) (.cons p2 (.cons p3 (.cons p32693 .nil))) (by decide +kernel)
private theorem p1056900203 : Nat.Prime 1056900203 :=
  certified_prime (a:=2) (f:=[(2, 1), (449, 1), (1176949, 1)]) (.cons p2 (.cons p449 (.cons p1176949 .nil))) (by decide +kernel)
private theorem row8126 : Covered 8126 8127 :=
  one (certified_pair (j:=8126) (d:=105) p1056899993 p1056900203 (by decide +kernel))
private theorem p1057160161 : Nat.Prime 1057160161 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 4), (5, 1), (7, 1), (43, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p271 .nil)))))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p34759 : Nat.Prime 34759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (1931, 1)]) (.cons p2 (.cons p3 (.cons p1931 .nil))) (by decide +kernel)
private theorem p1057160227 : Nat.Prime 1057160227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (137, 1), (34759, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p137 (.cons p34759 .nil))))) (by decide +kernel)
private theorem row8127 : Covered 8127 8128 :=
  one (certified_pair (j:=8127) (d:=33) p1057160161 p1057160227 (by decide +kernel))
private theorem p26227 : Nat.Prime 26227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1057420187 : Nat.Prime 1057420187 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1061, 1), (26227, 1)]) (.cons p2 (.cons p19 (.cons p1061 (.cons p26227 .nil)))) (by decide +kernel)
private theorem p22483 : Nat.Prime 22483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1249, 1)]) (.cons p2 (.cons p3 (.cons p1249 .nil))) (by decide +kernel)
private theorem p1057420457 : Nat.Prime 1057420457 :=
  certified_prime (a:=3) (f:=[(2, 3), (5879, 1), (22483, 1)]) (.cons p2 (.cons p5879 (.cons p22483 .nil))) (by decide +kernel)
private theorem row8128 : Covered 8128 8129 :=
  one (certified_pair (j:=8128) (d:=135) p1057420187 p1057420457 (by decide +kernel))
private theorem p23981 : Nat.Prime 23981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p47963 : Nat.Prime 47963 :=
  certified_prime (a:=2) (f:=[(2, 1), (23981, 1)]) (.cons p2 (.cons p23981 .nil)) (by decide +kernel)
private theorem p1057680077 : Nat.Prime 1057680077 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (149, 1), (47963, 1)]) (.cons p2 (.cons p37 (.cons p149 (.cons p47963 .nil)))) (by decide +kernel)
private theorem p75527 : Nat.Prime 75527 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (3433, 1)]) (.cons p2 (.cons p11 (.cons p3433 .nil))) (by decide +kernel)
private theorem p1359487 : Nat.Prime 1359487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (75527, 1)]) (.cons p2 (.cons p3 (.cons p75527 .nil))) (by decide +kernel)
private theorem p1057680887 : Nat.Prime 1057680887 :=
  certified_prime (a:=5) (f:=[(2, 1), (389, 1), (1359487, 1)]) (.cons p2 (.cons p389 (.cons p1359487 .nil))) (by decide +kernel)
private theorem row8129 : Covered 8129 8130 :=
  one (certified_pair (j:=8129) (d:=405) p1057680077 p1057680887 (by decide +kernel))
private theorem p1057940479 : Nat.Prime 1057940479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 2), (179, 1), (6701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p179 (.cons p6701 .nil))))) (by decide +kernel)
private theorem p2050273 : Nat.Prime 2050273 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 4), (7, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 .nil)))) (by decide +kernel)
private theorem p1057940869 : Nat.Prime 1057940869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (2050273, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2050273 .nil)))) (by decide +kernel)
private theorem row8130 : Covered 8130 8131 :=
  one (certified_pair (j:=8130) (d:=195) p1057940479 p1057940869 (by decide +kernel))
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p296083 : Nat.Prime 296083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5483, 1)]) (.cons p2 (.cons p3 (.cons p5483 .nil))) (by decide +kernel)
private theorem p1058200643 : Nat.Prime 1058200643 :=
  certified_prime (a:=2) (f:=[(2, 1), (1787, 1), (296083, 1)]) (.cons p2 (.cons p1787 (.cons p296083 .nil))) (by decide +kernel)
private theorem p120689 : Nat.Prime 120689 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (397, 1)]) (.cons p2 (.cons p19 (.cons p397 .nil))) (by decide +kernel)
private theorem p1058201153 : Nat.Prime 1058201153 :=
  certified_prime (a:=3) (f:=[(2, 6), (137, 1), (120689, 1)]) (.cons p2 (.cons p137 (.cons p120689 .nil))) (by decide +kernel)
private theorem row8131 : Covered 8131 8132 :=
  one (certified_pair (j:=8131) (d:=255) p1058200643 p1058201153 (by decide +kernel))
private theorem p98443 : Nat.Prime 98443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (1823, 1)]) (.cons p2 (.cons p3 (.cons p1823 .nil))) (by decide +kernel)
private theorem p590659 : Nat.Prime 590659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (98443, 1)]) (.cons p2 (.cons p3 (.cons p98443 .nil))) (by decide +kernel)
private theorem p1058460929 : Nat.Prime 1058460929 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (590659, 1)]) (.cons p2 (.cons p7 (.cons p590659 .nil))) (by decide +kernel)
private theorem p1058461379 : Nat.Prime 1058461379 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (17, 1), (151, 1), (15859, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p151 (.cons p15859 .nil))))) (by decide +kernel)
private theorem row8132 : Covered 8132 8133 :=
  one (certified_pair (j:=8132) (d:=225) p1058460929 p1058461379 (by decide +kernel))
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p1058721373 : Nat.Prime 1058721373 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (23, 1), (433, 1), (2953, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p433 (.cons p2953 .nil))))) (by decide +kernel)
private theorem p19927 : Nat.Prime 19927 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p1058721511 : Nat.Prime 1058721511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (23, 1), (19927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p19927 .nil))))))) (by decide +kernel)
private theorem row8133 : Covered 8133 8134 :=
  one (certified_pair (j:=8133) (d:=69) p1058721373 p1058721511 (by decide +kernel))
private theorem p778663 : Nat.Prime 778663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p239 .nil)))) (by decide +kernel)
private theorem p1058981681 : Nat.Prime 1058981681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (778663, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p778663 .nil)))) (by decide +kernel)
private theorem p218527 : Nat.Prime 218527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p1058981843 : Nat.Prime 1058981843 :=
  certified_prime (a:=2) (f:=[(2, 1), (2423, 1), (218527, 1)]) (.cons p2 (.cons p2423 (.cons p218527 .nil))) (by decide +kernel)
private theorem row8134 : Covered 8134 8135 :=
  one (certified_pair (j:=8134) (d:=81) p1058981681 p1058981843 (by decide +kernel))
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1059241991 : Nat.Prime 1059241991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (4261, 1), (24859, 1)]) (.cons p2 (.cons p5 (.cons p4261 (.cons p24859 .nil)))) (by decide +kernel)
private theorem p7043 : Nat.Prime 7043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p503 .nil))) (by decide +kernel)
private theorem p14087 : Nat.Prime 14087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7043, 1)]) (.cons p2 (.cons p7043 .nil)) (by decide +kernel)
private theorem p84523 : Nat.Prime 84523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (14087, 1)]) (.cons p2 (.cons p3 (.cons p14087 .nil))) (by decide +kernel)
private theorem p1059242237 : Nat.Prime 1059242237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (241, 1), (84523, 1)]) (.cons p2 (.cons p13 (.cons p241 (.cons p84523 .nil)))) (by decide +kernel)
private theorem row8135 : Covered 8135 8136 :=
  one (certified_pair (j:=8135) (d:=123) p1059241991 p1059242237 (by decide +kernel))
private theorem p5518241 : Nat.Prime 5518241 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (13, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p379 .nil))))) (by decide +kernel)
private theorem p1059502273 : Nat.Prime 1059502273 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (5518241, 1)]) (.cons p2 (.cons p3 (.cons p5518241 .nil))) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p398609 : Nat.Prime 398609 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (3559, 1)]) (.cons p2 (.cons p7 (.cons p3559 .nil))) (by decide +kernel)
private theorem p1059502723 : Nat.Prime 1059502723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1), (398609, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p398609 .nil)))) (by decide +kernel)
private theorem row8136 : Covered 8136 8137 :=
  one (certified_pair (j:=8136) (d:=225) p1059502273 p1059502723 (by decide +kernel))
private theorem p45289 : Nat.Prime 45289 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p105976261 : Nat.Prime 105976261 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (45289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p45289 .nil))))) (by decide +kernel)
private theorem p1059762611 : Nat.Prime 1059762611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (105976261, 1)]) (.cons p2 (.cons p5 (.cons p105976261 .nil))) (by decide +kernel)
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p1059763217 : Nat.Prime 1059763217 :=
  certified_prime (a:=3) (f:=[(2, 4), (4567, 1), (14503, 1)]) (.cons p2 (.cons p4567 (.cons p14503 .nil))) (by decide +kernel)
private theorem row8137 : Covered 8137 8138 :=
  one (certified_pair (j:=8137) (d:=303) p1059762611 p1059763217 (by decide +kernel))
private theorem p20959 : Nat.Prime 20959 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p499 .nil)))) (by decide +kernel)
private theorem p1215623 : Nat.Prime 1215623 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (20959, 1)]) (.cons p2 (.cons p29 (.cons p20959 .nil))) (by decide +kernel)
private theorem p1060023257 : Nat.Prime 1060023257 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (1215623, 1)]) (.cons p2 (.cons p109 (.cons p1215623 .nil))) (by decide +kernel)
private theorem p548099 : Nat.Prime 548099 :=
  certified_prime (a:=2) (f:=[(2, 1), (179, 1), (1531, 1)]) (.cons p2 (.cons p179 (.cons p1531 .nil))) (by decide +kernel)
private theorem p1060023467 : Nat.Prime 1060023467 :=
  certified_prime (a:=2) (f:=[(2, 1), (967, 1), (548099, 1)]) (.cons p2 (.cons p967 (.cons p548099 .nil))) (by decide +kernel)
private theorem row8138 : Covered 8138 8139 :=
  one (certified_pair (j:=8138) (d:=105) p1060023257 p1060023467 (by decide +kernel))
private theorem p7187 : Nat.Prime 7187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3593, 1)]) (.cons p2 (.cons p3593 .nil)) (by decide +kernel)
private theorem p1060283737 : Nat.Prime 1060283737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (683, 1), (7187, 1)]) (.cons p2 (.cons p3 (.cons p683 (.cons p7187 .nil)))) (by decide +kernel)
private theorem p42923 : Nat.Prime 42923 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1951, 1)]) (.cons p2 (.cons p11 (.cons p1951 .nil))) (by decide +kernel)
private theorem p1060283947 : Nat.Prime 1060283947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (179, 1), (42923, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p179 (.cons p42923 .nil))))) (by decide +kernel)
private theorem row8139 : Covered 8139 8140 :=
  one (certified_pair (j:=8139) (d:=105) p1060283737 p1060283947 (by decide +kernel))
private theorem p1477081 : Nat.Prime 1477081 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p373 .nil))))) (by decide +kernel)
private theorem p1060544159 : Nat.Prime 1060544159 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1), (1477081, 1)]) (.cons p2 (.cons p359 (.cons p1477081 .nil))) (by decide +kernel)
private theorem p420851 : Nat.Prime 420851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (19, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p443 .nil)))) (by decide +kernel)
private theorem p37876591 : Nat.Prime 37876591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (420851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p420851 .nil)))) (by decide +kernel)
private theorem p1060544549 : Nat.Prime 1060544549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37876591, 1)]) (.cons p2 (.cons p7 (.cons p37876591 .nil))) (by decide +kernel)
private theorem row8140 : Covered 8140 8141 :=
  one (certified_pair (j:=8140) (d:=195) p1060544159 p1060544549 (by decide +kernel))
private theorem p15527 : Nat.Prime 15527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1109, 1)]) (.cons p2 (.cons p7 (.cons p1109 .nil))) (by decide +kernel)
private theorem p18942941 : Nat.Prime 18942941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (15527, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p15527 .nil)))) (by decide +kernel)
private theorem p1060804697 : Nat.Prime 1060804697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (18942941, 1)]) (.cons p2 (.cons p7 (.cons p18942941 .nil))) (by decide +kernel)
private theorem p6167471 : Nat.Prime 6167471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (677, 1), (911, 1)]) (.cons p2 (.cons p5 (.cons p677 (.cons p911 .nil)))) (by decide +kernel)
private theorem p12334943 : Nat.Prime 12334943 :=
  certified_prime (a:=5) (f:=[(2, 1), (6167471, 1)]) (.cons p2 (.cons p6167471 .nil)) (by decide +kernel)
private theorem p1060805099 : Nat.Prime 1060805099 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (12334943, 1)]) (.cons p2 (.cons p43 (.cons p12334943 .nil))) (by decide +kernel)
private theorem row8141 : Covered 8141 8142 :=
  one (certified_pair (j:=8141) (d:=201) p1060804697 p1060805099 (by decide +kernel))
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p1061065429 : Nat.Prime 1061065429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (37, 1), (409, 1), (5843, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p409 (.cons p5843 .nil))))) (by decide +kernel)
private theorem p176844253 : Nat.Prime 176844253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (53, 1), (73, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p73 (.cons p293 .nil)))))) (by decide +kernel)
private theorem p1061065519 : Nat.Prime 1061065519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (176844253, 1)]) (.cons p2 (.cons p3 (.cons p176844253 .nil))) (by decide +kernel)
private theorem row8142 : Covered 8142 8143 :=
  one (certified_pair (j:=8142) (d:=45) p1061065429 p1061065519 (by decide +kernel))
private theorem p33166433 : Nat.Prime 33166433 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (61, 1), (1307, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p1307 .nil)))) (by decide +kernel)
private theorem p1061325857 : Nat.Prime 1061325857 :=
  certified_prime (a:=3) (f:=[(2, 5), (33166433, 1)]) (.cons p2 (.cons p33166433 .nil)) (by decide +kernel)
private theorem p85453 : Nat.Prime 85453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7121, 1)]) (.cons p2 (.cons p3 (.cons p7121 .nil))) (by decide +kernel)
private theorem p23072311 : Nat.Prime 23072311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (85453, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p85453 .nil)))) (by decide +kernel)
private theorem p1061326307 : Nat.Prime 1061326307 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (23072311, 1)]) (.cons p2 (.cons p23 (.cons p23072311 .nil))) (by decide +kernel)
private theorem row8143 : Covered 8143 8144 :=
  one (certified_pair (j:=8143) (d:=225) p1061325857 p1061326307 (by decide +kernel))
private theorem p23747 : Nat.Prime 23747 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (383, 1)]) (.cons p2 (.cons p31 (.cons p383 .nil))) (by decide +kernel)
private theorem p4179473 : Nat.Prime 4179473 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23747, 1)]) (.cons p2 (.cons p11 (.cons p23747 .nil))) (by decide +kernel)
private theorem p1061586143 : Nat.Prime 1061586143 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (4179473, 1)]) (.cons p2 (.cons p127 (.cons p4179473 .nil))) (by decide +kernel)
private theorem p55291 : Nat.Prime 55291 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p97 .nil))))) (by decide +kernel)
private theorem p10615873 : Nat.Prime 10615873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (55291, 1)]) (.cons p2 (.cons p3 (.cons p55291 .nil))) (by decide +kernel)
private theorem p1061587301 : Nat.Prime 1061587301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (10615873, 1)]) (.cons p2 (.cons p5 (.cons p10615873 .nil))) (by decide +kernel)
private theorem row8144 : Covered 8144 8145 :=
  one (certified_pair (j:=8144) (d:=579) p1061586143 p1061587301 (by decide +kernel))
private theorem p9337 : Nat.Prime 9337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p389 .nil))) (by decide +kernel)
private theorem p168067 : Nat.Prime 168067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (9337, 1)]) (.cons p2 (.cons p3 (.cons p9337 .nil))) (by decide +kernel)
private theorem p1061847307 : Nat.Prime 1061847307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (13, 1), (168067, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p168067 .nil)))) (by decide +kernel)
private theorem p81181 : Nat.Prime 81181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1061847481 : Nat.Prime 1061847481 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (109, 1), (81181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p81181 .nil))))) (by decide +kernel)
private theorem row8145 : Covered 8145 8146 :=
  one (certified_pair (j:=8145) (d:=87) p1061847307 p1061847481 (by decide +kernel))
private theorem p39989 : Nat.Prime 39989 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (769, 1)]) (.cons p2 (.cons p13 (.cons p769 .nil))) (by decide +kernel)
private theorem p531053921 : Nat.Prime 531053921 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (83, 1), (39989, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p39989 .nil)))) (by decide +kernel)
private theorem p1062107843 : Nat.Prime 1062107843 :=
  certified_prime (a:=2) (f:=[(2, 1), (531053921, 1)]) (.cons p2 (.cons p531053921 .nil)) (by decide +kernel)
private theorem p1062108353 : Nat.Prime 1062108353 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (239, 1), (3019, 1)]) (.cons p2 (.cons p23 (.cons p239 (.cons p3019 .nil)))) (by decide +kernel)
private theorem row8146 : Covered 8146 8147 :=
  one (certified_pair (j:=8146) (d:=255) p1062107843 p1062108353 (by decide +kernel))
private theorem p235663 : Nat.Prime 235663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p181 .nil))))) (by decide +kernel)
private theorem p75883487 : Nat.Prime 75883487 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (235663, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p235663 .nil)))) (by decide +kernel)
private theorem p1062368819 : Nat.Prime 1062368819 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (75883487, 1)]) (.cons p2 (.cons p7 (.cons p75883487 .nil))) (by decide +kernel)
private theorem p66398053 : Nat.Prime 66398053 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (29, 1), (97, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p97 (.cons p281 .nil)))))) (by decide +kernel)
private theorem p1062368849 : Nat.Prime 1062368849 :=
  certified_prime (a:=3) (f:=[(2, 4), (66398053, 1)]) (.cons p2 (.cons p66398053 .nil)) (by decide +kernel)
private theorem row8147 : Covered 8147 8148 :=
  one (certified_pair (j:=8147) (d:=15) p1062368819 p1062368849 (by decide +kernel))
private theorem p177104867 : Nat.Prime 177104867 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (457, 1), (5237, 1)]) (.cons p2 (.cons p37 (.cons p457 (.cons p5237 .nil)))) (by decide +kernel)
private theorem p1062629203 : Nat.Prime 1062629203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (177104867, 1)]) (.cons p2 (.cons p3 (.cons p177104867 .nil))) (by decide +kernel)
private theorem p11807 : Nat.Prime 11807 :=
  certified_prime (a:=5) (f:=[(2, 1), (5903, 1)]) (.cons p2 (.cons p5903 .nil)) (by decide +kernel)
private theorem p1062630001 : Nat.Prime 1062630001 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 4), (11807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11807 .nil)))) (by decide +kernel)
private theorem row8148 : Covered 8148 8149 :=
  one (certified_pair (j:=8148) (d:=399) p1062629203 p1062630001 (by decide +kernel))
private theorem p35677 : Nat.Prime 35677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (991, 1)]) (.cons p2 (.cons p3 (.cons p991 .nil))) (by decide +kernel)
private theorem p998957 : Nat.Prime 998957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (35677, 1)]) (.cons p2 (.cons p7 (.cons p35677 .nil))) (by decide +kernel)
private theorem p13985399 : Nat.Prime 13985399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (998957, 1)]) (.cons p2 (.cons p7 (.cons p998957 .nil))) (by decide +kernel)
private theorem p27970799 : Nat.Prime 27970799 :=
  certified_prime (a:=19) (f:=[(2, 1), (13985399, 1)]) (.cons p2 (.cons p13985399 .nil)) (by decide +kernel)
private theorem p1062890363 : Nat.Prime 1062890363 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (27970799, 1)]) (.cons p2 (.cons p19 (.cons p27970799 .nil))) (by decide +kernel)
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p1062890441 : Nat.Prime 1062890441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (5113, 1), (5197, 1)]) (.cons p2 (.cons p5 (.cons p5113 (.cons p5197 .nil)))) (by decide +kernel)
private theorem row8149 : Covered 8149 8150 :=
  one (certified_pair (j:=8149) (d:=39) p1062890363 p1062890441 (by decide +kernel))
private theorem p28151 : Nat.Prime 28151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (563, 1)]) (.cons p2 (.cons p5 (.cons p563 .nil))) (by decide +kernel)
private theorem p1063150667 : Nat.Prime 1063150667 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (821, 1), (28151, 1)]) (.cons p2 (.cons p23 (.cons p821 (.cons p28151 .nil)))) (by decide +kernel)
private theorem p13093 : Nat.Prime 13093 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p5315759 : Nat.Prime 5315759 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (13093, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p13093 .nil)))) (by decide +kernel)
private theorem p1063151801 : Nat.Prime 1063151801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (5315759, 1)]) (.cons p2 (.cons p5 (.cons p5315759 .nil))) (by decide +kernel)
private theorem row8150 : Covered 8150 8151 :=
  one (certified_pair (j:=8150) (d:=567) p1063150667 p1063151801 (by decide +kernel))
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p1063412029 : Nat.Prime 1063412029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (1999, 1), (2111, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1999 (.cons p2111 .nil))))) (by decide +kernel)
private theorem p145633 : Nat.Prime 145633 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1063412167 : Nat.Prime 1063412167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1217, 1), (145633, 1)]) (.cons p2 (.cons p3 (.cons p1217 (.cons p145633 .nil)))) (by decide +kernel)
private theorem row8151 : Covered 8151 8152 :=
  one (certified_pair (j:=8151) (d:=69) p1063412029 p1063412167 (by decide +kernel))
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p1063672889 : Nat.Prime 1063672889 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (191, 1), (8387, 1)]) (.cons p2 (.cons p83 (.cons p191 (.cons p8387 .nil)))) (by decide +kernel)
private theorem p15739 : Nat.Prime 15739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 .nil)))) (by decide +kernel)
private theorem p33791 : Nat.Prime 33791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1063673099 : Nat.Prime 1063673099 :=
  certified_prime (a:=2) (f:=[(2, 1), (15739, 1), (33791, 1)]) (.cons p2 (.cons p15739 (.cons p33791 .nil))) (by decide +kernel)
private theorem row8152 : Covered 8152 8153 :=
  one (certified_pair (j:=8152) (d:=105) p1063672889 p1063673099 (by decide +kernel))
private theorem p12757 : Nat.Prime 12757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p106393381 : Nat.Prime 106393381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (139, 1), (12757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p12757 .nil))))) (by decide +kernel)
private theorem p1063933811 : Nat.Prime 1063933811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (106393381, 1)]) (.cons p2 (.cons p5 (.cons p106393381 .nil))) (by decide +kernel)
private theorem p499969 : Nat.Prime 499969 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1063934033 : Nat.Prime 1063934033 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (19, 1), (499969, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p499969 .nil)))) (by decide +kernel)
private theorem row8153 : Covered 8153 8154 :=
  one (certified_pair (j:=8153) (d:=111) p1063933811 p1063934033 (by decide +kernel))
private theorem p249811 : Nat.Prime 249811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p757 .nil))))) (by decide +kernel)
private theorem p1064194861 : Nat.Prime 1064194861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1), (249811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p249811 .nil))))) (by decide +kernel)
private theorem p1064194903 : Nat.Prime 1064194903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (67, 1), (113, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 (.cons p113 (.cons p137 .nil)))))) (by decide +kernel)
private theorem row8154 : Covered 8154 8155 :=
  one (certified_pair (j:=8154) (d:=21) p1064194861 p1064194903 (by decide +kernel))
private theorem p1064455811 : Nat.Prime 1064455811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (239, 1), (2131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p239 (.cons p2131 .nil)))))) (by decide +kernel)
private theorem p4158031 : Nat.Prime 4158031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (31, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p263 .nil)))))) (by decide +kernel)
private theorem p1064455937 : Nat.Prime 1064455937 :=
  certified_prime (a:=3) (f:=[(2, 8), (4158031, 1)]) (.cons p2 (.cons p4158031 .nil)) (by decide +kernel)
private theorem row8155 : Covered 8155 8156 :=
  one (certified_pair (j:=8155) (d:=63) p1064455811 p1064455937 (by decide +kernel))
private theorem p707923 : Nat.Prime 707923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (67, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p587 .nil)))) (by decide +kernel)
private theorem p1064716193 : Nat.Prime 1064716193 :=
  certified_prime (a:=3) (f:=[(2, 5), (47, 1), (707923, 1)]) (.cons p2 (.cons p47 (.cons p707923 .nil))) (by decide +kernel)
private theorem p1064717603 : Nat.Prime 1064717603 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (41, 1), (47, 1), (79, 1), (269, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p47 (.cons p79 (.cons p269 .nil)))))) (by decide +kernel)
private theorem row8156 : Covered 8156 8157 :=
  one (certified_pair (j:=8156) (d:=705) p1064716193 p1064717603 (by decide +kernel))
private theorem p16136023 : Nat.Prime 16136023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (163, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 (.cons p2357 .nil))))) (by decide +kernel)
private theorem p1064977519 : Nat.Prime 1064977519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (16136023, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p16136023 .nil)))) (by decide +kernel)
private theorem p95737 : Nat.Prime 95737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3989, 1)]) (.cons p2 (.cons p3 (.cons p3989 .nil))) (by decide +kernel)
private theorem p1064978389 : Nat.Prime 1064978389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (103, 1), (95737, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p95737 .nil)))) (by decide +kernel)
private theorem row8157 : Covered 8157 8158 :=
  one (certified_pair (j:=8157) (d:=435) p1064977519 p1064978389 (by decide +kernel))
private theorem p13315483 : Nat.Prime 13315483 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (23, 1), (71, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 (.cons p151 .nil))))) (by decide +kernel)
private theorem p53261933 : Nat.Prime 53261933 :=
  certified_prime (a:=2) (f:=[(2, 2), (13315483, 1)]) (.cons p2 (.cons p13315483 .nil)) (by decide +kernel)
private theorem p1065238661 : Nat.Prime 1065238661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53261933, 1)]) (.cons p2 (.cons p5 (.cons p53261933 .nil))) (by decide +kernel)
private theorem p330409 : Nat.Prime 330409 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 2), (13, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p353 .nil)))) (by decide +kernel)
private theorem p1321637 : Nat.Prime 1321637 :=
  certified_prime (a:=2) (f:=[(2, 2), (330409, 1)]) (.cons p2 (.cons p330409 .nil)) (by decide +kernel)
private theorem p1065239423 : Nat.Prime 1065239423 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (31, 1), (1321637, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p1321637 .nil)))) (by decide +kernel)
private theorem row8158 : Covered 8158 8159 :=
  one (certified_pair (j:=8158) (d:=381) p1065238661 p1065239423 (by decide +kernel))
private theorem p37781 : Nat.Prime 37781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1889, 1)]) (.cons p2 (.cons p5 (.cons p1889 .nil))) (by decide +kernel)
private theorem p1065499763 : Nat.Prime 1065499763 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (239, 1), (37781, 1)]) (.cons p2 (.cons p59 (.cons p239 (.cons p37781 .nil)))) (by decide +kernel)
private theorem p13318757 : Nat.Prime 13318757 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (421, 1), (719, 1)]) (.cons p2 (.cons p11 (.cons p421 (.cons p719 .nil)))) (by decide +kernel)
private theorem p1065500561 : Nat.Prime 1065500561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (13318757, 1)]) (.cons p2 (.cons p5 (.cons p13318757 .nil))) (by decide +kernel)
private theorem row8159 : Covered 8159 8160 :=
  one (certified_pair (j:=8159) (d:=399) p1065499763 p1065500561 (by decide +kernel))
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p18959 : Nat.Prime 18959 :=
  certified_prime (a:=13) (f:=[(2, 1), (9479, 1)]) (.cons p2 (.cons p9479 .nil)) (by decide +kernel)
private theorem p1065761227 : Nat.Prime 1065761227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (347, 1), (18959, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p18959 .nil)))) (by decide +kernel)
private theorem p5209 : Nat.Prime 5209 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1065761401 : Nat.Prime 1065761401 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 2), (11, 1), (31, 1), (5209, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p5209 .nil)))))) (by decide +kernel)
private theorem row8160 : Covered 8160 8161 :=
  one (certified_pair (j:=8160) (d:=87) p1065761227 p1065761401 (by decide +kernel))
private theorem p180437 : Nat.Prime 180437 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (571, 1)]) (.cons p2 (.cons p79 (.cons p571 .nil))) (by decide +kernel)
private theorem p2526119 : Nat.Prime 2526119 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (180437, 1)]) (.cons p2 (.cons p7 (.cons p180437 .nil))) (by decide +kernel)
private theorem p1066022219 : Nat.Prime 1066022219 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (2526119, 1)]) (.cons p2 (.cons p211 (.cons p2526119 .nil))) (by decide +kernel)
private theorem p16453 : Nat.Prime 16453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p1066022777 : Nat.Prime 1066022777 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (89, 1), (16453, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p89 (.cons p16453 .nil))))) (by decide +kernel)
private theorem row8161 : Covered 8161 8162 :=
  one (certified_pair (j:=8161) (d:=279) p1066022219 p1066022777 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p43117 : Nat.Prime 43117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3593, 1)]) (.cons p2 (.cons p3 (.cons p3593 .nil))) (by decide +kernel)
private theorem p1066283411 : Nat.Prime 1066283411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2473, 1), (43117, 1)]) (.cons p2 (.cons p5 (.cons p2473 (.cons p43117 .nil)))) (by decide +kernel)
private theorem p92431 : Nat.Prime 92431 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p79 .nil))))) (by decide +kernel)
private theorem p1066284017 : Nat.Prime 1066284017 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (103, 1), (92431, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p92431 .nil)))) (by decide +kernel)
private theorem row8162 : Covered 8162 8163 :=
  one (certified_pair (j:=8162) (d:=303) p1066283411 p1066284017 (by decide +kernel))
private theorem p4443937 : Nat.Prime 4443937 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (7, 1), (17, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p389 .nil))))) (by decide +kernel)
private theorem p1066544881 : Nat.Prime 1066544881 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (4443937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4443937 .nil)))) (by decide +kernel)
private theorem p32839 : Nat.Prime 32839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p421 .nil)))) (by decide +kernel)
private theorem p1066545043 : Nat.Prime 1066545043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5413, 1), (32839, 1)]) (.cons p2 (.cons p3 (.cons p5413 (.cons p32839 .nil)))) (by decide +kernel)
private theorem row8163 : Covered 8163 8164 :=
  one (certified_pair (j:=8163) (d:=81) p1066544881 p1066545043 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2100011 : Nat.Prime 2100011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p4200023 : Nat.Prime 4200023 :=
  certified_prime (a:=5) (f:=[(2, 1), (2100011, 1)]) (.cons p2 (.cons p2100011 .nil)) (by decide +kernel)
private theorem p1066805843 : Nat.Prime 1066805843 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (4200023, 1)]) (.cons p2 (.cons p127 (.cons p4200023 .nil))) (by decide +kernel)
private theorem p30307 : Nat.Prime 30307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5051, 1)]) (.cons p2 (.cons p3 (.cons p5051 .nil))) (by decide +kernel)
private theorem p6667541 : Nat.Prime 6667541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (30307, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p30307 .nil)))) (by decide +kernel)
private theorem p13335083 : Nat.Prime 13335083 :=
  certified_prime (a:=2) (f:=[(2, 1), (6667541, 1)]) (.cons p2 (.cons p6667541 .nil)) (by decide +kernel)
private theorem p1066806641 : Nat.Prime 1066806641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13335083, 1)]) (.cons p2 (.cons p5 (.cons p13335083 .nil))) (by decide +kernel)
private theorem row8164 : Covered 8164 8165 :=
  one (certified_pair (j:=8164) (d:=399) p1066805843 p1066806641 (by decide +kernel))
private theorem p1067067077 : Nat.Prime 1067067077 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (691, 1), (2591, 1)]) (.cons p2 (.cons p149 (.cons p691 (.cons p2591 .nil)))) (by decide +kernel)
private theorem p9433 : Nat.Prime 9433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p150929 : Nat.Prime 150929 :=
  certified_prime (a:=3) (f:=[(2, 4), (9433, 1)]) (.cons p2 (.cons p9433 .nil)) (by decide +kernel)
private theorem p1067068031 : Nat.Prime 1067068031 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 1), (7, 1), (101, 1), (150929, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p101 (.cons p150929 .nil))))) (by decide +kernel)
private theorem row8165 : Covered 8165 8166 :=
  one (certified_pair (j:=8165) (d:=477) p1067067077 p1067068031 (by decide +kernel))
private theorem p1067328679 : Nat.Prime 1067328679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (13, 1), (2633, 1), (5197, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2633 (.cons p5197 .nil))))) (by decide +kernel)
private theorem p23929 : Nat.Prime 23929 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p997 .nil))) (by decide +kernel)
private theorem p1067329117 : Nat.Prime 1067329117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (59, 1), (23929, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p23929 .nil))))) (by decide +kernel)
private theorem row8166 : Covered 8166 8167 :=
  one (certified_pair (j:=8166) (d:=219) p1067328679 p1067329117 (by decide +kernel))
private theorem p6691 : Nat.Prime 6691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p223 .nil)))) (by decide +kernel)
private theorem p1067589197 : Nat.Prime 1067589197 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (353, 1), (6691, 1)]) (.cons p2 (.cons p113 (.cons p353 (.cons p6691 .nil)))) (by decide +kernel)
private theorem p3050261 : Nat.Prime 3050261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p349 .nil))))) (by decide +kernel)
private theorem p1067591351 : Nat.Prime 1067591351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (7, 1), (3050261, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3050261 .nil)))) (by decide +kernel)
private theorem row8167 : Covered 8167 8168 :=
  one (certified_pair (j:=8167) (d:=1077) p1067589197 p1067591351 (by decide +kernel))
private theorem p23214151 : Nat.Prime 23214151 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 2), (79, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p653 .nil))))) (by decide +kernel)
private theorem p1067850947 : Nat.Prime 1067850947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (23214151, 1)]) (.cons p2 (.cons p23 (.cons p23214151 .nil))) (by decide +kernel)
private theorem p8179 : Nat.Prime 8179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p490741 : Nat.Prime 490741 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 1), (5, 1), (8179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8179 .nil)))) (by decide +kernel)
private theorem p1067852417 : Nat.Prime 1067852417 :=
  certified_prime (a:=3) (f:=[(2, 7), (17, 1), (490741, 1)]) (.cons p2 (.cons p17 (.cons p490741 .nil))) (by decide +kernel)
private theorem row8168 : Covered 8168 8169 :=
  one (certified_pair (j:=8168) (d:=735) p1067850947 p1067852417 (by decide +kernel))
private theorem p6991 : Nat.Prime 6991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p233 .nil)))) (by decide +kernel)
private theorem p89009413 : Nat.Prime 89009413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1061, 1), (6991, 1)]) (.cons p2 (.cons p3 (.cons p1061 (.cons p6991 .nil)))) (by decide +kernel)
private theorem p1068112957 : Nat.Prime 1068112957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89009413, 1)]) (.cons p2 (.cons p3 (.cons p89009413 .nil))) (by decide +kernel)
private theorem p59339627 : Nat.Prime 59339627 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (613, 1), (1669, 1)]) (.cons p2 (.cons p29 (.cons p613 (.cons p1669 .nil)))) (by decide +kernel)
private theorem p1068113287 : Nat.Prime 1068113287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (59339627, 1)]) (.cons p2 (.cons p3 (.cons p59339627 .nil))) (by decide +kernel)
private theorem row8169 : Covered 8169 8170 :=
  one (certified_pair (j:=8169) (d:=165) p1068112957 p1068113287 (by decide +kernel))
private theorem p73681 : Nat.Prime 73681 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p307 .nil)))) (by decide +kernel)
private theorem p1068374501 : Nat.Prime 1068374501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (29, 1), (73681, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p73681 .nil)))) (by decide +kernel)
private theorem p11981 : Nat.Prime 11981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p599 .nil))) (by decide +kernel)
private theorem p215659 : Nat.Prime 215659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11981, 1)]) (.cons p2 (.cons p3 (.cons p11981 .nil))) (by decide +kernel)
private theorem p1068374687 : Nat.Prime 1068374687 :=
  certified_prime (a:=5) (f:=[(2, 1), (2477, 1), (215659, 1)]) (.cons p2 (.cons p2477 (.cons p215659 .nil))) (by decide +kernel)
private theorem row8170 : Covered 8170 8171 :=
  one (certified_pair (j:=8170) (d:=93) p1068374501 p1068374687 (by decide +kernel))
private theorem p9541393 : Nat.Prime 9541393 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (73, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p389 .nil))))) (by decide +kernel)
private theorem p38165573 : Nat.Prime 38165573 :=
  certified_prime (a:=2) (f:=[(2, 2), (9541393, 1)]) (.cons p2 (.cons p9541393 .nil)) (by decide +kernel)
private theorem p76331147 : Nat.Prime 76331147 :=
  certified_prime (a:=2) (f:=[(2, 1), (38165573, 1)]) (.cons p2 (.cons p38165573 .nil)) (by decide +kernel)
private theorem p1068636059 : Nat.Prime 1068636059 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (76331147, 1)]) (.cons p2 (.cons p7 (.cons p76331147 .nil))) (by decide +kernel)
private theorem p3258037 : Nat.Prime 3258037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (97, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p311 .nil)))) (by decide +kernel)
private theorem p1068636137 : Nat.Prime 1068636137 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (3258037, 1)]) (.cons p2 (.cons p41 (.cons p3258037 .nil))) (by decide +kernel)
private theorem row8171 : Covered 8171 8172 :=
  one (certified_pair (j:=8171) (d:=39) p1068636059 p1068636137 (by decide +kernel))
private theorem p218857 : Nat.Prime 218857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p829 .nil)))) (by decide +kernel)
private theorem p1068897589 : Nat.Prime 1068897589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (37, 1), (218857, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p218857 .nil))))) (by decide +kernel)
private theorem p12641 : Nat.Prime 12641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p1068897679 : Nat.Prime 1068897679 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (17, 1), (829, 1), (12641, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p829 (.cons p12641 .nil))))) (by decide +kernel)
private theorem row8172 : Covered 8172 8173 :=
  one (certified_pair (j:=8172) (d:=45) p1068897589 p1068897679 (by decide +kernel))
private theorem p10691591 : Nat.Prime 10691591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (31, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p31 (.cons p379 .nil)))))) (by decide +kernel)
private theorem p21383183 : Nat.Prime 21383183 :=
  certified_prime (a:=5) (f:=[(2, 1), (10691591, 1)]) (.cons p2 (.cons p10691591 .nil)) (by decide +kernel)
private theorem p1069159151 : Nat.Prime 1069159151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (21383183, 1)]) (.cons p2 (.cons p5 (.cons p21383183 .nil))) (by decide +kernel)
private theorem p172001 : Nat.Prime 172001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p1032007 : Nat.Prime 1032007 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (172001, 1)]) (.cons p2 (.cons p3 (.cons p172001 .nil))) (by decide +kernel)
private theorem p1069159253 : Nat.Prime 1069159253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (1032007, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p1032007 .nil)))) (by decide +kernel)
private theorem row8173 : Covered 8173 8174 :=
  one (certified_pair (j:=8173) (d:=51) p1069159151 p1069159253 (by decide +kernel))
private theorem p10912457 : Nat.Prime 10912457 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1), (3931, 1)]) (.cons p2 (.cons p347 (.cons p3931 .nil))) (by decide +kernel)
private theorem p1069420787 : Nat.Prime 1069420787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (10912457, 1)]) (.cons p2 (.cons p7 (.cons p10912457 .nil))) (by decide +kernel)
private theorem p76213 : Nat.Prime 76213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1069420817 : Nat.Prime 1069420817 :=
  certified_prime (a:=3) (f:=[(2, 4), (877, 1), (76213, 1)]) (.cons p2 (.cons p877 (.cons p76213 .nil))) (by decide +kernel)
private theorem row8174 : Covered 8174 8175 :=
  one (certified_pair (j:=8174) (d:=15) p1069420787 p1069420817 (by decide +kernel))
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6367157 : Nat.Prime 6367157 :=
  certified_prime (a:=2) (f:=[(2, 2), (349, 1), (4561, 1)]) (.cons p2 (.cons p349 (.cons p4561 .nil))) (by decide +kernel)
private theorem p89140199 : Nat.Prime 89140199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (6367157, 1)]) (.cons p2 (.cons p7 (.cons p6367157 .nil))) (by decide +kernel)
private theorem p1069682389 : Nat.Prime 1069682389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89140199, 1)]) (.cons p2 (.cons p3 (.cons p89140199 .nil))) (by decide +kernel)
private theorem p17417 : Nat.Prime 17417 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (311, 1)]) (.cons p2 (.cons p7 (.cons p311 .nil))) (by decide +kernel)
private theorem p178280413 : Nat.Prime 178280413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (853, 1), (17417, 1)]) (.cons p2 (.cons p3 (.cons p853 (.cons p17417 .nil)))) (by decide +kernel)
private theorem p1069682479 : Nat.Prime 1069682479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (178280413, 1)]) (.cons p2 (.cons p3 (.cons p178280413 .nil))) (by decide +kernel)
private theorem row8175 : Covered 8175 8176 :=
  one (certified_pair (j:=8175) (d:=45) p1069682389 p1069682479 (by decide +kernel))
private theorem p1069943933 : Nat.Prime 1069943933 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (857, 1), (2917, 1)]) (.cons p2 (.cons p107 (.cons p857 (.cons p2917 .nil)))) (by decide +kernel)
private theorem p534972131 : Nat.Prime 534972131 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (331, 1), (2099, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p331 (.cons p2099 .nil)))))) (by decide +kernel)
private theorem p1069944263 : Nat.Prime 1069944263 :=
  certified_prime (a:=5) (f:=[(2, 1), (534972131, 1)]) (.cons p2 (.cons p534972131 .nil)) (by decide +kernel)
private theorem row8176 : Covered 8176 8177 :=
  one (certified_pair (j:=8176) (d:=165) p1069943933 p1069944263 (by decide +kernel))
private theorem p16369 : Nat.Prime 16369 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1070205221 : Nat.Prime 1070205221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (467, 1), (16369, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p467 (.cons p16369 .nil))))) (by decide +kernel)
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p17261393 : Nat.Prime 17261393 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 2), (3733, 1)]) (.cons p2 (.cons p17 (.cons p3733 .nil))) (by decide +kernel)
private theorem p1070206367 : Nat.Prime 1070206367 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (17261393, 1)]) (.cons p2 (.cons p31 (.cons p17261393 .nil))) (by decide +kernel)
private theorem row8177 : Covered 8177 8178 :=
  one (certified_pair (j:=8177) (d:=573) p1070205221 p1070206367 (by decide +kernel))
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p35682239 : Nat.Prime 35682239 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (191, 1), (3221, 1)]) (.cons p2 (.cons p29 (.cons p191 (.cons p3221 .nil)))) (by decide +kernel)
private theorem p1070467171 : Nat.Prime 1070467171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (35682239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p35682239 .nil)))) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p66373 : Nat.Prime 66373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5531, 1)]) (.cons p2 (.cons p3 (.cons p5531 .nil))) (by decide +kernel)
private theorem p265493 : Nat.Prime 265493 :=
  certified_prime (a:=2) (f:=[(2, 2), (66373, 1)]) (.cons p2 (.cons p66373 .nil)) (by decide +kernel)
private theorem p11150707 : Nat.Prime 11150707 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (265493, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p265493 .nil)))) (by decide +kernel)
private theorem p1070467873 : Nat.Prime 1070467873 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11150707, 1)]) (.cons p2 (.cons p3 (.cons p11150707 .nil))) (by decide +kernel)
private theorem row8178 : Covered 8178 8179 :=
  one (certified_pair (j:=8178) (d:=351) p1070467171 p1070467873 (by decide +kernel))
private theorem p17269823 : Nat.Prime 17269823 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (641, 1), (709, 1)]) (.cons p2 (.cons p19 (.cons p641 (.cons p709 .nil)))) (by decide +kernel)
private theorem p1070729027 : Nat.Prime 1070729027 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (17269823, 1)]) (.cons p2 (.cons p31 (.cons p17269823 .nil))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p4243 : Nat.Prime 4243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1070729537 : Nat.Prime 1070729537 :=
  certified_prime (a:=3) (f:=[(2, 6), (3943, 1), (4243, 1)]) (.cons p2 (.cons p3943 (.cons p4243 .nil))) (by decide +kernel)
private theorem row8179 : Covered 8179 8180 :=
  one (certified_pair (j:=8179) (d:=255) p1070729027 p1070729537 (by decide +kernel))
private theorem p95881 : Nat.Prime 95881 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p47 .nil))))) (by decide +kernel)
private theorem p1070990771 : Nat.Prime 1070990771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1117, 1), (95881, 1)]) (.cons p2 (.cons p5 (.cons p1117 (.cons p95881 .nil)))) (by decide +kernel)
private theorem p735571 : Nat.Prime 735571 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p743 .nil))))) (by decide +kernel)
private theorem p1070991377 : Nat.Prime 1070991377 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (735571, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p735571 .nil)))) (by decide +kernel)
private theorem row8180 : Covered 8180 8181 :=
  one (certified_pair (j:=8180) (d:=303) p1070990771 p1070991377 (by decide +kernel))
private theorem p178542103 : Nat.Prime 178542103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1847, 1), (16111, 1)]) (.cons p2 (.cons p3 (.cons p1847 (.cons p16111 .nil)))) (by decide +kernel)
private theorem p1071252619 : Nat.Prime 1071252619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (178542103, 1)]) (.cons p2 (.cons p3 (.cons p178542103 .nil))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p28723 : Nat.Prime 28723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4787, 1)]) (.cons p2 (.cons p3 (.cons p4787 .nil))) (by decide +kernel)
private theorem p6376507 : Nat.Prime 6376507 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (37, 1), (28723, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p28723 .nil)))) (by decide +kernel)
private theorem p1071253177 : Nat.Prime 1071253177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (6376507, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6376507 .nil)))) (by decide +kernel)
private theorem row8181 : Covered 8181 8182 :=
  one (certified_pair (j:=8181) (d:=279) p1071252619 p1071253177 (by decide +kernel))
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p18223 : Nat.Prime 18223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p3037 .nil))) (by decide +kernel)
private theorem p546691 : Nat.Prime 546691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (18223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18223 .nil)))) (by decide +kernel)
private theorem p1071514361 : Nat.Prime 1071514361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (546691, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p546691 .nil)))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p114161 : Nat.Prime 114161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (1427, 1)]) (.cons p2 (.cons p5 (.cons p1427 .nil))) (by decide +kernel)
private theorem p1071515147 : Nat.Prime 1071515147 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 2), (114161, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p114161 .nil)))) (by decide +kernel)
private theorem row8182 : Covered 8182 8183 :=
  one (certified_pair (j:=8182) (d:=393) p1071514361 p1071515147 (by decide +kernel))
private theorem p1071776483 : Nat.Prime 1071776483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (137, 1), (353, 1), (1583, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p353 (.cons p1583 .nil))))) (by decide +kernel)
private theorem p13007 : Nat.Prime 13007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (929, 1)]) (.cons p2 (.cons p7 (.cons p929 .nil))) (by decide +kernel)
private theorem p1071776801 : Nat.Prime 1071776801 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (103, 1), (13007, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p13007 .nil)))) (by decide +kernel)
private theorem row8183 : Covered 8183 8184 :=
  one (certified_pair (j:=8183) (d:=159) p1071776483 p1071776801 (by decide +kernel))
private theorem p902389 : Nat.Prime 902389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p541 .nil)))) (by decide +kernel)
private theorem p1072038133 : Nat.Prime 1072038133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (902389, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p902389 .nil)))) (by decide +kernel)
private theorem p8287 : Nat.Prime 8287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p33149 : Nat.Prime 33149 :=
  certified_prime (a:=2) (f:=[(2, 2), (8287, 1)]) (.cons p2 (.cons p8287 .nil)) (by decide +kernel)
private theorem p3248603 : Nat.Prime 3248603 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (33149, 1)]) (.cons p2 (.cons p7 (.cons p33149 .nil))) (by decide +kernel)
private theorem p1072038991 : Nat.Prime 1072038991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (3248603, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3248603 .nil))))) (by decide +kernel)
private theorem row8184 : Covered 8184 8185 :=
  one (certified_pair (j:=8184) (d:=429) p1072038133 p1072038991 (by decide +kernel))
private theorem p157321 : Nat.Prime 157321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p7551409 : Nat.Prime 7551409 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (157321, 1)]) (.cons p2 (.cons p3 (.cons p157321 .nil))) (by decide +kernel)
private theorem p1072300079 : Nat.Prime 1072300079 :=
  certified_prime (a:=7) (f:=[(2, 1), (71, 1), (7551409, 1)]) (.cons p2 (.cons p71 (.cons p7551409 .nil))) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p1072300949 : Nat.Prime 1072300949 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (2539, 1), (5557, 1)]) (.cons p2 (.cons p19 (.cons p2539 (.cons p5557 .nil)))) (by decide +kernel)
private theorem row8185 : Covered 8185 8186 :=
  one (certified_pair (j:=8185) (d:=435) p1072300079 p1072300949 (by decide +kernel))
private theorem p536281019 : Nat.Prime 536281019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (23, 1), (128113, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p128113 .nil))))) (by decide +kernel)
private theorem p1072562039 : Nat.Prime 1072562039 :=
  certified_prime (a:=17) (f:=[(2, 1), (536281019, 1)]) (.cons p2 (.cons p536281019 .nil)) (by decide +kernel)
private theorem p1072562957 : Nat.Prime 1072562957 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (37, 1), (487, 1), (647, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p487 (.cons p647 .nil))))) (by decide +kernel)
private theorem row8186 : Covered 8186 8187 :=
  one (certified_pair (j:=8186) (d:=459) p1072562039 p1072562957 (by decide +kernel))
private theorem p32159 : Nat.Prime 32159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2297, 1)]) (.cons p2 (.cons p7 (.cons p2297 .nil))) (by decide +kernel)
private theorem p1072824241 : Nat.Prime 1072824241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (139, 1), (32159, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p32159 .nil))))) (by decide +kernel)
private theorem p1072824787 : Nat.Prime 1072824787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (613, 1), (8839, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p613 (.cons p8839 .nil))))) (by decide +kernel)
private theorem row8187 : Covered 8187 8188 :=
  one (certified_pair (j:=8187) (d:=273) p1072824241 p1072824787 (by decide +kernel))
private theorem p383519 : Nat.Prime 383519 :=
  certified_prime (a:=11) (f:=[(2, 1), (233, 1), (823, 1)]) (.cons p2 (.cons p233 (.cons p823 .nil))) (by decide +kernel)
private theorem p1073086163 : Nat.Prime 1073086163 :=
  certified_prime (a:=2) (f:=[(2, 1), (1399, 1), (383519, 1)]) (.cons p2 (.cons p1399 (.cons p383519 .nil))) (by decide +kernel)
private theorem p1073086961 : Nat.Prime 1073086961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (103, 1), (11839, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103 (.cons p11839 .nil))))) (by decide +kernel)
private theorem row8188 : Covered 8188 8189 :=
  one (certified_pair (j:=8188) (d:=399) p1073086163 p1073086961 (by decide +kernel))
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p1073348531 : Nat.Prime 1073348531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (83, 1), (373, 1), (3467, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p373 (.cons p3467 .nil))))) (by decide +kernel)
private theorem p26113 : Nat.Prime 26113 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1073348753 : Nat.Prime 1073348753 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (367, 1), (26113, 1)]) (.cons p2 (.cons p7 (.cons p367 (.cons p26113 .nil)))) (by decide +kernel)
private theorem row8189 : Covered 8189 8190 :=
  one (certified_pair (j:=8189) (d:=111) p1073348531 p1073348753 (by decide +kernel))
private theorem p108643 : Nat.Prime 108643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p953 .nil)))) (by decide +kernel)
private theorem p1073610127 : Nat.Prime 1073610127 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (61, 1), (108643, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p108643 .nil)))) (by decide +kernel)
private theorem p308509 : Nat.Prime 308509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (47, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p547 .nil)))) (by decide +kernel)
private theorem p17893523 : Nat.Prime 17893523 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (308509, 1)]) (.cons p2 (.cons p29 (.cons p308509 .nil))) (by decide +kernel)
private theorem p1073611381 : Nat.Prime 1073611381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (17893523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17893523 .nil)))) (by decide +kernel)
private theorem row8190 : Covered 8190 8191 :=
  one (certified_pair (j:=8190) (d:=627) p1073610127 p1073611381 (by decide +kernel))
private theorem p536936429 : Nat.Prime 536936429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (53, 1), (137, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p53 (.cons p137 (.cons p139 .nil)))))) (by decide +kernel)
private theorem p1073872859 : Nat.Prime 1073872859 :=
  certified_prime (a:=2) (f:=[(2, 1), (536936429, 1)]) (.cons p2 (.cons p536936429 .nil)) (by decide +kernel)
private theorem p13259 : Nat.Prime 13259 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (947, 1)]) (.cons p2 (.cons p7 (.cons p947 .nil))) (by decide +kernel)
private theorem p134234117 : Nat.Prime 134234117 :=
  certified_prime (a:=2) (f:=[(2, 2), (2531, 1), (13259, 1)]) (.cons p2 (.cons p2531 (.cons p13259 .nil))) (by decide +kernel)
private theorem p1073872937 : Nat.Prime 1073872937 :=
  certified_prime (a:=3) (f:=[(2, 3), (134234117, 1)]) (.cons p2 (.cons p134234117 .nil)) (by decide +kernel)
private theorem row8191 : Covered 8191 8192 :=
  one (certified_pair (j:=8191) (d:=39) p1073872859 p1073872937 (by decide +kernel))

theorem block7680 : Covered 7680 8192 :=
  (join (join (join (join (join (join (join (join (join row7680 row7681) (join row7682 row7683)) (join (join row7684 row7685) (join row7686 row7687))) (join (join (join row7688 row7689) (join row7690 row7691)) (join (join row7692 row7693) (join row7694 row7695)))) (join (join (join (join row7696 row7697) (join row7698 row7699)) (join (join row7700 row7701) (join row7702 row7703))) (join (join (join row7704 row7705) (join row7706 row7707)) (join (join row7708 row7709) (join row7710 row7711))))) (join (join (join (join (join row7712 row7713) (join row7714 row7715)) (join (join row7716 row7717) (join row7718 row7719))) (join (join (join row7720 row7721) (join row7722 row7723)) (join (join row7724 row7725) (join row7726 row7727)))) (join (join (join (join row7728 row7729) (join row7730 row7731)) (join (join row7732 row7733) (join row7734 row7735))) (join (join (join row7736 row7737) (join row7738 row7739)) (join (join row7740 row7741) (join row7742 row7743)))))) (join (join (join (join (join (join row7744 row7745) (join row7746 row7747)) (join (join row7748 row7749) (join row7750 row7751))) (join (join (join row7752 row7753) (join row7754 row7755)) (join (join row7756 row7757) (join row7758 row7759)))) (join (join (join (join row7760 row7761) (join row7762 row7763)) (join (join row7764 row7765) (join row7766 row7767))) (join (join (join row7768 row7769) (join row7770 row7771)) (join (join row7772 row7773) (join row7774 row7775))))) (join (join (join (join (join row7776 row7777) (join row7778 row7779)) (join (join row7780 row7781) (join row7782 row7783))) (join (join (join row7784 row7785) (join row7786 row7787)) (join (join row7788 row7789) (join row7790 row7791)))) (join (join (join (join row7792 row7793) (join row7794 row7795)) (join (join row7796 row7797) (join row7798 row7799))) (join (join (join row7800 row7801) (join row7802 row7803)) (join (join row7804 row7805) (join row7806 row7807))))))) (join (join (join (join (join (join (join row7808 row7809) (join row7810 row7811)) (join (join row7812 row7813) (join row7814 row7815))) (join (join (join row7816 row7817) (join row7818 row7819)) (join (join row7820 row7821) (join row7822 row7823)))) (join (join (join (join row7824 row7825) (join row7826 row7827)) (join (join row7828 row7829) (join row7830 row7831))) (join (join (join row7832 row7833) (join row7834 row7835)) (join (join row7836 row7837) (join row7838 row7839))))) (join (join (join (join (join row7840 row7841) (join row7842 row7843)) (join (join row7844 row7845) (join row7846 row7847))) (join (join (join row7848 row7849) (join row7850 row7851)) (join (join row7852 row7853) (join row7854 row7855)))) (join (join (join (join row7856 row7857) (join row7858 row7859)) (join (join row7860 row7861) (join row7862 row7863))) (join (join (join row7864 row7865) (join row7866 row7867)) (join (join row7868 row7869) (join row7870 row7871)))))) (join (join (join (join (join (join row7872 row7873) (join row7874 row7875)) (join (join row7876 row7877) (join row7878 row7879))) (join (join (join row7880 row7881) (join row7882 row7883)) (join (join row7884 row7885) (join row7886 row7887)))) (join (join (join (join row7888 row7889) (join row7890 row7891)) (join (join row7892 row7893) (join row7894 row7895))) (join (join (join row7896 row7897) (join row7898 row7899)) (join (join row7900 row7901) (join row7902 row7903))))) (join (join (join (join (join row7904 row7905) (join row7906 row7907)) (join (join row7908 row7909) (join row7910 row7911))) (join (join (join row7912 row7913) (join row7914 row7915)) (join (join row7916 row7917) (join row7918 row7919)))) (join (join (join (join row7920 row7921) (join row7922 row7923)) (join (join row7924 row7925) (join row7926 row7927))) (join (join (join row7928 row7929) (join row7930 row7931)) (join (join row7932 row7933) (join row7934 row7935)))))))) (join (join (join (join (join (join (join (join row7936 row7937) (join row7938 row7939)) (join (join row7940 row7941) (join row7942 row7943))) (join (join (join row7944 row7945) (join row7946 row7947)) (join (join row7948 row7949) (join row7950 row7951)))) (join (join (join (join row7952 row7953) (join row7954 row7955)) (join (join row7956 row7957) (join row7958 row7959))) (join (join (join row7960 row7961) (join row7962 row7963)) (join (join row7964 row7965) (join row7966 row7967))))) (join (join (join (join (join row7968 row7969) (join row7970 row7971)) (join (join row7972 row7973) (join row7974 row7975))) (join (join (join row7976 row7977) (join row7978 row7979)) (join (join row7980 row7981) (join row7982 row7983)))) (join (join (join (join row7984 row7985) (join row7986 row7987)) (join (join row7988 row7989) (join row7990 row7991))) (join (join (join row7992 row7993) (join row7994 row7995)) (join (join row7996 row7997) (join row7998 row7999)))))) (join (join (join (join (join (join row8000 row8001) (join row8002 row8003)) (join (join row8004 row8005) (join row8006 row8007))) (join (join (join row8008 row8009) (join row8010 row8011)) (join (join row8012 row8013) (join row8014 row8015)))) (join (join (join (join row8016 row8017) (join row8018 row8019)) (join (join row8020 row8021) (join row8022 row8023))) (join (join (join row8024 row8025) (join row8026 row8027)) (join (join row8028 row8029) (join row8030 row8031))))) (join (join (join (join (join row8032 row8033) (join row8034 row8035)) (join (join row8036 row8037) (join row8038 row8039))) (join (join (join row8040 row8041) (join row8042 row8043)) (join (join row8044 row8045) (join row8046 row8047)))) (join (join (join (join row8048 row8049) (join row8050 row8051)) (join (join row8052 row8053) (join row8054 row8055))) (join (join (join row8056 row8057) (join row8058 row8059)) (join (join row8060 row8061) (join row8062 row8063))))))) (join (join (join (join (join (join (join row8064 row8065) (join row8066 row8067)) (join (join row8068 row8069) (join row8070 row8071))) (join (join (join row8072 row8073) (join row8074 row8075)) (join (join row8076 row8077) (join row8078 row8079)))) (join (join (join (join row8080 row8081) (join row8082 row8083)) (join (join row8084 row8085) (join row8086 row8087))) (join (join (join row8088 row8089) (join row8090 row8091)) (join (join row8092 row8093) (join row8094 row8095))))) (join (join (join (join (join row8096 row8097) (join row8098 row8099)) (join (join row8100 row8101) (join row8102 row8103))) (join (join (join row8104 row8105) (join row8106 row8107)) (join (join row8108 row8109) (join row8110 row8111)))) (join (join (join (join row8112 row8113) (join row8114 row8115)) (join (join row8116 row8117) (join row8118 row8119))) (join (join (join row8120 row8121) (join row8122 row8123)) (join (join row8124 row8125) (join row8126 row8127)))))) (join (join (join (join (join (join row8128 row8129) (join row8130 row8131)) (join (join row8132 row8133) (join row8134 row8135))) (join (join (join row8136 row8137) (join row8138 row8139)) (join (join row8140 row8141) (join row8142 row8143)))) (join (join (join (join row8144 row8145) (join row8146 row8147)) (join (join row8148 row8149) (join row8150 row8151))) (join (join (join row8152 row8153) (join row8154 row8155)) (join (join row8156 row8157) (join row8158 row8159))))) (join (join (join (join (join row8160 row8161) (join row8162 row8163)) (join (join row8164 row8165) (join row8166 row8167))) (join (join (join row8168 row8169) (join row8170 row8171)) (join (join row8172 row8173) (join row8174 row8175)))) (join (join (join (join row8176 row8177) (join row8178 row8179)) (join (join row8180 row8181) (join row8182 row8183))) (join (join (join row8184 row8185) (join row8186 row8187)) (join (join row8188 row8189) (join row8190 row8191)))))))))

end Erdos470PrimePairs.Finite
