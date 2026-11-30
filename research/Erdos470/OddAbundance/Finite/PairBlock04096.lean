module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p268632047 : Nat.Prime 268632047 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (1297, 1), (3571, 1)]) (.cons p2 (.cons p29 (.cons p1297 (.cons p3571 .nil)))) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p169591 : Nat.Prime 169591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (5653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5653 .nil)))) (by decide +kernel)
private theorem p67158037 : Nat.Prime 67158037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (169591, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p169591 .nil)))) (by decide +kernel)
private theorem p268632149 : Nat.Prime 268632149 :=
  certified_prime (a:=2) (f:=[(2, 2), (67158037, 1)]) (.cons p2 (.cons p67158037 .nil)) (by decide +kernel)
private theorem row4096 : Covered 4096 4097 :=
  one (certified_pair (j:=4096) (d:=51) p268632047 p268632149 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p268763177 : Nat.Prime 268763177 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (727, 1), (4201, 1)]) (.cons p2 (.cons p11 (.cons p727 (.cons p4201 .nil)))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p45553 : Nat.Prime 45553 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p455531 : Nat.Prime 455531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (45553, 1)]) (.cons p2 (.cons p5 (.cons p45553 .nil))) (by decide +kernel)
private theorem p268763291 : Nat.Prime 268763291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (455531, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p455531 .nil)))) (by decide +kernel)
private theorem row4097 : Covered 4097 4098 :=
  one (certified_pair (j:=4097) (d:=57) p268763177 p268763291 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p23293 : Nat.Prime 23293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p268894393 : Nat.Prime 268894393 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (13, 1), (37, 1), (23293, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p23293 .nil))))) (by decide +kernel)
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p6719 : Nat.Prime 6719 :=
  certified_prime (a:=11) (f:=[(2, 1), (3359, 1)]) (.cons p2 (.cons p3359 .nil)) (by decide +kernel)
private theorem p8963147 : Nat.Prime 8963147 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (29, 1), (6719, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p6719 .nil)))) (by decide +kernel)
private theorem p268894411 : Nat.Prime 268894411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (8963147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8963147 .nil)))) (by decide +kernel)
private theorem row4098 : Covered 4098 4099 :=
  one (certified_pair (j:=4098) (d:=9) p268894393 p268894411 (by decide +kernel))
private theorem p20707 : Nat.Prime 20707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p33628169 : Nat.Prime 33628169 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (20707, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p20707 .nil)))) (by decide +kernel)
private theorem p269025353 : Nat.Prime 269025353 :=
  certified_prime (a:=3) (f:=[(2, 3), (33628169, 1)]) (.cons p2 (.cons p33628169 .nil)) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p316501 : Nat.Prime 316501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 .nil)))) (by decide +kernel)
private theorem p269025851 : Nat.Prime 269025851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (17, 1), (316501, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p316501 .nil)))) (by decide +kernel)
private theorem row4099 : Covered 4099 4100 :=
  one (certified_pair (j:=4099) (d:=249) p269025353 p269025851 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p35083 : Nat.Prime 35083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1949, 1)]) (.cons p2 (.cons p3 (.cons p1949 .nil))) (by decide +kernel)
private theorem p269156777 : Nat.Prime 269156777 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (137, 1), (35083, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p35083 .nil)))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p26915689 : Nat.Prime 26915689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (31, 2), (389, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p389 .nil)))) (by decide +kernel)
private theorem p269156891 : Nat.Prime 269156891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (26915689, 1)]) (.cons p2 (.cons p5 (.cons p26915689 .nil))) (by decide +kernel)
private theorem row4100 : Covered 4100 4101 :=
  one (certified_pair (j:=4100) (d:=57) p269156777 p269156891 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p269287819 : Nat.Prime 269287819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (181, 1), (10781, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p181 (.cons p10781 .nil))))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1602907 : Nat.Prime 1602907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (463, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p577 .nil)))) (by decide +kernel)
private theorem p269288377 : Nat.Prime 269288377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (1602907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1602907 .nil)))) (by decide +kernel)
private theorem row4101 : Covered 4101 4102 :=
  one (certified_pair (j:=4101) (d:=279) p269287819 p269288377 (by decide +kernel))
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p1161289 : Nat.Prime 1161289 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (127, 2)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p269419049 : Nat.Prime 269419049 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (1161289, 1)]) (.cons p2 (.cons p29 (.cons p1161289 .nil))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p269419739 : Nat.Prime 269419739 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (967, 1), (2843, 1)]) (.cons p2 (.cons p7 (.cons p967 (.cons p2843 .nil)))) (by decide +kernel)
private theorem row4102 : Covered 4102 4103 :=
  one (certified_pair (j:=4102) (d:=345) p269419049 p269419739 (by decide +kernel))
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p31907 : Nat.Prime 31907 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2105863 : Nat.Prime 2105863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (31907, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31907 .nil)))) (by decide +kernel)
private theorem p134775233 : Nat.Prime 134775233 :=
  certified_prime (a:=3) (f:=[(2, 6), (2105863, 1)]) (.cons p2 (.cons p2105863 .nil)) (by decide +kernel)
private theorem p269550467 : Nat.Prime 269550467 :=
  certified_prime (a:=2) (f:=[(2, 1), (134775233, 1)]) (.cons p2 (.cons p134775233 .nil)) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p19681 : Nat.Prime 19681 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p269550977 : Nat.Prime 269550977 :=
  certified_prime (a:=3) (f:=[(2, 7), (107, 1), (19681, 1)]) (.cons p2 (.cons p107 (.cons p19681 .nil))) (by decide +kernel)
private theorem row4103 : Covered 4103 4104 :=
  one (certified_pair (j:=4103) (d:=255) p269550467 p269550977 (by decide +kernel))
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p61403 : Nat.Prime 61403 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2791, 1)]) (.cons p2 (.cons p11 (.cons p2791 .nil))) (by decide +kernel)
private theorem p269681977 : Nat.Prime 269681977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (61, 1), (61403, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p61403 .nil)))) (by decide +kernel)
private theorem p2643943 : Nat.Prime 2643943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (17, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p269682187 : Nat.Prime 269682187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (2643943, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2643943 .nil)))) (by decide +kernel)
private theorem row4104 : Covered 4104 4105 :=
  one (certified_pair (j:=4104) (d:=105) p269681977 p269682187 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p13490669 : Nat.Prime 13490669 :=
  certified_prime (a:=2) (f:=[(2, 2), (953, 1), (3539, 1)]) (.cons p2 (.cons p953 (.cons p3539 .nil))) (by decide +kernel)
private theorem p269813381 : Nat.Prime 269813381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13490669, 1)]) (.cons p2 (.cons p5 (.cons p13490669 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p269813567 : Nat.Prime 269813567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 2), (53, 1), (641, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p53 (.cons p641 .nil))))) (by decide +kernel)
private theorem row4105 : Covered 4105 4106 :=
  one (certified_pair (j:=4105) (d:=93) p269813381 p269813567 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p201151 : Nat.Prime 201151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p269944643 : Nat.Prime 269944643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (61, 1), (201151, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p201151 .nil)))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4217893 : Nat.Prime 4217893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (149, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p337 .nil))))) (by decide +kernel)
private theorem p269945153 : Nat.Prime 269945153 :=
  certified_prime (a:=3) (f:=[(2, 6), (4217893, 1)]) (.cons p2 (.cons p4217893 .nil)) (by decide +kernel)
private theorem row4106 : Covered 4106 4107 :=
  one (certified_pair (j:=4106) (d:=255) p269944643 p269945153 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p45012673 : Nat.Prime 45012673 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 4), (19, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p457 .nil)))) (by decide +kernel)
private theorem p270076039 : Nat.Prime 270076039 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (45012673, 1)]) (.cons p2 (.cons p3 (.cons p45012673 .nil))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p270076669 : Nat.Prime 270076669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (431, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p431 (.cons p661 .nil))))) (by decide +kernel)
private theorem row4107 : Covered 4107 4108 :=
  one (certified_pair (j:=4107) (d:=315) p270076039 p270076669 (by decide +kernel))
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17321 : Nat.Prime 17321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p433 .nil))) (by decide +kernel)
private theorem p1351039 : Nat.Prime 1351039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (17321, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17321 .nil)))) (by decide +kernel)
private theorem p135103901 : Nat.Prime 135103901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1351039, 1)]) (.cons p2 (.cons p5 (.cons p1351039 .nil))) (by decide +kernel)
private theorem p270207803 : Nat.Prime 270207803 :=
  certified_prime (a:=2) (f:=[(2, 1), (135103901, 1)]) (.cons p2 (.cons p135103901 .nil)) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p270207881 : Nat.Prime 270207881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1213, 1), (5569, 1)]) (.cons p2 (.cons p5 (.cons p1213 (.cons p5569 .nil)))) (by decide +kernel)
private theorem row4108 : Covered 4108 4109 :=
  one (certified_pair (j:=4108) (d:=39) p270207803 p270207881 (by decide +kernel))
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p404699 : Nat.Prime 404699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (137, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p211 .nil)))) (by decide +kernel)
private theorem p270338933 : Nat.Prime 270338933 :=
  certified_prime (a:=2) (f:=[(2, 2), (167, 1), (404699, 1)]) (.cons p2 (.cons p167 (.cons p404699 .nil))) (by decide +kernel)
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p270339791 : Nat.Prime 270339791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (19, 1), (181, 1), (1123, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p181 (.cons p1123 .nil)))))) (by decide +kernel)
private theorem row4109 : Covered 4109 4110 :=
  one (certified_pair (j:=4109) (d:=429) p270338933 p270339791 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p103391 : Nat.Prime 103391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p270470857 : Nat.Prime 270470857 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (109, 1), (103391, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p103391 .nil)))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p270470971 : Nat.Prime 270470971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (31, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p1259 .nil))))))) (by decide +kernel)
private theorem row4110 : Covered 4110 4111 :=
  one (certified_pair (j:=4110) (d:=57) p270470857 p270470971 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p35447 : Nat.Prime 35447 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (479, 1)]) (.cons p2 (.cons p37 (.cons p479 .nil))) (by decide +kernel)
private theorem p270602399 : Nat.Prime 270602399 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (347, 1), (35447, 1)]) (.cons p2 (.cons p11 (.cons p347 (.cons p35447 .nil)))) (by decide +kernel)
private theorem p6841 : Nat.Prime 6841 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p270602597 : Nat.Prime 270602597 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1), (31, 1), (6841, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p31 (.cons p6841 .nil))))) (by decide +kernel)
private theorem row4111 : Covered 4111 4112 :=
  one (certified_pair (j:=4111) (d:=99) p270602399 p270602597 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p53717 : Nat.Prime 53717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1033, 1)]) (.cons p2 (.cons p13 (.cons p1033 .nil))) (by decide +kernel)
private theorem p966907 : Nat.Prime 966907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (53717, 1)]) (.cons p2 (.cons p3 (.cons p53717 .nil))) (by decide +kernel)
private theorem p270733961 : Nat.Prime 270733961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (966907, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p966907 .nil)))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p270734267 : Nat.Prime 270734267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3121, 1), (3943, 1)]) (.cons p2 (.cons p11 (.cons p3121 (.cons p3943 .nil)))) (by decide +kernel)
private theorem row4112 : Covered 4112 4113 :=
  one (certified_pair (j:=4112) (d:=153) p270733961 p270734267 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p270865723 : Nat.Prime 270865723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (317, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p317 (.cons p2687 .nil))))) (by decide +kernel)
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p270865801 : Nat.Prime 270865801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 2), (29, 1), (5189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p5189 .nil))))) (by decide +kernel)
private theorem row4113 : Covered 4113 4114 :=
  one (certified_pair (j:=4113) (d:=39) p270865723 p270865801 (by decide +kernel))
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p198097 : Nat.Prime 198097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p4127 .nil))) (by decide +kernel)
private theorem p3565747 : Nat.Prime 3565747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (198097, 1)]) (.cons p2 (.cons p3 (.cons p198097 .nil))) (by decide +kernel)
private theorem p270996773 : Nat.Prime 270996773 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (3565747, 1)]) (.cons p2 (.cons p19 (.cons p3565747 .nil))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p270998111 : Nat.Prime 270998111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (41, 1), (307, 1), (2153, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p307 (.cons p2153 .nil))))) (by decide +kernel)
private theorem row4114 : Covered 4114 4115 :=
  one (certified_pair (j:=4114) (d:=669) p270996773 p270998111 (by decide +kernel))
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p271129139 : Nat.Prime 271129139 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4049, 1), (4783, 1)]) (.cons p2 (.cons p7 (.cons p4049 (.cons p4783 .nil)))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p14051 : Nat.Prime 14051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (281, 1)]) (.cons p2 (.cons p5 (.cons p281 .nil))) (by decide +kernel)
private theorem p252919 : Nat.Prime 252919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (14051, 1)]) (.cons p2 (.cons p3 (.cons p14051 .nil))) (by decide +kernel)
private theorem p271129169 : Nat.Prime 271129169 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (252919, 1)]) (.cons p2 (.cons p67 (.cons p252919 .nil))) (by decide +kernel)
private theorem row4115 : Covered 4115 4116 :=
  one (certified_pair (j:=4115) (d:=15) p271129139 p271129169 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p271260433 : Nat.Prime 271260433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 1), (29, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p3821 .nil))))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p51551 : Nat.Prime 51551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (1031, 1)]) (.cons p2 (.cons p5 (.cons p1031 .nil))) (by decide +kernel)
private theorem p271261363 : Nat.Prime 271261363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (877, 1), (51551, 1)]) (.cons p2 (.cons p3 (.cons p877 (.cons p51551 .nil)))) (by decide +kernel)
private theorem row4116 : Covered 4116 4117 :=
  one (certified_pair (j:=4116) (d:=465) p271260433 p271261363 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p44549 : Nat.Prime 44549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p271392509 : Nat.Prime 271392509 :=
  certified_prime (a:=2) (f:=[(2, 2), (1523, 1), (44549, 1)]) (.cons p2 (.cons p1523 (.cons p44549 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p74929 : Nat.Prime 74929 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 .nil)))) (by decide +kernel)
private theorem p271392839 : Nat.Prime 271392839 :=
  certified_prime (a:=7) (f:=[(2, 1), (1811, 1), (74929, 1)]) (.cons p2 (.cons p1811 (.cons p74929 .nil))) (by decide +kernel)
private theorem row4117 : Covered 4117 4118 :=
  one (certified_pair (j:=4117) (d:=165) p271392509 p271392839 (by decide +kernel))
private theorem p2189713 : Nat.Prime 2189713 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p271524413 : Nat.Prime 271524413 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (2189713, 1)]) (.cons p2 (.cons p31 (.cons p2189713 .nil))) (by decide +kernel)
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p271524551 : Nat.Prime 271524551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (41, 1), (12041, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p12041 .nil))))) (by decide +kernel)
private theorem row4118 : Covered 4118 4119 :=
  one (certified_pair (j:=4118) (d:=69) p271524413 p271524551 (by decide +kernel))
private theorem p56951 : Nat.Prime 56951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (17, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p271656271 : Nat.Prime 271656271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (53, 1), (56951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p56951 .nil))))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p1741387 : Nat.Prime 1741387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p503 (.cons p577 .nil)))) (by decide +kernel)
private theorem p271656373 : Nat.Prime 271656373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (1741387, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1741387 .nil)))) (by decide +kernel)
private theorem row4119 : Covered 4119 4120 :=
  one (certified_pair (j:=4119) (d:=51) p271656271 p271656373 (by decide +kernel))
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p271788107 : Nat.Prime 271788107 :=
  certified_prime (a:=2) (f:=[(2, 1), (283, 1), (631, 1), (761, 1)]) (.cons p2 (.cons p283 (.cons p631 (.cons p761 .nil)))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p6794707 : Nat.Prime 6794707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (53, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 (.cons p929 .nil))))) (by decide +kernel)
private theorem p271788281 : Nat.Prime 271788281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (6794707, 1)]) (.cons p2 (.cons p5 (.cons p6794707 .nil))) (by decide +kernel)
private theorem row4120 : Covered 4120 4121 :=
  one (certified_pair (j:=4120) (d:=87) p271788107 p271788281 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p18617 : Nat.Prime 18617 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (179, 1)]) (.cons p2 (.cons p13 (.cons p179 .nil))) (by decide +kernel)
private theorem p271919903 : Nat.Prime 271919903 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (109, 1), (18617, 1)]) (.cons p2 (.cons p67 (.cons p109 (.cons p18617 .nil)))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p5521 : Nat.Prime 5521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p271920293 : Nat.Prime 271920293 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (1759, 1), (5521, 1)]) (.cons p2 (.cons p7 (.cons p1759 (.cons p5521 .nil)))) (by decide +kernel)
private theorem row4121 : Covered 4121 4122 :=
  one (certified_pair (j:=4121) (d:=195) p271919903 p271920293 (by decide +kernel))
private theorem p65713 : Nat.Prime 65713 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (37, 2)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p272051821 : Nat.Prime 272051821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (65713, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p65713 .nil))))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p272052247 : Nat.Prime 272052247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (113, 1), (149, 1), (2693, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p149 (.cons p2693 .nil))))) (by decide +kernel)
private theorem row4122 : Covered 4122 4123 :=
  one (certified_pair (j:=4122) (d:=213) p272051821 p272052247 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p272183621 : Nat.Prime 272183621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (461, 1), (557, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p461 (.cons p557 .nil))))) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p35111 : Nat.Prime 35111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (3511, 1)]) (.cons p2 (.cons p5 (.cons p3511 .nil))) (by decide +kernel)
private theorem p70223 : Nat.Prime 70223 :=
  certified_prime (a:=5) (f:=[(2, 1), (35111, 1)]) (.cons p2 (.cons p35111 .nil)) (by decide +kernel)
private theorem p8005423 : Nat.Prime 8005423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (70223, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p70223 .nil)))) (by decide +kernel)
private theorem p272184383 : Nat.Prime 272184383 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (8005423, 1)]) (.cons p2 (.cons p17 (.cons p8005423 .nil))) (by decide +kernel)
private theorem row4123 : Covered 4123 4124 :=
  one (certified_pair (j:=4123) (d:=381) p272183621 p272184383 (by decide +kernel))
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p8353 : Nat.Prime 8353 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p33413 : Nat.Prime 33413 :=
  certified_prime (a:=2) (f:=[(2, 2), (8353, 1)]) (.cons p2 (.cons p8353 .nil)) (by decide +kernel)
private theorem p272315951 : Nat.Prime 272315951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (163, 1), (33413, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p33413 .nil)))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p352741 : Nat.Prime 352741 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (5879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5879 .nil)))) (by decide +kernel)
private theorem p272316053 : Nat.Prime 272316053 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1), (352741, 1)]) (.cons p2 (.cons p193 (.cons p352741 .nil))) (by decide +kernel)
private theorem row4124 : Covered 4124 4125 :=
  one (certified_pair (j:=4124) (d:=51) p272315951 p272316053 (by decide +kernel))
private theorem p17807 : Nat.Prime 17807 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (307, 1)]) (.cons p2 (.cons p29 (.cons p307 .nil))) (by decide +kernel)
private theorem p534211 : Nat.Prime 534211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17807 .nil)))) (by decide +kernel)
private theorem p272447611 : Nat.Prime 272447611 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (534211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p534211 .nil))))) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p1621717 : Nat.Prime 1621717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (149, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p907 .nil)))) (by decide +kernel)
private theorem p272448457 : Nat.Prime 272448457 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (1621717, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1621717 .nil)))) (by decide +kernel)
private theorem row4125 : Covered 4125 4126 :=
  one (certified_pair (j:=4125) (d:=423) p272447611 p272448457 (by decide +kernel))
private theorem p6195001 : Nat.Prime 6195001 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 4), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p136290023 : Nat.Prime 136290023 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (6195001, 1)]) (.cons p2 (.cons p11 (.cons p6195001 .nil))) (by decide +kernel)
private theorem p272580047 : Nat.Prime 272580047 :=
  certified_prime (a:=5) (f:=[(2, 1), (136290023, 1)]) (.cons p2 (.cons p136290023 .nil)) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p2198227 : Nat.Prime 2198227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1), (3557, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p3557 .nil)))) (by decide +kernel)
private theorem p272580149 : Nat.Prime 272580149 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (2198227, 1)]) (.cons p2 (.cons p31 (.cons p2198227 .nil))) (by decide +kernel)
private theorem row4126 : Covered 4126 4127 :=
  one (certified_pair (j:=4126) (d:=51) p272580047 p272580149 (by decide +kernel))
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p19479437 : Nat.Prime 19479437 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (83, 1), (2551, 1)]) (.cons p2 (.cons p23 (.cons p83 (.cons p2551 .nil)))) (by decide +kernel)
private theorem p272712119 : Nat.Prime 272712119 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19479437, 1)]) (.cons p2 (.cons p7 (.cons p19479437 .nil))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p8779 : Nat.Prime 8779 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p193139 : Nat.Prime 193139 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (8779, 1)]) (.cons p2 (.cons p11 (.cons p8779 .nil))) (by decide +kernel)
private theorem p272712269 : Nat.Prime 272712269 :=
  certified_prime (a:=2) (f:=[(2, 2), (353, 1), (193139, 1)]) (.cons p2 (.cons p353 (.cons p193139 .nil))) (by decide +kernel)
private theorem row4127 : Covered 4127 4128 :=
  one (certified_pair (j:=4127) (d:=75) p272712119 p272712269 (by decide +kernel))
private theorem p272844223 : Nat.Prime 272844223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (107, 1), (109, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p109 (.cons p557 .nil)))))) (by decide +kernel)
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p10853 : Nat.Prime 10853 :=
  certified_prime (a:=2) (f:=[(2, 2), (2713, 1)]) (.cons p2 (.cons p2713 .nil)) (by decide +kernel)
private theorem p272844421 : Nat.Prime 272844421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (419, 1), (10853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p419 (.cons p10853 .nil))))) (by decide +kernel)
private theorem row4128 : Covered 4128 4129 :=
  one (certified_pair (j:=4128) (d:=99) p272844223 p272844421 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p272976413 : Nat.Prime 272976413 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1471, 1), (2729, 1)]) (.cons p2 (.cons p17 (.cons p1471 (.cons p2729 .nil)))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p272976551 : Nat.Prime 272976551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 3), (11, 1), (1447, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p1447 .nil))))) (by decide +kernel)
private theorem row4129 : Covered 4129 4130 :=
  one (certified_pair (j:=4129) (d:=69) p272976413 p272976551 (by decide +kernel))
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p3407 : Nat.Prime 3407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p13 (.cons p131 .nil))) (by decide +kernel)
private theorem p81769 : Nat.Prime 81769 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p3407 .nil))) (by decide +kernel)
private theorem p273108461 : Nat.Prime 273108461 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (167, 1), (81769, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p81769 .nil)))) (by decide +kernel)
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p136554443 : Nat.Prime 136554443 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (67, 1), (71, 1), (463, 1)]) (.cons p2 (.cons p31 (.cons p67 (.cons p71 (.cons p463 .nil))))) (by decide +kernel)
private theorem p273108887 : Nat.Prime 273108887 :=
  certified_prime (a:=5) (f:=[(2, 1), (136554443, 1)]) (.cons p2 (.cons p136554443 .nil)) (by decide +kernel)
private theorem row4130 : Covered 4130 4131 :=
  one (certified_pair (j:=4130) (d:=213) p273108461 p273108887 (by decide +kernel))
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p7247 : Nat.Prime 7247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3623, 1)]) (.cons p2 (.cons p3623 .nil)) (by decide +kernel)
private theorem p273240889 : Nat.Prime 273240889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (1571, 1), (7247, 1)]) (.cons p2 (.cons p3 (.cons p1571 (.cons p7247 .nil)))) (by decide +kernel)
private theorem p45540151 : Nat.Prime 45540151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (19, 2), (29, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p273240907 : Nat.Prime 273240907 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (45540151, 1)]) (.cons p2 (.cons p3 (.cons p45540151 .nil))) (by decide +kernel)
private theorem row4131 : Covered 4131 4132 :=
  one (certified_pair (j:=4131) (d:=9) p273240889 p273240907 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p273373127 : Nat.Prime 273373127 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1783, 1), (5897, 1)]) (.cons p2 (.cons p13 (.cons p1783 (.cons p5897 .nil)))) (by decide +kernel)
private theorem p173021 : Nat.Prime 173021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p211 .nil)))) (by decide +kernel)
private theorem p273373181 : Nat.Prime 273373181 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (79, 1), (173021, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p173021 .nil)))) (by decide +kernel)
private theorem row4132 : Covered 4132 4133 :=
  one (certified_pair (j:=4132) (d:=27) p273373127 p273373181 (by decide +kernel))
private theorem p10169 : Nat.Prime 10169 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p34188179 : Nat.Prime 34188179 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 2), (10169, 1)]) (.cons p2 (.cons p41 (.cons p10169 .nil))) (by decide +kernel)
private theorem p273505433 : Nat.Prime 273505433 :=
  certified_prime (a:=3) (f:=[(2, 3), (34188179, 1)]) (.cons p2 (.cons p34188179 .nil)) (by decide +kernel)
private theorem p74933 : Nat.Prime 74933 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (131, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p131 .nil)))) (by decide +kernel)
private theorem p273505451 : Nat.Prime 273505451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (73, 1), (74933, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p74933 .nil)))) (by decide +kernel)
private theorem row4133 : Covered 4133 4134 :=
  one (certified_pair (j:=4133) (d:=9) p273505433 p273505451 (by decide +kernel))
private theorem p241303 : Nat.Prime 241303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (131, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p307 .nil)))) (by decide +kernel)
private theorem p273637603 : Nat.Prime 273637603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (241303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241303 .nil)))) (by decide +kernel)
private theorem p570079 : Nat.Prime 570079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p273637921 : Nat.Prime 273637921 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (570079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p570079 .nil)))) (by decide +kernel)
private theorem row4134 : Covered 4134 4135 :=
  one (certified_pair (j:=4134) (d:=159) p273637603 p273637921 (by decide +kernel))
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p100799 : Nat.Prime 100799 :=
  certified_prime (a:=17) (f:=[(2, 1), (101, 1), (499, 1)]) (.cons p2 (.cons p101 (.cons p499 .nil))) (by decide +kernel)
private theorem p19555007 : Nat.Prime 19555007 :=
  certified_prime (a:=5) (f:=[(2, 1), (97, 1), (100799, 1)]) (.cons p2 (.cons p97 (.cons p100799 .nil))) (by decide +kernel)
private theorem p273770099 : Nat.Prime 273770099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19555007, 1)]) (.cons p2 (.cons p7 (.cons p19555007 .nil))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p17110633 : Nat.Prime 17110633 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (47, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 (.cons p197 .nil)))))) (by decide +kernel)
private theorem p273770129 : Nat.Prime 273770129 :=
  certified_prime (a:=3) (f:=[(2, 4), (17110633, 1)]) (.cons p2 (.cons p17110633 .nil)) (by decide +kernel)
private theorem row4135 : Covered 4135 4136 :=
  one (certified_pair (j:=4135) (d:=15) p273770099 p273770129 (by decide +kernel))
private theorem p611389 : Nat.Prime 611389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p273902273 : Nat.Prime 273902273 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (611389, 1)]) (.cons p2 (.cons p7 (.cons p611389 .nil))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5954407 : Nat.Prime 5954407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (311, 1), (3191, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p3191 .nil)))) (by decide +kernel)
private theorem p273902723 : Nat.Prime 273902723 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (5954407, 1)]) (.cons p2 (.cons p23 (.cons p5954407 .nil))) (by decide +kernel)
private theorem row4136 : Covered 4136 4137 :=
  one (certified_pair (j:=4136) (d:=225) p273902273 p273902723 (by decide +kernel))
private theorem p274034461 : Nat.Prime 274034461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (83, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 (.cons p1123 .nil)))))) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p24281 : Nat.Prime 24281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p607 .nil))) (by decide +kernel)
private theorem p274035367 : Nat.Prime 274035367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (19, 1), (24281, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p24281 .nil))))) (by decide +kernel)
private theorem row4137 : Covered 4137 4138 :=
  one (certified_pair (j:=4137) (d:=453) p274034461 p274035367 (by decide +kernel))
private theorem p376603 : Nat.Prime 376603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2729 .nil)))) (by decide +kernel)
private theorem p1506413 : Nat.Prime 1506413 :=
  certified_prime (a:=2) (f:=[(2, 2), (376603, 1)]) (.cons p2 (.cons p376603 .nil)) (by decide +kernel)
private theorem p274167167 : Nat.Prime 274167167 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (1506413, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1506413 .nil)))) (by decide +kernel)
private theorem p16273 : Nat.Prime 16273 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p5272453 : Nat.Prime 5272453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (16273, 1)]) (.cons p2 (.cons p3 (.cons p16273 .nil))) (by decide +kernel)
private theorem p274167557 : Nat.Prime 274167557 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (5272453, 1)]) (.cons p2 (.cons p13 (.cons p5272453 .nil))) (by decide +kernel)
private theorem row4138 : Covered 4138 4139 :=
  one (certified_pair (j:=4138) (d:=195) p274167167 p274167557 (by decide +kernel))
private theorem p28813 : Nat.Prime 28813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 4)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p274299761 : Nat.Prime 274299761 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (17, 1), (28813, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p28813 .nil))))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p274299923 : Nat.Prime 274299923 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (29, 1), (41, 1), (467, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p29 (.cons p41 (.cons p467 .nil)))))) (by decide +kernel)
private theorem row4139 : Covered 4139 4140 :=
  one (certified_pair (j:=4139) (d:=81) p274299761 p274299923 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p274432087 : Nat.Prime 274432087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (211, 1), (3803, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p211 (.cons p3803 .nil))))) (by decide +kernel)
private theorem p274432621 : Nat.Prime 274432621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (191, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p191 (.cons p311 .nil))))))) (by decide +kernel)
private theorem row4140 : Covered 4140 4141 :=
  one (certified_pair (j:=4140) (d:=267) p274432087 p274432621 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5717 : Nat.Prime 5717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1)]) (.cons p2 (.cons p1429 .nil)) (by decide +kernel)
private theorem p274564643 : Nat.Prime 274564643 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (59, 1), (5717, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p59 (.cons p5717 .nil))))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p13997 : Nat.Prime 13997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3499, 1)]) (.cons p2 (.cons p3499 .nil)) (by decide +kernel)
private theorem p274565153 : Nat.Prime 274565153 :=
  certified_prime (a:=3) (f:=[(2, 5), (613, 1), (13997, 1)]) (.cons p2 (.cons p613 (.cons p13997 .nil))) (by decide +kernel)
private theorem row4141 : Covered 4141 4142 :=
  one (certified_pair (j:=4141) (d:=255) p274564643 p274565153 (by decide +kernel))
private theorem p48619 : Nat.Prime 48619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (37, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p73 .nil)))) (by decide +kernel)
private theorem p274697351 : Nat.Prime 274697351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (113, 1), (48619, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p48619 .nil)))) (by decide +kernel)
private theorem p68674399 : Nat.Prime 68674399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (149, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p149 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p274697597 : Nat.Prime 274697597 :=
  certified_prime (a:=2) (f:=[(2, 2), (68674399, 1)]) (.cons p2 (.cons p68674399 .nil)) (by decide +kernel)
private theorem row4142 : Covered 4142 4143 :=
  one (certified_pair (j:=4142) (d:=123) p274697351 p274697597 (by decide +kernel))
private theorem p274829941 : Nat.Prime 274829941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (79, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p79 (.cons p251 .nil))))))) (by decide +kernel)
private theorem p264769 : Nat.Prime 264769 :=
  certified_prime (a:=22) (f:=[(2, 6), (3, 1), (7, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 .nil)))) (by decide +kernel)
private theorem p274830223 : Nat.Prime 274830223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1), (264769, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p264769 .nil)))) (by decide +kernel)
private theorem row4143 : Covered 4143 4144 :=
  one (certified_pair (j:=4143) (d:=141) p274829941 p274830223 (by decide +kernel))
private theorem p16001 : Nat.Prime 16001 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p192013 : Nat.Prime 192013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (16001, 1)]) (.cons p2 (.cons p3 (.cons p16001 .nil))) (by decide +kernel)
private theorem p274962617 : Nat.Prime 274962617 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1), (192013, 1)]) (.cons p2 (.cons p179 (.cons p192013 .nil))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1334771 : Nat.Prime 1334771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (1051, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p274962827 : Nat.Prime 274962827 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (1334771, 1)]) (.cons p2 (.cons p103 (.cons p1334771 .nil))) (by decide +kernel)
private theorem row4144 : Covered 4144 4145 :=
  one (certified_pair (j:=4144) (d:=105) p274962617 p274962827 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p22571 : Nat.Prime 22571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (37, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p61 .nil)))) (by decide +kernel)
private theorem p275095349 : Nat.Prime 275095349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (277, 1), (22571, 1)]) (.cons p2 (.cons p11 (.cons p277 (.cons p22571 .nil)))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p81197 : Nat.Prime 81197 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (383, 1)]) (.cons p2 (.cons p53 (.cons p383 .nil))) (by decide +kernel)
private theorem p137547719 : Nat.Prime 137547719 :=
  certified_prime (a:=17) (f:=[(2, 1), (7, 1), (11, 2), (81197, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p81197 .nil)))) (by decide +kernel)
private theorem p275095439 : Nat.Prime 275095439 :=
  certified_prime (a:=11) (f:=[(2, 1), (137547719, 1)]) (.cons p2 (.cons p137547719 .nil)) (by decide +kernel)
private theorem row4145 : Covered 4145 4146 :=
  one (certified_pair (j:=4145) (d:=45) p275095349 p275095439 (by decide +kernel))
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p11467783 : Nat.Prime 11467783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p379 .nil)))) (by decide +kernel)
private theorem p275226793 : Nat.Prime 275226793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11467783, 1)]) (.cons p2 (.cons p3 (.cons p11467783 .nil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p275229403 : Nat.Prime 275229403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (311, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p311 (.cons p1109 .nil)))))) (by decide +kernel)
private theorem row4146 : Covered 4146 4147 :=
  one (certified_pair (j:=4146) (d:=1305) p275226793 p275229403 (by decide +kernel))
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p357611 : Nat.Prime 357611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (3251, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3251 .nil)))) (by decide +kernel)
private theorem p275360471 : Nat.Prime 275360471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (357611, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p357611 .nil))))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p6258209 : Nat.Prime 6258209 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (23, 1), (773, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p773 .nil)))) (by decide +kernel)
private theorem p275361197 : Nat.Prime 275361197 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (6258209, 1)]) (.cons p2 (.cons p11 (.cons p6258209 .nil))) (by decide +kernel)
private theorem row4147 : Covered 4147 4148 :=
  one (certified_pair (j:=4147) (d:=363) p275360471 p275361197 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p50923 : Nat.Prime 50923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p275493431 : Nat.Prime 275493431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (541, 1), (50923, 1)]) (.cons p2 (.cons p5 (.cons p541 (.cons p50923 .nil)))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2025689 : Nat.Prime 2025689 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (61, 1), (593, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p593 .nil)))) (by decide +kernel)
private theorem p4051379 : Nat.Prime 4051379 :=
  certified_prime (a:=2) (f:=[(2, 1), (2025689, 1)]) (.cons p2 (.cons p2025689 .nil)) (by decide +kernel)
private theorem p275493773 : Nat.Prime 275493773 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (4051379, 1)]) (.cons p2 (.cons p17 (.cons p4051379 .nil))) (by decide +kernel)
private theorem row4148 : Covered 4148 4149 :=
  one (certified_pair (j:=4148) (d:=171) p275493431 p275493773 (by decide +kernel))
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p152617 : Nat.Prime 152617 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (6359, 1)]) (.cons p2 (.cons p3 (.cons p6359 .nil))) (by decide +kernel)
private theorem p275626303 : Nat.Prime 275626303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (152617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p152617 .nil))))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p275626501 : Nat.Prime 275626501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (53, 1), (3467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p3467 .nil))))) (by decide +kernel)
private theorem row4149 : Covered 4149 4150 :=
  one (certified_pair (j:=4149) (d:=99) p275626303 p275626501 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p23173 : Nat.Prime 23173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p1931 .nil))) (by decide +kernel)
private theorem p787883 : Nat.Prime 787883 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (23173, 1)]) (.cons p2 (.cons p17 (.cons p23173 .nil))) (by decide +kernel)
private theorem p275759051 : Nat.Prime 275759051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (787883, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p787883 .nil)))) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p146059 : Nat.Prime 146059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2213 .nil)))) (by decide +kernel)
private theorem p17234963 : Nat.Prime 17234963 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (146059, 1)]) (.cons p2 (.cons p59 (.cons p146059 .nil))) (by decide +kernel)
private theorem p34469927 : Nat.Prime 34469927 :=
  certified_prime (a:=5) (f:=[(2, 1), (17234963, 1)]) (.cons p2 (.cons p17234963 .nil)) (by decide +kernel)
private theorem p275759417 : Nat.Prime 275759417 :=
  certified_prime (a:=3) (f:=[(2, 3), (34469927, 1)]) (.cons p2 (.cons p34469927 .nil)) (by decide +kernel)
private theorem row4150 : Covered 4150 4151 :=
  one (certified_pair (j:=4150) (d:=183) p275759051 p275759417 (by decide +kernel))
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p37567 : Nat.Prime 37567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2087, 1)]) (.cons p2 (.cons p3 (.cons p2087 .nil))) (by decide +kernel)
private theorem p11495503 : Nat.Prime 11495503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (37567, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37567 .nil)))) (by decide +kernel)
private theorem p68973019 : Nat.Prime 68973019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11495503, 1)]) (.cons p2 (.cons p3 (.cons p11495503 .nil))) (by decide +kernel)
private theorem p275892077 : Nat.Prime 275892077 :=
  certified_prime (a:=2) (f:=[(2, 2), (68973019, 1)]) (.cons p2 (.cons p68973019 .nil)) (by decide +kernel)
private theorem p5821 : Nat.Prime 5821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p137946059 : Nat.Prime 137946059 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (41, 1), (5821, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p5821 .nil)))) (by decide +kernel)
private theorem p275892119 : Nat.Prime 275892119 :=
  certified_prime (a:=17) (f:=[(2, 1), (137946059, 1)]) (.cons p2 (.cons p137946059 .nil)) (by decide +kernel)
private theorem row4151 : Covered 4151 4152 :=
  one (certified_pair (j:=4151) (d:=21) p275892077 p275892119 (by decide +kernel))
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p276024811 : Nat.Prime 276024811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (139, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p139 (.cons p1789 .nil)))))) (by decide +kernel)
private theorem p276025177 : Nat.Prime 276025177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (281, 1), (1949, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p281 (.cons p1949 .nil))))) (by decide +kernel)
private theorem row4152 : Covered 4152 4153 :=
  one (certified_pair (j:=4152) (d:=183) p276024811 p276025177 (by decide +kernel))
private theorem p21841 : Nat.Prime 21841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p1266779 : Nat.Prime 1266779 :=
  certified_prime (a:=6) (f:=[(2, 1), (29, 1), (21841, 1)]) (.cons p2 (.cons p29 (.cons p21841 .nil))) (by decide +kernel)
private theorem p276157823 : Nat.Prime 276157823 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (1266779, 1)]) (.cons p2 (.cons p109 (.cons p1266779 .nil))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p10243 : Nat.Prime 10243 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p40973 : Nat.Prime 40973 :=
  certified_prime (a:=2) (f:=[(2, 2), (10243, 1)]) (.cons p2 (.cons p10243 .nil)) (by decide +kernel)
private theorem p276158021 : Nat.Prime 276158021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (337, 1), (40973, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p40973 .nil)))) (by decide +kernel)
private theorem row4153 : Covered 4153 4154 :=
  one (certified_pair (j:=4153) (d:=99) p276157823 p276158021 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p10613 : Nat.Prime 10613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p379 .nil))) (by decide +kernel)
private theorem p21227 : Nat.Prime 21227 :=
  certified_prime (a:=2) (f:=[(2, 1), (10613, 1)]) (.cons p2 (.cons p10613 .nil)) (by decide +kernel)
private theorem p276290633 : Nat.Prime 276290633 :=
  certified_prime (a:=3) (f:=[(2, 3), (1627, 1), (21227, 1)]) (.cons p2 (.cons p1627 (.cons p21227 .nil))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p276291131 : Nat.Prime 276291131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (73, 1), (461, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p461 (.cons p821 .nil))))) (by decide +kernel)
private theorem row4154 : Covered 4154 4155 :=
  one (certified_pair (j:=4154) (d:=249) p276290633 p276291131 (by decide +kernel))
private theorem p24571 : Nat.Prime 24571 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p276423751 : Nat.Prime 276423751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 4), (24571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24571 .nil)))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p18637 : Nat.Prime 18637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p23035333 : Nat.Prime 23035333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1), (18637, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p18637 .nil)))) (by decide +kernel)
private theorem p276423997 : Nat.Prime 276423997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23035333, 1)]) (.cons p2 (.cons p3 (.cons p23035333 .nil))) (by decide +kernel)
private theorem row4155 : Covered 4155 4156 :=
  one (certified_pair (j:=4155) (d:=123) p276423751 p276423997 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p140813 : Nat.Prime 140813 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (47, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p107 .nil)))) (by decide +kernel)
private theorem p276556733 : Nat.Prime 276556733 :=
  certified_prime (a:=2) (f:=[(2, 2), (491, 1), (140813, 1)]) (.cons p2 (.cons p491 (.cons p140813 .nil))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p138278531 : Nat.Prime 138278531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (103, 1), (449, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p103 (.cons p449 .nil)))))) (by decide +kernel)
private theorem p276557063 : Nat.Prime 276557063 :=
  certified_prime (a:=5) (f:=[(2, 1), (138278531, 1)]) (.cons p2 (.cons p138278531 .nil)) (by decide +kernel)
private theorem row4156 : Covered 4156 4157 :=
  one (certified_pair (j:=4156) (d:=165) p276556733 p276557063 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p9283 : Nat.Prime 9283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p276689099 : Nat.Prime 276689099 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (2129, 1), (9283, 1)]) (.cons p2 (.cons p7 (.cons p2129 (.cons p9283 .nil)))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p13963 : Nat.Prime 13963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p276690809 : Nat.Prime 276690809 :=
  certified_prime (a:=3) (f:=[(2, 3), (2477, 1), (13963, 1)]) (.cons p2 (.cons p2477 (.cons p13963 .nil))) (by decide +kernel)
private theorem row4157 : Covered 4157 4158 :=
  one (certified_pair (j:=4157) (d:=855) p276689099 p276690809 (by decide +kernel))
private theorem p369097 : Nat.Prime 369097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (13, 3)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p276822751 : Nat.Prime 276822751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (369097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p369097 .nil)))) (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p276823333 : Nat.Prime 276823333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (113, 1), (7561, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p7561 .nil)))) (by decide +kernel)
private theorem row4158 : Covered 4158 4159 :=
  one (certified_pair (j:=4158) (d:=291) p276822751 p276823333 (by decide +kernel))
private theorem p3147229 : Nat.Prime 3147229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (23, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p181 .nil))))) (by decide +kernel)
private theorem p276956153 : Nat.Prime 276956153 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (3147229, 1)]) (.cons p2 (.cons p11 (.cons p3147229 .nil))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p893407 : Nat.Prime 893407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (61, 1), (2441, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p2441 .nil)))) (by decide +kernel)
private theorem p276956171 : Nat.Prime 276956171 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (31, 1), (893407, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p893407 .nil)))) (by decide +kernel)
private theorem row4159 : Covered 4159 4160 :=
  one (certified_pair (j:=4159) (d:=9) p276956153 p276956171 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p81689 : Nat.Prime 81689 :=
  certified_prime (a:=3) (f:=[(2, 3), (10211, 1)]) (.cons p2 (.cons p10211 .nil)) (by decide +kernel)
private theorem p277089089 : Nat.Prime 277089089 :=
  certified_prime (a:=3) (f:=[(2, 6), (53, 1), (81689, 1)]) (.cons p2 (.cons p53 (.cons p81689 .nil))) (by decide +kernel)
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p63611 : Nat.Prime 63611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6361, 1)]) (.cons p2 (.cons p5 (.cons p6361 .nil))) (by decide +kernel)
private theorem p12594979 : Nat.Prime 12594979 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (63611, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p63611 .nil)))) (by decide +kernel)
private theorem p277089539 : Nat.Prime 277089539 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (12594979, 1)]) (.cons p2 (.cons p11 (.cons p12594979 .nil))) (by decide +kernel)
private theorem row4160 : Covered 4160 4161 :=
  one (certified_pair (j:=4160) (d:=225) p277089089 p277089539 (by decide +kernel))
private theorem p25841 : Nat.Prime 25841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p277222249 : Nat.Prime 277222249 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (149, 1), (25841, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p25841 .nil)))) (by decide +kernel)
private theorem p135893 : Nat.Prime 135893 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (641, 1)]) (.cons p2 (.cons p53 (.cons p641 .nil))) (by decide +kernel)
private theorem p271787 : Nat.Prime 271787 :=
  certified_prime (a:=2) (f:=[(2, 1), (135893, 1)]) (.cons p2 (.cons p135893 .nil)) (by decide +kernel)
private theorem p46203791 : Nat.Prime 46203791 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (17, 1), (271787, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p271787 .nil)))) (by decide +kernel)
private theorem p277222747 : Nat.Prime 277222747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (46203791, 1)]) (.cons p2 (.cons p3 (.cons p46203791 .nil))) (by decide +kernel)
private theorem row4161 : Covered 4161 4162 :=
  one (certified_pair (j:=4161) (d:=249) p277222249 p277222747 (by decide +kernel))
private theorem p38791 : Nat.Prime 38791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p431 .nil)))) (by decide +kernel)
private theorem p277355651 : Nat.Prime 277355651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (13, 1), (38791, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p38791 .nil))))) (by decide +kernel)
private theorem p17761 : Nat.Prime 17761 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p277355777 : Nat.Prime 277355777 :=
  certified_prime (a:=3) (f:=[(2, 8), (61, 1), (17761, 1)]) (.cons p2 (.cons p61 (.cons p17761 .nil))) (by decide +kernel)
private theorem row4162 : Covered 4162 4163 :=
  one (certified_pair (j:=4162) (d:=63) p277355651 p277355777 (by decide +kernel))
private theorem p5549777 : Nat.Prime 5549777 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (5879, 1)]) (.cons p2 (.cons p59 (.cons p5879 .nil))) (by decide +kernel)
private theorem p277488851 : Nat.Prime 277488851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (5549777, 1)]) (.cons p2 (.cons p5 (.cons p5549777 .nil))) (by decide +kernel)
private theorem p130399 : Nat.Prime 130399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p211 .nil)))) (by decide +kernel)
private theorem p277489073 : Nat.Prime 277489073 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (130399, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p130399 .nil)))) (by decide +kernel)
private theorem row4163 : Covered 4163 4164 :=
  one (certified_pair (j:=4163) (d:=111) p277488851 p277489073 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p50513 : Nat.Prime 50513 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p101027 : Nat.Prime 101027 :=
  certified_prime (a:=2) (f:=[(2, 1), (50513, 1)]) (.cons p2 (.cons p50513 .nil)) (by decide +kernel)
private theorem p277622197 : Nat.Prime 277622197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (229, 1), (101027, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p101027 .nil)))) (by decide +kernel)
private theorem p449227 : Nat.Prime 449227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p59 .nil)))) (by decide +kernel)
private theorem p277622287 : Nat.Prime 277622287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (449227, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p449227 .nil)))) (by decide +kernel)
private theorem row4164 : Covered 4164 4165 :=
  one (certified_pair (j:=4164) (d:=45) p277622197 p277622287 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11551 : Nat.Prime 11551 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p277755347 : Nat.Prime 277755347 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1093, 1), (11551, 1)]) (.cons p2 (.cons p11 (.cons p1093 (.cons p11551 .nil)))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p91367 : Nat.Prime 91367 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (4153, 1)]) (.cons p2 (.cons p11 (.cons p4153 .nil))) (by decide +kernel)
private theorem p3471947 : Nat.Prime 3471947 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (91367, 1)]) (.cons p2 (.cons p19 (.cons p91367 .nil))) (by decide +kernel)
private theorem p277755761 : Nat.Prime 277755761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (3471947, 1)]) (.cons p2 (.cons p5 (.cons p3471947 .nil))) (by decide +kernel)
private theorem row4165 : Covered 4165 4166 :=
  one (certified_pair (j:=4165) (d:=207) p277755347 p277755761 (by decide +kernel))
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p6779 : Nat.Prime 6779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3389, 1)]) (.cons p2 (.cons p3389 .nil)) (by decide +kernel)
private theorem p81349 : Nat.Prime 81349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6779, 1)]) (.cons p2 (.cons p3 (.cons p6779 .nil))) (by decide +kernel)
private theorem p19849157 : Nat.Prime 19849157 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (81349, 1)]) (.cons p2 (.cons p61 (.cons p81349 .nil))) (by decide +kernel)
private theorem p277888199 : Nat.Prime 277888199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19849157, 1)]) (.cons p2 (.cons p7 (.cons p19849157 .nil))) (by decide +kernel)
private theorem p609407 : Nat.Prime 609407 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (19, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p29 (.cons p79 .nil))))) (by decide +kernel)
private theorem p69472399 : Nat.Prime 69472399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (609407, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p609407 .nil)))) (by decide +kernel)
private theorem p277889597 : Nat.Prime 277889597 :=
  certified_prime (a:=2) (f:=[(2, 2), (69472399, 1)]) (.cons p2 (.cons p69472399 .nil)) (by decide +kernel)
private theorem row4166 : Covered 4166 4167 :=
  one (certified_pair (j:=4166) (d:=699) p277888199 p277889597 (by decide +kernel))
private theorem p19211 : Nat.Prime 19211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p113 .nil)))) (by decide +kernel)
private theorem p46336933 : Nat.Prime 46336933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (67, 1), (19211, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p19211 .nil)))) (by decide +kernel)
private theorem p278021599 : Nat.Prime 278021599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (46336933, 1)]) (.cons p2 (.cons p3 (.cons p46336933 .nil))) (by decide +kernel)
private theorem p278022949 : Nat.Prime 278022949 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (53, 1), (197, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p197 (.cons p317 .nil)))))) (by decide +kernel)
private theorem row4167 : Covered 4167 4168 :=
  one (certified_pair (j:=4167) (d:=675) p278021599 p278022949 (by decide +kernel))
private theorem p6321719 : Nat.Prime 6321719 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (19, 1), (67, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p67 (.cons p191 .nil))))) (by decide +kernel)
private theorem p278155637 : Nat.Prime 278155637 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (6321719, 1)]) (.cons p2 (.cons p11 (.cons p6321719 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p278155727 : Nat.Prime 278155727 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (67, 1), (197, 1), (257, 1)]) (.cons p2 (.cons p41 (.cons p67 (.cons p197 (.cons p257 .nil))))) (by decide +kernel)
private theorem row4168 : Covered 4168 4169 :=
  one (certified_pair (j:=4168) (d:=45) p278155637 p278155727 (by decide +kernel))
private theorem p481469 : Nat.Prime 481469 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (47, 1), (197, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p197 .nil)))) (by decide +kernel)
private theorem p278289083 : Nat.Prime 278289083 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (481469, 1)]) (.cons p2 (.cons p17 (.cons p481469 .nil))) (by decide +kernel)
private theorem p6957229 : Nat.Prime 6957229 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (43, 1), (97, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p97 (.cons p139 .nil))))) (by decide +kernel)
private theorem p278289161 : Nat.Prime 278289161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (6957229, 1)]) (.cons p2 (.cons p5 (.cons p6957229 .nil))) (by decide +kernel)
private theorem row4169 : Covered 4169 4170 :=
  one (certified_pair (j:=4169) (d:=39) p278289083 p278289161 (by decide +kernel))
private theorem p56659 : Nat.Prime 56659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p71 .nil))))) (by decide +kernel)
private theorem p278422327 : Nat.Prime 278422327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (56659, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p56659 .nil))))) (by decide +kernel)
private theorem p278422861 : Nat.Prime 278422861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (79, 1), (151, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p151 (.cons p389 .nil)))))) (by decide +kernel)
private theorem row4170 : Covered 4170 4171 :=
  one (certified_pair (j:=4170) (d:=267) p278422327 p278422861 (by decide +kernel))
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p6607 : Nat.Prime 6607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p66071 : Nat.Prime 66071 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (6607, 1)]) (.cons p2 (.cons p5 (.cons p6607 .nil))) (by decide +kernel)
private theorem p139277669 : Nat.Prime 139277669 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (31, 1), (66071, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p66071 .nil)))) (by decide +kernel)
private theorem p278555339 : Nat.Prime 278555339 :=
  certified_prime (a:=2) (f:=[(2, 1), (139277669, 1)]) (.cons p2 (.cons p139277669 .nil)) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p490417 : Nat.Prime 490417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p601 .nil)))) (by decide +kernel)
private theorem p278556857 : Nat.Prime 278556857 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (490417, 1)]) (.cons p2 (.cons p71 (.cons p490417 .nil))) (by decide +kernel)
private theorem row4171 : Covered 4171 4172 :=
  one (certified_pair (j:=4171) (d:=759) p278555339 p278556857 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p278688899 : Nat.Prime 278688899 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 2), (223, 1), (743, 1)]) (.cons p2 (.cons p29 (.cons p223 (.cons p743 .nil)))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p278690369 : Nat.Prime 278690369 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (233, 1), (1699, 1)]) (.cons p2 (.cons p11 (.cons p233 (.cons p1699 .nil)))) (by decide +kernel)
private theorem row4172 : Covered 4172 4173 :=
  one (certified_pair (j:=4172) (d:=735) p278688899 p278690369 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p278823121 : Nat.Prime 278823121 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (37, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p37 (.cons p1847 .nil)))))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p22171 : Nat.Prime 22171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p739 .nil)))) (by decide +kernel)
private theorem p354737 : Nat.Prime 354737 :=
  certified_prime (a:=3) (f:=[(2, 4), (22171, 1)]) (.cons p2 (.cons p22171 .nil)) (by decide +kernel)
private theorem p278823283 : Nat.Prime 278823283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1), (354737, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p354737 .nil)))) (by decide +kernel)
private theorem row4173 : Covered 4173 4174 :=
  one (certified_pair (j:=4173) (d:=81) p278823121 p278823283 (by decide +kernel))
private theorem p7589 : Nat.Prime 7589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p18379 : Nat.Prime 18379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p278956463 : Nat.Prime 278956463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7589, 1), (18379, 1)]) (.cons p2 (.cons p7589 (.cons p18379 .nil))) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p181141 : Nat.Prime 181141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3019 .nil)))) (by decide +kernel)
private theorem p278957141 : Nat.Prime 278957141 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (181141, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p181141 .nil))))) (by decide +kernel)
private theorem row4174 : Covered 4174 4175 :=
  one (certified_pair (j:=4174) (d:=339) p278956463 p278957141 (by decide +kernel))
private theorem p279090281 : Nat.Prime 279090281 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 2), (23, 1), (41, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p41 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p34886323 : Nat.Prime 34886323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (109, 1), (5927, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p5927 .nil)))) (by decide +kernel)
private theorem p139545293 : Nat.Prime 139545293 :=
  certified_prime (a:=2) (f:=[(2, 2), (34886323, 1)]) (.cons p2 (.cons p34886323 .nil)) (by decide +kernel)
private theorem p279090587 : Nat.Prime 279090587 :=
  certified_prime (a:=2) (f:=[(2, 1), (139545293, 1)]) (.cons p2 (.cons p139545293 .nil)) (by decide +kernel)
private theorem row4175 : Covered 4175 4176 :=
  one (certified_pair (j:=4175) (d:=153) p279090281 p279090587 (by decide +kernel))
private theorem p15139 : Nat.Prime 15139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p279223717 : Nat.Prime 279223717 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (29, 1), (53, 1), (15139, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p53 (.cons p15139 .nil))))) (by decide +kernel)
private theorem p596633 : Nat.Prime 596633 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (41, 1), (107, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p107 .nil)))) (by decide +kernel)
private theorem p1193267 : Nat.Prime 1193267 :=
  certified_prime (a:=2) (f:=[(2, 1), (596633, 1)]) (.cons p2 (.cons p596633 .nil)) (by decide +kernel)
private theorem p279224479 : Nat.Prime 279224479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (1193267, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1193267 .nil)))) (by decide +kernel)
private theorem row4176 : Covered 4176 4177 :=
  one (certified_pair (j:=4176) (d:=381) p279223717 p279224479 (by decide +kernel))
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p279357737 : Nat.Prime 279357737 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (71, 1), (4133, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p71 (.cons p4133 .nil))))) (by decide +kernel)
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p28949 : Nat.Prime 28949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7237, 1)]) (.cons p2 (.cons p7237 .nil)) (by decide +kernel)
private theorem p279357851 : Nat.Prime 279357851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (193, 1), (28949, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p28949 .nil)))) (by decide +kernel)
private theorem row4177 : Covered 4177 4178 :=
  one (certified_pair (j:=4177) (d:=57) p279357737 p279357851 (by decide +kernel))
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11239 : Nat.Prime 11239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p1873 .nil))) (by decide +kernel)
private theorem p279491453 : Nat.Prime 279491453 :=
  certified_prime (a:=2) (f:=[(2, 2), (6217, 1), (11239, 1)]) (.cons p2 (.cons p6217 (.cons p11239 .nil))) (by decide +kernel)
private theorem p19013 : Nat.Prime 19013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (97, 1)]) (.cons p2 (.cons p7 (.cons p97 .nil))) (by decide +kernel)
private theorem p570391 : Nat.Prime 570391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (19013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19013 .nil)))) (by decide +kernel)
private theorem p279491591 : Nat.Prime 279491591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (570391, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p570391 .nil)))) (by decide +kernel)
private theorem row4178 : Covered 4178 4179 :=
  one (certified_pair (j:=4178) (d:=69) p279491453 p279491591 (by decide +kernel))
private theorem p49057 : Nat.Prime 49057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p279624901 : Nat.Prime 279624901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (49057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p49057 .nil))))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p87767 : Nat.Prime 87767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (6269, 1)]) (.cons p2 (.cons p7 (.cons p6269 .nil))) (by decide +kernel)
private theorem p279625663 : Nat.Prime 279625663 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (59, 1), (87767, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p87767 .nil)))) (by decide +kernel)
private theorem row4179 : Covered 4179 4180 :=
  one (certified_pair (j:=4179) (d:=381) p279624901 p279625663 (by decide +kernel))
private theorem p279759041 : Nat.Prime 279759041 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (11, 1), (19, 1), (47, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p47 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p46751 : Nat.Prime 46751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p374009 : Nat.Prime 374009 :=
  certified_prime (a:=3) (f:=[(2, 3), (46751, 1)]) (.cons p2 (.cons p46751 .nil)) (by decide +kernel)
private theorem p748019 : Nat.Prime 748019 :=
  certified_prime (a:=2) (f:=[(2, 1), (374009, 1)]) (.cons p2 (.cons p374009 .nil)) (by decide +kernel)
private theorem p279759107 : Nat.Prime 279759107 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (748019, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p748019 .nil)))) (by decide +kernel)
private theorem row4180 : Covered 4180 4181 :=
  one (certified_pair (j:=4180) (d:=33) p279759041 p279759107 (by decide +kernel))
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p139946399 : Nat.Prime 139946399 :=
  certified_prime (a:=13) (f:=[(2, 1), (23, 1), (877, 1), (3469, 1)]) (.cons p2 (.cons p23 (.cons p877 (.cons p3469 .nil)))) (by decide +kernel)
private theorem p279892799 : Nat.Prime 279892799 :=
  certified_prime (a:=7) (f:=[(2, 1), (139946399, 1)]) (.cons p2 (.cons p139946399 .nil)) (by decide +kernel)
private theorem p463399 : Nat.Prime 463399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p457 .nil)))) (by decide +kernel)
private theorem p279892997 : Nat.Prime 279892997 :=
  certified_prime (a:=2) (f:=[(2, 2), (151, 1), (463399, 1)]) (.cons p2 (.cons p151 (.cons p463399 .nil))) (by decide +kernel)
private theorem row4181 : Covered 4181 4182 :=
  one (certified_pair (j:=4181) (d:=99) p279892799 p279892997 (by decide +kernel))
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p280026151 : Nat.Prime 280026151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (23, 2), (3529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p3529 .nil))))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p476237 : Nat.Prime 476237 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (1777, 1)]) (.cons p2 (.cons p67 (.cons p1777 .nil))) (by decide +kernel)
private theorem p280027357 : Nat.Prime 280027357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 2), (476237, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p476237 .nil)))) (by decide +kernel)
private theorem row4182 : Covered 4182 4183 :=
  one (certified_pair (j:=4182) (d:=603) p280026151 p280027357 (by decide +kernel))
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p142939 : Nat.Prime 142939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (2647, 1)]) (.cons p2 (.cons p3 (.cons p2647 .nil))) (by decide +kernel)
private theorem p10005731 : Nat.Prime 10005731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (142939, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p142939 .nil)))) (by decide +kernel)
private theorem p20011463 : Nat.Prime 20011463 :=
  certified_prime (a:=5) (f:=[(2, 1), (10005731, 1)]) (.cons p2 (.cons p10005731 .nil)) (by decide +kernel)
private theorem p280160483 : Nat.Prime 280160483 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (20011463, 1)]) (.cons p2 (.cons p7 (.cons p20011463 .nil))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p280160801 : Nat.Prime 280160801 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (61, 1), (5741, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p5741 .nil)))) (by decide +kernel)
private theorem row4183 : Covered 4183 4184 :=
  one (certified_pair (j:=4183) (d:=159) p280160483 p280160801 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p84223 : Nat.Prime 84223 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (4679, 1)]) (.cons p2 (.cons p3 (.cons p4679 .nil))) (by decide +kernel)
private theorem p1347569 : Nat.Prime 1347569 :=
  certified_prime (a:=3) (f:=[(2, 4), (84223, 1)]) (.cons p2 (.cons p84223 .nil)) (by decide +kernel)
private theorem p2695139 : Nat.Prime 2695139 :=
  certified_prime (a:=2) (f:=[(2, 1), (1347569, 1)]) (.cons p2 (.cons p1347569 .nil)) (by decide +kernel)
private theorem p280294457 : Nat.Prime 280294457 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (2695139, 1)]) (.cons p2 (.cons p13 (.cons p2695139 .nil))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p64853 : Nat.Prime 64853 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (523, 1)]) (.cons p2 (.cons p31 (.cons p523 .nil))) (by decide +kernel)
private theorem p280294667 : Nat.Prime 280294667 :=
  certified_prime (a:=2) (f:=[(2, 1), (2161, 1), (64853, 1)]) (.cons p2 (.cons p2161 (.cons p64853 .nil))) (by decide +kernel)
private theorem row4184 : Covered 4184 4185 :=
  one (certified_pair (j:=4184) (d:=105) p280294457 p280294667 (by decide +kernel))
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p280428091 : Nat.Prime 280428091 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (271, 1), (2029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p271 (.cons p2029 .nil)))))) (by decide +kernel)
private theorem p1951 : Nat.Prime 1951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p280428937 : Nat.Prime 280428937 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (53, 1), (113, 1), (1951, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p113 (.cons p1951 .nil))))) (by decide +kernel)
private theorem row4185 : Covered 4185 4186 :=
  one (certified_pair (j:=4185) (d:=423) p280428091 p280428937 (by decide +kernel))
private theorem p1286981 : Nat.Prime 1286981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (229, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p281 .nil)))) (by decide +kernel)
private theorem p280561859 : Nat.Prime 280561859 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (1286981, 1)]) (.cons p2 (.cons p109 (.cons p1286981 .nil))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p280563137 : Nat.Prime 280563137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (641, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p641 (.cons p977 .nil)))) (by decide +kernel)
private theorem row4186 : Covered 4186 4187 :=
  one (certified_pair (j:=4186) (d:=639) p280561859 p280563137 (by decide +kernel))
private theorem p967919 : Nat.Prime 967919 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (47, 1), (1471, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p280696511 : Nat.Prime 280696511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (967919, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p967919 .nil)))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p280696517 : Nat.Prime 280696517 :=
  certified_prime (a:=2) (f:=[(2, 2), (8377, 2)]) (.cons p2 (.cons p8377 .nil)) (by decide +kernel)
private theorem row4187 : Covered 4187 4188 :=
  one (certified_pair (j:=4187) (d:=3) p280696511 p280696517 (by decide +kernel))
private theorem p592469 : Nat.Prime 592469 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (2029, 1)]) (.cons p2 (.cons p73 (.cons p2029 .nil))) (by decide +kernel)
private theorem p280830307 : Nat.Prime 280830307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (592469, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p592469 .nil)))) (by decide +kernel)
private theorem p139301 : Nat.Prime 139301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p199 .nil)))) (by decide +kernel)
private theorem p280830817 : Nat.Prime 280830817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (139301, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139301 .nil)))) (by decide +kernel)
private theorem row4188 : Covered 4188 4189 :=
  one (certified_pair (j:=4188) (d:=255) p280830307 p280830817 (by decide +kernel))
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p140482253 : Nat.Prime 140482253 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (109, 1), (14009, 1)]) (.cons p2 (.cons p23 (.cons p109 (.cons p14009 .nil)))) (by decide +kernel)
private theorem p280964507 : Nat.Prime 280964507 :=
  certified_prime (a:=2) (f:=[(2, 1), (140482253, 1)]) (.cons p2 (.cons p140482253 .nil)) (by decide +kernel)
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p79279 : Nat.Prime 79279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p181 .nil)))) (by decide +kernel)
private theorem p280964777 : Nat.Prime 280964777 :=
  certified_prime (a:=3) (f:=[(2, 3), (443, 1), (79279, 1)]) (.cons p2 (.cons p443 (.cons p79279 .nil))) (by decide +kernel)
private theorem row4189 : Covered 4189 4190 :=
  one (certified_pair (j:=4189) (d:=135) p280964507 p280964777 (by decide +kernel))
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p281098667 : Nat.Prime 281098667 :=
  certified_prime (a:=2) (f:=[(2, 1), (4003, 1), (35111, 1)]) (.cons p2 (.cons p4003 (.cons p35111 .nil))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p638861 : Nat.Prime 638861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (1879, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p281098841 : Nat.Prime 281098841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (638861, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p638861 .nil)))) (by decide +kernel)
private theorem row4190 : Covered 4190 4191 :=
  one (certified_pair (j:=4190) (d:=87) p281098667 p281098841 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p281232673 : Nat.Prime 281232673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (431, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p431 (.cons p971 .nil))))) (by decide +kernel)
private theorem p252001 : Nat.Prime 252001 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p46872187 : Nat.Prime 46872187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (252001, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p252001 .nil)))) (by decide +kernel)
private theorem p281233123 : Nat.Prime 281233123 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (46872187, 1)]) (.cons p2 (.cons p3 (.cons p46872187 .nil))) (by decide +kernel)
private theorem row4191 : Covered 4191 4192 :=
  one (certified_pair (j:=4191) (d:=225) p281232673 p281233123 (by decide +kernel))
private theorem p281367011 : Nat.Prime 281367011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 2), (41, 1), (1901, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p41 (.cons p1901 .nil))))) (by decide +kernel)
private theorem p281367137 : Nat.Prime 281367137 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (61, 2), (139, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p139 .nil)))) (by decide +kernel)
private theorem row4192 : Covered 4192 4193 :=
  one (certified_pair (j:=4192) (d:=63) p281367011 p281367137 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p9173 : Nat.Prime 9173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2293, 1)]) (.cons p2 (.cons p2293 .nil)) (by decide +kernel)
private theorem p140750513 : Nat.Prime 140750513 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (137, 1), (9173, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p9173 .nil)))) (by decide +kernel)
private theorem p281501027 : Nat.Prime 281501027 :=
  certified_prime (a:=2) (f:=[(2, 1), (140750513, 1)]) (.cons p2 (.cons p140750513 .nil)) (by decide +kernel)
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p7187 : Nat.Prime 7187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3593, 1)]) (.cons p2 (.cons p3593 .nil)) (by decide +kernel)
private theorem p258733 : Nat.Prime 258733 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7187, 1)]) (.cons p2 (.cons p3 (.cons p7187 .nil))) (by decide +kernel)
private theorem p8796923 : Nat.Prime 8796923 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (258733, 1)]) (.cons p2 (.cons p17 (.cons p258733 .nil))) (by decide +kernel)
private theorem p281501537 : Nat.Prime 281501537 :=
  certified_prime (a:=3) (f:=[(2, 5), (8796923, 1)]) (.cons p2 (.cons p8796923 .nil)) (by decide +kernel)
private theorem row4193 : Covered 4193 4194 :=
  one (certified_pair (j:=4193) (d:=255) p281501027 p281501537 (by decide +kernel))
private theorem p62753 : Nat.Prime 62753 :=
  certified_prime (a:=3) (f:=[(2, 5), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p23469623 : Nat.Prime 23469623 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (62753, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p62753 .nil)))) (by decide +kernel)
private theorem p281635477 : Nat.Prime 281635477 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23469623, 1)]) (.cons p2 (.cons p3 (.cons p23469623 .nil))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p281635567 : Nat.Prime 281635567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (1231, 1), (2243, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1231 (.cons p2243 .nil))))) (by decide +kernel)
private theorem row4194 : Covered 4194 4195 :=
  one (certified_pair (j:=4194) (d:=45) p281635477 p281635567 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p17610611 : Nat.Prime 17610611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (839, 1), (2099, 1)]) (.cons p2 (.cons p5 (.cons p839 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p140884889 : Nat.Prime 140884889 :=
  certified_prime (a:=3) (f:=[(2, 3), (17610611, 1)]) (.cons p2 (.cons p17610611 .nil)) (by decide +kernel)
private theorem p281769779 : Nat.Prime 281769779 :=
  certified_prime (a:=2) (f:=[(2, 1), (140884889, 1)]) (.cons p2 (.cons p140884889 .nil)) (by decide +kernel)
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p17610613 : Nat.Prime 17610613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1049, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p1049 (.cons p1399 .nil)))) (by decide +kernel)
private theorem p281769809 : Nat.Prime 281769809 :=
  certified_prime (a:=3) (f:=[(2, 4), (17610613, 1)]) (.cons p2 (.cons p17610613 .nil)) (by decide +kernel)
private theorem row4195 : Covered 4195 4196 :=
  one (certified_pair (j:=4195) (d:=15) p281769779 p281769809 (by decide +kernel))
private theorem p8389 : Nat.Prime 8389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p281903957 : Nat.Prime 281903957 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (271, 1), (8389, 1)]) (.cons p2 (.cons p31 (.cons p271 (.cons p8389 .nil)))) (by decide +kernel)
private theorem p79589 : Nat.Prime 79589 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (197, 1)]) (.cons p2 (.cons p101 (.cons p197 .nil))) (by decide +kernel)
private theorem p281904239 : Nat.Prime 281904239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (23, 1), (79589, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p79589 .nil))))) (by decide +kernel)
private theorem row4196 : Covered 4196 4197 :=
  one (certified_pair (j:=4196) (d:=141) p281903957 p281904239 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p282038329 : Nat.Prime 282038329 :=
  certified_prime (a:=35) (f:=[(2, 3), (3, 3), (11, 1), (13, 1), (23, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p23 (.cons p397 .nil)))))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p117223 : Nat.Prime 117223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p282038539 : Nat.Prime 282038539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (401, 1), (117223, 1)]) (.cons p2 (.cons p3 (.cons p401 (.cons p117223 .nil)))) (by decide +kernel)
private theorem row4197 : Covered 4197 4198 :=
  one (certified_pair (j:=4197) (d:=105) p282038329 p282038539 (by decide +kernel))
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p14423 : Nat.Prime 14423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7211, 1)]) (.cons p2 (.cons p7211 .nil)) (by decide +kernel)
private theorem p2105759 : Nat.Prime 2105759 :=
  certified_prime (a:=13) (f:=[(2, 1), (73, 1), (14423, 1)]) (.cons p2 (.cons p73 (.cons p14423 .nil))) (by decide +kernel)
private theorem p282171707 : Nat.Prime 282171707 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (2105759, 1)]) (.cons p2 (.cons p67 (.cons p2105759 .nil))) (by decide +kernel)
private theorem p35271737 : Nat.Prime 35271737 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (167, 1), (1553, 1)]) (.cons p2 (.cons p17 (.cons p167 (.cons p1553 .nil)))) (by decide +kernel)
private theorem p282173897 : Nat.Prime 282173897 :=
  certified_prime (a:=3) (f:=[(2, 3), (35271737, 1)]) (.cons p2 (.cons p35271737 .nil)) (by decide +kernel)
private theorem row4198 : Covered 4198 4199 :=
  one (certified_pair (j:=4198) (d:=1095) p282171707 p282173897 (by decide +kernel))
private theorem p5646131 : Nat.Prime 5646131 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (79, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 (.cons p1021 .nil))))) (by decide +kernel)
private theorem p282306551 : Nat.Prime 282306551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (5646131, 1)]) (.cons p2 (.cons p5 (.cons p5646131 .nil))) (by decide +kernel)
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p282307853 : Nat.Prime 282307853 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (449, 1), (8273, 1)]) (.cons p2 (.cons p19 (.cons p449 (.cons p8273 .nil)))) (by decide +kernel)
private theorem row4199 : Covered 4199 4200 :=
  one (certified_pair (j:=4199) (d:=651) p282306551 p282307853 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p282441571 : Nat.Prime 282441571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (433, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p433 (.cons p1279 .nil)))))) (by decide +kernel)
private theorem p282441697 : Nat.Prime 282441697 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (83, 1), (35447, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p35447 .nil)))) (by decide +kernel)
private theorem row4200 : Covered 4200 4201 :=
  one (certified_pair (j:=4200) (d:=63) p282441571 p282441697 (by decide +kernel))
private theorem p1031299 : Nat.Prime 1031299 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (29, 1), (5927, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p5927 .nil)))) (by decide +kernel)
private theorem p282575927 : Nat.Prime 282575927 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (1031299, 1)]) (.cons p2 (.cons p137 (.cons p1031299 .nil))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p905693 : Nat.Prime 905693 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (701, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p701 .nil)))) (by decide +kernel)
private theorem p5434159 : Nat.Prime 5434159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (905693, 1)]) (.cons p2 (.cons p3 (.cons p905693 .nil))) (by decide +kernel)
private theorem p282576269 : Nat.Prime 282576269 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (5434159, 1)]) (.cons p2 (.cons p13 (.cons p5434159 .nil))) (by decide +kernel)
private theorem row4201 : Covered 4201 4202 :=
  one (certified_pair (j:=4201) (d:=171) p282575927 p282576269 (by decide +kernel))
private theorem p70607 : Nat.Prime 70607 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (821, 1)]) (.cons p2 (.cons p43 (.cons p821 .nil))) (by decide +kernel)
private theorem p282710429 : Nat.Prime 282710429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (13, 1), (70607, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p70607 .nil))))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p11443 : Nat.Prime 11443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p282710759 : Nat.Prime 282710759 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (1123, 1), (11443, 1)]) (.cons p2 (.cons p11 (.cons p1123 (.cons p11443 .nil)))) (by decide +kernel)
private theorem row4202 : Covered 4202 4203 :=
  one (certified_pair (j:=4202) (d:=165) p282710429 p282710759 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p282844981 : Nat.Prime 282844981 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (11, 1), (17, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p2801 .nil)))))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p48449 : Nat.Prime 48449 :=
  certified_prime (a:=3) (f:=[(2, 6), (757, 1)]) (.cons p2 (.cons p757 .nil)) (by decide +kernel)
private theorem p282845263 : Nat.Prime 282845263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (139, 1), (48449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p48449 .nil))))) (by decide +kernel)
private theorem row4203 : Covered 4203 4204 :=
  one (certified_pair (j:=4203) (d:=141) p282844981 p282845263 (by decide +kernel))
private theorem p25609 : Nat.Prime 25609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p282979451 : Nat.Prime 282979451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (17, 1), (25609, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p25609 .nil))))) (by decide +kernel)
private theorem p9311 : Nat.Prime 9311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p282979913 : Nat.Prime 282979913 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (131, 1), (9311, 1)]) (.cons p2 (.cons p29 (.cons p131 (.cons p9311 .nil)))) (by decide +kernel)
private theorem row4204 : Covered 4204 4205 :=
  one (certified_pair (j:=4204) (d:=231) p282979451 p282979913 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p283114217 : Nat.Prime 283114217 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (197, 1), (2333, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p197 (.cons p2333 .nil))))) (by decide +kernel)
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p11311 : Nat.Prime 11311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p283114331 : Nat.Prime 283114331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2503, 1), (11311, 1)]) (.cons p2 (.cons p5 (.cons p2503 (.cons p11311 .nil)))) (by decide +kernel)
private theorem row4205 : Covered 4205 4206 :=
  one (certified_pair (j:=4205) (d:=57) p283114217 p283114331 (by decide +kernel))
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p283248397 : Nat.Prime 283248397 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (43, 1), (67, 1), (2731, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p67 (.cons p2731 .nil))))) (by decide +kernel)
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p9833 : Nat.Prime 9833 :=
  certified_prime (a:=3) (f:=[(2, 3), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p283249399 : Nat.Prime 283249399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4801, 1), (9833, 1)]) (.cons p2 (.cons p3 (.cons p4801 (.cons p9833 .nil)))) (by decide +kernel)
private theorem row4206 : Covered 4206 4207 :=
  one (certified_pair (j:=4206) (d:=501) p283248397 p283249399 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8069 : Nat.Prime 8069 :=
  certified_prime (a:=2) (f:=[(2, 2), (2017, 1)]) (.cons p2 (.cons p2017 .nil)) (by decide +kernel)
private theorem p283383281 : Nat.Prime 283383281 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (439, 1), (8069, 1)]) (.cons p2 (.cons p5 (.cons p439 (.cons p8069 .nil)))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p283383827 : Nat.Prime 283383827 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2683, 1), (4801, 1)]) (.cons p2 (.cons p11 (.cons p2683 (.cons p4801 .nil)))) (by decide +kernel)
private theorem row4207 : Covered 4207 4208 :=
  one (certified_pair (j:=4207) (d:=273) p283383281 p283383827 (by decide +kernel))
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p50287 : Nat.Prime 50287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p283518107 : Nat.Prime 283518107 :=
  certified_prime (a:=2) (f:=[(2, 1), (2819, 1), (50287, 1)]) (.cons p2 (.cons p2819 (.cons p50287 .nil))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p35439797 : Nat.Prime 35439797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (727, 1), (1741, 1)]) (.cons p2 (.cons p7 (.cons p727 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p283518377 : Nat.Prime 283518377 :=
  certified_prime (a:=3) (f:=[(2, 3), (35439797, 1)]) (.cons p2 (.cons p35439797 .nil)) (by decide +kernel)
private theorem row4208 : Covered 4208 4209 :=
  one (certified_pair (j:=4208) (d:=135) p283518107 p283518377 (by decide +kernel))
private theorem p283652791 : Nat.Prime 283652791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (31, 1), (89, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 (.cons p89 (.cons p149 .nil))))))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1688411 : Nat.Prime 1688411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1), (1549, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p3376823 : Nat.Prime 3376823 :=
  certified_prime (a:=5) (f:=[(2, 1), (1688411, 1)]) (.cons p2 (.cons p1688411 .nil)) (by decide +kernel)
private theorem p283653133 : Nat.Prime 283653133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (3376823, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3376823 .nil)))) (by decide +kernel)
private theorem row4209 : Covered 4209 4210 :=
  one (certified_pair (j:=4209) (d:=171) p283652791 p283653133 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p283787711 : Nat.Prime 283787711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (71, 1), (313, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p313 (.cons p1277 .nil))))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p8423 : Nat.Prime 8423 :=
  certified_prime (a:=5) (f:=[(2, 1), (4211, 1)]) (.cons p2 (.cons p4211 .nil)) (by decide +kernel)
private theorem p283787717 : Nat.Prime 283787717 :=
  certified_prime (a:=2) (f:=[(2, 2), (8423, 2)]) (.cons p2 (.cons p8423 .nil)) (by decide +kernel)
private theorem row4210 : Covered 4210 4211 :=
  one (certified_pair (j:=4210) (d:=3) p283787711 p283787717 (by decide +kernel))
private theorem p15619 : Nat.Prime 15619 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 .nil)))) (by decide +kernel)
private theorem p283922183 : Nat.Prime 283922183 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (149, 1), (15619, 1)]) (.cons p2 (.cons p61 (.cons p149 (.cons p15619 .nil)))) (by decide +kernel)
private theorem p5641 : Nat.Prime 5641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p12583 : Nat.Prime 12583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p283922813 : Nat.Prime 283922813 :=
  certified_prime (a:=2) (f:=[(2, 2), (5641, 1), (12583, 1)]) (.cons p2 (.cons p5641 (.cons p12583 .nil))) (by decide +kernel)
private theorem row4211 : Covered 4211 4212 :=
  one (certified_pair (j:=4211) (d:=315) p283922183 p283922813 (by decide +kernel))
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p284057017 : Nat.Prime 284057017 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 2), (2221, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p2221 .nil)))) (by decide +kernel)
private theorem p326503 : Nat.Prime 326503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p97 .nil))))) (by decide +kernel)
private theorem p284057611 : Nat.Prime 284057611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (326503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p326503 .nil))))) (by decide +kernel)
private theorem row4212 : Covered 4212 4213 :=
  one (certified_pair (j:=4212) (d:=297) p284057017 p284057611 (by decide +kernel))
private theorem p75583 : Nat.Prime 75583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p284192081 : Nat.Prime 284192081 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1), (75583, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p75583 .nil)))) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p175211 : Nat.Prime 175211 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (2503, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2503 .nil)))) (by decide +kernel)
private theorem p284192243 : Nat.Prime 284192243 :=
  certified_prime (a:=2) (f:=[(2, 1), (811, 1), (175211, 1)]) (.cons p2 (.cons p811 (.cons p175211 .nil))) (by decide +kernel)
private theorem row4213 : Covered 4213 4214 :=
  one (certified_pair (j:=4213) (d:=81) p284192081 p284192243 (by decide +kernel))
private theorem p394897 : Nat.Prime 394897 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p433 .nil)))) (by decide +kernel)
private theorem p2369383 : Nat.Prime 2369383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (394897, 1)]) (.cons p2 (.cons p3 (.cons p394897 .nil))) (by decide +kernel)
private theorem p28432597 : Nat.Prime 28432597 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (2369383, 1)]) (.cons p2 (.cons p3 (.cons p2369383 .nil))) (by decide +kernel)
private theorem p284325971 : Nat.Prime 284325971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (28432597, 1)]) (.cons p2 (.cons p5 (.cons p28432597 .nil))) (by decide +kernel)
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p284328113 : Nat.Prime 284328113 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (367, 1), (1181, 1)]) (.cons p2 (.cons p41 (.cons p367 (.cons p1181 .nil)))) (by decide +kernel)
private theorem row4214 : Covered 4214 4215 :=
  one (certified_pair (j:=4214) (d:=1071) p284325971 p284328113 (by decide +kernel))
private theorem p95393 : Nat.Prime 95393 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (271, 1)]) (.cons p2 (.cons p11 (.cons p271 .nil))) (by decide +kernel)
private theorem p284461927 : Nat.Prime 284461927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (95393, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p95393 .nil))))) (by decide +kernel)
private theorem p284461981 : Nat.Prime 284461981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (293, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p293 (.cons p1471 .nil)))))) (by decide +kernel)
private theorem row4215 : Covered 4215 4216 :=
  one (certified_pair (j:=4215) (d:=27) p284461927 p284461981 (by decide +kernel))
private theorem p56783 : Nat.Prime 56783 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p89 .nil)))) (by decide +kernel)
private theorem p284596397 : Nat.Prime 284596397 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (179, 1), (56783, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p56783 .nil)))) (by decide +kernel)
private theorem p126713 : Nat.Prime 126713 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (337, 1)]) (.cons p2 (.cons p47 (.cons p337 .nil))) (by decide +kernel)
private theorem p284597399 : Nat.Prime 284597399 :=
  certified_prime (a:=7) (f:=[(2, 1), (1123, 1), (126713, 1)]) (.cons p2 (.cons p1123 (.cons p126713 .nil))) (by decide +kernel)
private theorem row4216 : Covered 4216 4217 :=
  one (certified_pair (j:=4216) (d:=501) p284596397 p284597399 (by decide +kernel))
private theorem p13591 : Nat.Prime 13591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p284731451 : Nat.Prime 284731451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (419, 1), (13591, 1)]) (.cons p2 (.cons p5 (.cons p419 (.cons p13591 .nil)))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p35591537 : Nat.Prime 35591537 :=
  certified_prime (a:=3) (f:=[(2, 4), (419, 1), (5309, 1)]) (.cons p2 (.cons p419 (.cons p5309 .nil))) (by decide +kernel)
private theorem p284732297 : Nat.Prime 284732297 :=
  certified_prime (a:=3) (f:=[(2, 3), (35591537, 1)]) (.cons p2 (.cons p35591537 .nil)) (by decide +kernel)
private theorem row4217 : Covered 4217 4218 :=
  one (certified_pair (j:=4217) (d:=423) p284731451 p284732297 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p284866801 : Nat.Prime 284866801 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (277, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p277 (.cons p857 .nil))))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p284866963 : Nat.Prime 284866963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (1499, 1), (1667, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1499 (.cons p1667 .nil))))) (by decide +kernel)
private theorem row4218 : Covered 4218 4219 :=
  one (certified_pair (j:=4218) (d:=81) p284866801 p284866963 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p285000791 : Nat.Prime 285000791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (101, 1), (181, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p181 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p361679 : Nat.Prime 361679 :=
  certified_prime (a:=13) (f:=[(2, 1), (139, 1), (1301, 1)]) (.cons p2 (.cons p139 (.cons p1301 .nil))) (by decide +kernel)
private theorem p285003053 : Nat.Prime 285003053 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (361679, 1)]) (.cons p2 (.cons p197 (.cons p361679 .nil))) (by decide +kernel)
private theorem row4219 : Covered 4219 4220 :=
  one (certified_pair (j:=4219) (d:=1131) p285000791 p285003053 (by decide +kernel))
private theorem p29851 : Nat.Prime 29851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p71284189 : Nat.Prime 71284189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1), (29851, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p29851 .nil)))) (by decide +kernel)
private theorem p285136757 : Nat.Prime 285136757 :=
  certified_prime (a:=2) (f:=[(2, 2), (71284189, 1)]) (.cons p2 (.cons p71284189 .nil)) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p285137231 : Nat.Prime 285137231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (1151, 1), (3539, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1151 (.cons p3539 .nil))))) (by decide +kernel)
private theorem row4220 : Covered 4220 4221 :=
  one (certified_pair (j:=4220) (d:=237) p285136757 p285137231 (by decide +kernel))
private theorem p337201 : Nat.Prime 337201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p285272047 : Nat.Prime 285272047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (47, 1), (337201, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p337201 .nil)))) (by decide +kernel)
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p13163 : Nat.Prime 13163 :=
  certified_prime (a:=2) (f:=[(2, 1), (6581, 1)]) (.cons p2 (.cons p6581 .nil)) (by decide +kernel)
private theorem p78979 : Nat.Prime 78979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13163, 1)]) (.cons p2 (.cons p3 (.cons p13163 .nil))) (by decide +kernel)
private theorem p285272149 : Nat.Prime 285272149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (43, 1), (78979, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p78979 .nil))))) (by decide +kernel)
private theorem row4221 : Covered 4221 4222 :=
  one (certified_pair (j:=4221) (d:=51) p285272047 p285272149 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p18757 : Nat.Prime 18757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p450169 : Nat.Prime 450169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (18757, 1)]) (.cons p2 (.cons p3 (.cons p18757 .nil))) (by decide +kernel)
private theorem p285407147 : Nat.Prime 285407147 :=
  certified_prime (a:=2) (f:=[(2, 1), (317, 1), (450169, 1)]) (.cons p2 (.cons p317 (.cons p450169 .nil))) (by decide +kernel)
private theorem p9539 : Nat.Prime 9539 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (251, 1)]) (.cons p2 (.cons p19 (.cons p251 .nil))) (by decide +kernel)
private theorem p648653 : Nat.Prime 648653 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (9539, 1)]) (.cons p2 (.cons p17 (.cons p9539 .nil))) (by decide +kernel)
private theorem p285407321 : Nat.Prime 285407321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (648653, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p648653 .nil)))) (by decide +kernel)
private theorem row4222 : Covered 4222 4223 :=
  one (certified_pair (j:=4222) (d:=87) p285407147 p285407321 (by decide +kernel))
private theorem p270913 : Nat.Prime 270913 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p285542303 : Nat.Prime 285542303 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (31, 1), (270913, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p270913 .nil)))) (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p114217 : Nat.Prime 114217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4759, 1)]) (.cons p2 (.cons p3 (.cons p4759 .nil))) (by decide +kernel)
private theorem p285542501 : Nat.Prime 285542501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 4), (114217, 1)]) (.cons p2 (.cons p5 (.cons p114217 .nil))) (by decide +kernel)
private theorem row4223 : Covered 4223 4224 :=
  one (certified_pair (j:=4223) (d:=99) p285542303 p285542501 (by decide +kernel))
private theorem p285677281 : Nat.Prime 285677281 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 4), (5, 1), (7, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p67 .nil)))))) (by decide +kernel)
private theorem p231131 : Nat.Prime 231131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p797 .nil)))) (by decide +kernel)
private theorem p47612987 : Nat.Prime 47612987 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (231131, 1)]) (.cons p2 (.cons p103 (.cons p231131 .nil))) (by decide +kernel)
private theorem p285677923 : Nat.Prime 285677923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (47612987, 1)]) (.cons p2 (.cons p3 (.cons p47612987 .nil))) (by decide +kernel)
private theorem row4224 : Covered 4224 4225 :=
  one (certified_pair (j:=4224) (d:=321) p285677281 p285677923 (by decide +kernel))
private theorem p97547 : Nat.Prime 97547 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (151, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p151 .nil)))) (by decide +kernel)
private theorem p285812711 : Nat.Prime 285812711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (293, 1), (97547, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p97547 .nil)))) (by decide +kernel)
private theorem p62459 : Nat.Prime 62459 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (17, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p167 .nil)))) (by decide +kernel)
private theorem p499673 : Nat.Prime 499673 :=
  certified_prime (a:=3) (f:=[(2, 3), (62459, 1)]) (.cons p2 (.cons p62459 .nil)) (by decide +kernel)
private theorem p285812957 : Nat.Prime 285812957 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (499673, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p499673 .nil)))) (by decide +kernel)
private theorem row4225 : Covered 4225 4226 :=
  one (certified_pair (j:=4225) (d:=123) p285812711 p285812957 (by decide +kernel))
private theorem p8461 : Nat.Prime 8461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p285947957 : Nat.Prime 285947957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (71, 1), (8461, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p71 (.cons p8461 .nil))))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p206909 : Nat.Prime 206909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (173, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p173 .nil)))) (by decide +kernel)
private theorem p285948239 : Nat.Prime 285948239 :=
  certified_prime (a:=11) (f:=[(2, 1), (691, 1), (206909, 1)]) (.cons p2 (.cons p691 (.cons p206909 .nil))) (by decide +kernel)
private theorem row4226 : Covered 4226 4227 :=
  one (certified_pair (j:=4226) (d:=141) p285947957 p285948239 (by decide +kernel))
private theorem p25801 : Nat.Prime 25801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p154807 : Nat.Prime 154807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (25801, 1)]) (.cons p2 (.cons p3 (.cons p25801 .nil))) (by decide +kernel)
private theorem p286083337 : Nat.Prime 286083337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (154807, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p154807 .nil))))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p286083451 : Nat.Prime 286083451 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 2), (509, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p509 (.cons p1249 .nil))))) (by decide +kernel)
private theorem row4227 : Covered 4227 4228 :=
  one (certified_pair (j:=4227) (d:=57) p286083337 p286083451 (by decide +kernel))
private theorem p15901 : Nat.Prime 15901 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p477031 : Nat.Prime 477031 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (15901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15901 .nil)))) (by decide +kernel)
private theorem p2862187 : Nat.Prime 2862187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (477031, 1)]) (.cons p2 (.cons p3 (.cons p477031 .nil))) (by decide +kernel)
private theorem p286218701 : Nat.Prime 286218701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (2862187, 1)]) (.cons p2 (.cons p5 (.cons p2862187 .nil))) (by decide +kernel)
private theorem p131293 : Nat.Prime 131293 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 2), (7, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p521 .nil)))) (by decide +kernel)
private theorem p143109371 : Nat.Prime 143109371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1), (131293, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p131293 .nil)))) (by decide +kernel)
private theorem p286218743 : Nat.Prime 286218743 :=
  certified_prime (a:=5) (f:=[(2, 1), (143109371, 1)]) (.cons p2 (.cons p143109371 .nil)) (by decide +kernel)
private theorem row4228 : Covered 4228 4229 :=
  one (certified_pair (j:=4228) (d:=21) p286218701 p286218743 (by decide +kernel))
private theorem p102931 : Nat.Prime 102931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p73 .nil))))) (by decide +kernel)
private theorem p286354043 : Nat.Prime 286354043 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (107, 1), (102931, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p102931 .nil)))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p286354121 : Nat.Prime 286354121 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (17, 1), (29, 1), (1117, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p29 (.cons p1117 .nil)))))) (by decide +kernel)
private theorem row4229 : Covered 4229 4230 :=
  one (certified_pair (j:=4229) (d:=39) p286354043 p286354121 (by decide +kernel))
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p286489447 : Nat.Prime 286489447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (347, 1), (3719, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p347 (.cons p3719 .nil))))) (by decide +kernel)
private theorem p286489501 : Nat.Prime 286489501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (11, 1), (97, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p97 (.cons p179 .nil)))))) (by decide +kernel)
private theorem row4230 : Covered 4230 4231 :=
  one (certified_pair (j:=4230) (d:=27) p286489447 p286489501 (by decide +kernel))
private theorem p3257101 : Nat.Prime 3257101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p286624889 : Nat.Prime 286624889 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (3257101, 1)]) (.cons p2 (.cons p11 (.cons p3257101 .nil))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p286624907 : Nat.Prime 286624907 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1), (461, 1), (1061, 1)]) (.cons p2 (.cons p293 (.cons p461 (.cons p1061 .nil)))) (by decide +kernel)
private theorem row4231 : Covered 4231 4232 :=
  one (certified_pair (j:=4231) (d:=9) p286624889 p286624907 (by decide +kernel))
private theorem p18679 : Nat.Prime 18679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p286760009 : Nat.Prime 286760009 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (101, 1), (18679, 1)]) (.cons p2 (.cons p19 (.cons p101 (.cons p18679 .nil)))) (by decide +kernel)
private theorem p20482907 : Nat.Prime 20482907 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (163, 1), (757, 1)]) (.cons p2 (.cons p83 (.cons p163 (.cons p757 .nil)))) (by decide +kernel)
private theorem p286760699 : Nat.Prime 286760699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (20482907, 1)]) (.cons p2 (.cons p7 (.cons p20482907 .nil))) (by decide +kernel)
private theorem row4232 : Covered 4232 4233 :=
  one (certified_pair (j:=4232) (d:=345) p286760009 p286760699 (by decide +kernel))
private theorem p286895773 : Nat.Prime 286895773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (89, 1), (151, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p151 (.cons p593 .nil))))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p80363 : Nat.Prime 80363 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1747, 1)]) (.cons p2 (.cons p23 (.cons p1747 .nil))) (by decide +kernel)
private theorem p286895911 : Nat.Prime 286895911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1), (80363, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p80363 .nil)))))) (by decide +kernel)
private theorem row4233 : Covered 4233 4234 :=
  one (certified_pair (j:=4233) (d:=69) p286895773 p286895911 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p8442079 : Nat.Prime 8442079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (389, 1), (3617, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p3617 .nil)))) (by decide +kernel)
private theorem p287030687 : Nat.Prime 287030687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (8442079, 1)]) (.cons p2 (.cons p17 (.cons p8442079 .nil))) (by decide +kernel)
private theorem p47459 : Nat.Prime 47459 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (389, 1)]) (.cons p2 (.cons p61 (.cons p389 .nil))) (by decide +kernel)
private theorem p71758009 : Nat.Prime 71758009 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (7, 1), (47459, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47459 .nil)))) (by decide +kernel)
private theorem p287032037 : Nat.Prime 287032037 :=
  certified_prime (a:=2) (f:=[(2, 2), (71758009, 1)]) (.cons p2 (.cons p71758009 .nil)) (by decide +kernel)
private theorem row4234 : Covered 4234 4235 :=
  one (certified_pair (j:=4234) (d:=675) p287030687 p287032037 (by decide +kernel))
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p82757 : Nat.Prime 82757 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1217, 1)]) (.cons p2 (.cons p17 (.cons p1217 .nil))) (by decide +kernel)
private theorem p287166791 : Nat.Prime 287166791 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (347, 1), (82757, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p82757 .nil)))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p920407 : Nat.Prime 920407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (131, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p5522443 : Nat.Prime 5522443 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (920407, 1)]) (.cons p2 (.cons p3 (.cons p920407 .nil))) (by decide +kernel)
private theorem p287167037 : Nat.Prime 287167037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (5522443, 1)]) (.cons p2 (.cons p13 (.cons p5522443 .nil))) (by decide +kernel)
private theorem row4235 : Covered 4235 4236 :=
  one (certified_pair (j:=4235) (d:=123) p287166791 p287167037 (by decide +kernel))
private theorem p145987 : Nat.Prime 145987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p839 .nil)))) (by decide +kernel)
private theorem p287302417 : Nat.Prime 287302417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (41, 1), (145987, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p145987 .nil)))) (by decide +kernel)
private theorem p7369 : Nat.Prime 7369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p47883763 : Nat.Prime 47883763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 2), (7369, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p7369 .nil)))) (by decide +kernel)
private theorem p287302579 : Nat.Prime 287302579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47883763, 1)]) (.cons p2 (.cons p3 (.cons p47883763 .nil))) (by decide +kernel)
private theorem row4236 : Covered 4236 4237 :=
  one (certified_pair (j:=4236) (d:=81) p287302417 p287302579 (by decide +kernel))
private theorem p157933 : Nat.Prime 157933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (41, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p107 .nil)))) (by decide +kernel)
private theorem p11055311 : Nat.Prime 11055311 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (7, 1), (157933, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p157933 .nil)))) (by decide +kernel)
private theorem p287438087 : Nat.Prime 287438087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (11055311, 1)]) (.cons p2 (.cons p13 (.cons p11055311 .nil))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p45053 : Nat.Prime 45053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1609, 1)]) (.cons p2 (.cons p7 (.cons p1609 .nil))) (by decide +kernel)
private theorem p287438141 : Nat.Prime 287438141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (29, 1), (45053, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p45053 .nil))))) (by decide +kernel)
private theorem row4237 : Covered 4237 4238 :=
  one (certified_pair (j:=4237) (d:=27) p287438087 p287438141 (by decide +kernel))
private theorem p13879 : Nat.Prime 13879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p5135231 : Nat.Prime 5135231 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (37, 1), (13879, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p13879 .nil)))) (by decide +kernel)
private theorem p287572937 : Nat.Prime 287572937 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (5135231, 1)]) (.cons p2 (.cons p7 (.cons p5135231 .nil))) (by decide +kernel)
private theorem p165083 : Nat.Prime 165083 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (1399, 1)]) (.cons p2 (.cons p59 (.cons p1399 .nil))) (by decide +kernel)
private theorem p287574587 : Nat.Prime 287574587 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (67, 1), (165083, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p165083 .nil)))) (by decide +kernel)
private theorem row4238 : Covered 4238 4239 :=
  one (certified_pair (j:=4238) (d:=825) p287572937 p287574587 (by decide +kernel))
private theorem p287709211 : Nat.Prime 287709211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (311, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p311 (.cons p541 .nil)))))) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p196523 : Nat.Prime 196523 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (1013, 1)]) (.cons p2 (.cons p97 (.cons p1013 .nil))) (by decide +kernel)
private theorem p287709673 : Nat.Prime 287709673 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (61, 1), (196523, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p196523 .nil)))) (by decide +kernel)
private theorem row4239 : Covered 4239 4240 :=
  one (certified_pair (j:=4239) (d:=231) p287709211 p287709673 (by decide +kernel))
private theorem p1893713 : Nat.Prime 1893713 :=
  certified_prime (a:=3) (f:=[(2, 4), (71, 1), (1667, 1)]) (.cons p2 (.cons p71 (.cons p1667 .nil))) (by decide +kernel)
private theorem p287844377 : Nat.Prime 287844377 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (1893713, 1)]) (.cons p2 (.cons p19 (.cons p1893713 .nil))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p28784593 : Nat.Prime 28784593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (23, 1), (2897, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2897 .nil)))) (by decide +kernel)
private theorem p287845931 : Nat.Prime 287845931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (28784593, 1)]) (.cons p2 (.cons p5 (.cons p28784593 .nil))) (by decide +kernel)
private theorem row4240 : Covered 4240 4241 :=
  one (certified_pair (j:=4240) (d:=777) p287844377 p287845931 (by decide +kernel))
private theorem p86689 : Nat.Prime 86689 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p287980859 : Nat.Prime 287980859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1), (86689, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p86689 .nil)))) (by decide +kernel)
private theorem p12569 : Nat.Prime 12569 :=
  certified_prime (a:=3) (f:=[(2, 3), (1571, 1)]) (.cons p2 (.cons p1571 .nil)) (by decide +kernel)
private theorem p35997617 : Nat.Prime 35997617 :=
  certified_prime (a:=3) (f:=[(2, 4), (179, 1), (12569, 1)]) (.cons p2 (.cons p179 (.cons p12569 .nil))) (by decide +kernel)
private theorem p287980937 : Nat.Prime 287980937 :=
  certified_prime (a:=3) (f:=[(2, 3), (35997617, 1)]) (.cons p2 (.cons p35997617 .nil)) (by decide +kernel)
private theorem row4241 : Covered 4241 4242 :=
  one (certified_pair (j:=4241) (d:=39) p287980859 p287980937 (by decide +kernel))
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p14503 : Nat.Prime 14503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p2417 .nil))) (by decide +kernel)
private theorem p288116599 : Nat.Prime 288116599 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (43, 1), (14503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 (.cons p14503 .nil)))))) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p470779 : Nat.Prime 470779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1019 .nil))))) (by decide +kernel)
private theorem p288116749 : Nat.Prime 288116749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (470779, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p470779 .nil)))) (by decide +kernel)
private theorem row4242 : Covered 4242 4243 :=
  one (certified_pair (j:=4242) (d:=75) p288116599 p288116749 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p187909 : Nat.Prime 187909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p288252407 : Nat.Prime 288252407 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (59, 1), (187909, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p187909 .nil)))) (by decide +kernel)
private theorem p60761 : Nat.Prime 60761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p121523 : Nat.Prime 121523 :=
  certified_prime (a:=2) (f:=[(2, 1), (60761, 1)]) (.cons p2 (.cons p60761 .nil)) (by decide +kernel)
private theorem p288252557 : Nat.Prime 288252557 :=
  certified_prime (a:=2) (f:=[(2, 2), (593, 1), (121523, 1)]) (.cons p2 (.cons p593 (.cons p121523 .nil))) (by decide +kernel)
private theorem row4243 : Covered 4243 4244 :=
  one (certified_pair (j:=4243) (d:=75) p288252407 p288252557 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p7589159 : Nat.Prime 7589159 :=
  certified_prime (a:=7) (f:=[(2, 1), (1861, 1), (2039, 1)]) (.cons p2 (.cons p1861 (.cons p2039 .nil))) (by decide +kernel)
private theorem p288388043 : Nat.Prime 288388043 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (7589159, 1)]) (.cons p2 (.cons p19 (.cons p7589159 .nil))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p288388601 : Nat.Prime 288388601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (367, 1), (3929, 1)]) (.cons p2 (.cons p5 (.cons p367 (.cons p3929 .nil)))) (by decide +kernel)
private theorem row4244 : Covered 4244 4245 :=
  one (certified_pair (j:=4244) (d:=279) p288388043 p288388601 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2185789 : Nat.Prime 2185789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p571 .nil))))) (by decide +kernel)
private theorem p288524149 : Nat.Prime 288524149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (2185789, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2185789 .nil)))) (by decide +kernel)
private theorem p288524239 : Nat.Prime 288524239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (43, 1), (157, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p43 (.cons p157 (.cons p419 .nil)))))) (by decide +kernel)
private theorem row4245 : Covered 4245 4246 :=
  one (certified_pair (j:=4245) (d:=45) p288524149 p288524239 (by decide +kernel))
private theorem p3520243 : Nat.Prime 3520243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (23, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p773 .nil))))) (by decide +kernel)
private theorem p288659927 : Nat.Prime 288659927 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (3520243, 1)]) (.cons p2 (.cons p41 (.cons p3520243 .nil))) (by decide +kernel)
private theorem p925193 : Nat.Prime 925193 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (1061, 1)]) (.cons p2 (.cons p109 (.cons p1061 .nil))) (by decide +kernel)
private theorem p5551159 : Nat.Prime 5551159 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (925193, 1)]) (.cons p2 (.cons p3 (.cons p925193 .nil))) (by decide +kernel)
private theorem p288660269 : Nat.Prime 288660269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (5551159, 1)]) (.cons p2 (.cons p13 (.cons p5551159 .nil))) (by decide +kernel)
private theorem row4246 : Covered 4246 4247 :=
  one (certified_pair (j:=4246) (d:=171) p288659927 p288660269 (by decide +kernel))
private theorem p78691 : Nat.Prime 78691 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p61 .nil))))) (by decide +kernel)
private theorem p288795971 : Nat.Prime 288795971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (367, 1), (78691, 1)]) (.cons p2 (.cons p5 (.cons p367 (.cons p78691 .nil)))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p196193 : Nat.Prime 196193 :=
  certified_prime (a:=3) (f:=[(2, 5), (6131, 1)]) (.cons p2 (.cons p6131 .nil)) (by decide +kernel)
private theorem p288796097 : Nat.Prime 288796097 :=
  certified_prime (a:=3) (f:=[(2, 6), (23, 1), (196193, 1)]) (.cons p2 (.cons p23 (.cons p196193 .nil))) (by decide +kernel)
private theorem row4247 : Covered 4247 4248 :=
  one (certified_pair (j:=4247) (d:=63) p288795971 p288796097 (by decide +kernel))
private theorem p20023 : Nat.Prime 20023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p71 .nil)))) (by decide +kernel)
private theorem p288931891 : Nat.Prime 288931891 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1), (20023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p20023 .nil)))))) (by decide +kernel)
private theorem p288932113 : Nat.Prime 288932113 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1), (37, 1), (61, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p61 (.cons p127 .nil)))))) (by decide +kernel)
private theorem row4248 : Covered 4248 4249 :=
  one (certified_pair (j:=4248) (d:=111) p288931891 p288932113 (by decide +kernel))
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p203569 : Nat.Prime 203569 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (4241, 1)]) (.cons p2 (.cons p3 (.cons p4241 .nil))) (by decide +kernel)
private theorem p289067981 : Nat.Prime 289067981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (71, 1), (203569, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p203569 .nil)))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p2449729 : Nat.Prime 2449729 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (4253, 1)]) (.cons p2 (.cons p3 (.cons p4253 .nil))) (by decide +kernel)
private theorem p289068023 : Nat.Prime 289068023 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (2449729, 1)]) (.cons p2 (.cons p59 (.cons p2449729 .nil))) (by decide +kernel)
private theorem row4249 : Covered 4249 4250 :=
  one (certified_pair (j:=4249) (d:=21) p289067981 p289068023 (by decide +kernel))
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p289203797 : Nat.Prime 289203797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (191, 1), (3181, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p191 (.cons p3181 .nil))))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p77743 : Nat.Prime 77743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p617 .nil)))) (by decide +kernel)
private theorem p932917 : Nat.Prime 932917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (77743, 1)]) (.cons p2 (.cons p3 (.cons p77743 .nil))) (by decide +kernel)
private theorem p289204271 : Nat.Prime 289204271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (31, 1), (932917, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p932917 .nil)))) (by decide +kernel)
private theorem row4250 : Covered 4250 4251 :=
  one (certified_pair (j:=4250) (d:=237) p289203797 p289204271 (by decide +kernel))
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p289339723 : Nat.Prime 289339723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (181, 1), (4229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p4229 .nil))))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p289340473 : Nat.Prime 289340473 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (1693, 1), (7121, 1)]) (.cons p2 (.cons p3 (.cons p1693 (.cons p7121 .nil)))) (by decide +kernel)
private theorem row4251 : Covered 4251 4252 :=
  one (certified_pair (j:=4251) (d:=375) p289339723 p289340473 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p289476059 : Nat.Prime 289476059 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1543, 1), (4937, 1)]) (.cons p2 (.cons p19 (.cons p1543 (.cons p4937 .nil)))) (by decide +kernel)
private theorem p18461 : Nat.Prime 18461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p36923 : Nat.Prime 36923 :=
  certified_prime (a:=2) (f:=[(2, 1), (18461, 1)]) (.cons p2 (.cons p18461 .nil)) (by decide +kernel)
private theorem p36184541 : Nat.Prime 36184541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (36923, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p36923 .nil)))) (by decide +kernel)
private theorem p289476329 : Nat.Prime 289476329 :=
  certified_prime (a:=3) (f:=[(2, 3), (36184541, 1)]) (.cons p2 (.cons p36184541 .nil)) (by decide +kernel)
private theorem row4252 : Covered 4252 4253 :=
  one (certified_pair (j:=4252) (d:=135) p289476059 p289476329 (by decide +kernel))
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p44351 : Nat.Prime 44351 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (887, 1)]) (.cons p2 (.cons p5 (.cons p887 .nil))) (by decide +kernel)
private theorem p289612031 : Nat.Prime 289612031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (653, 1), (44351, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p44351 .nil)))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p289612613 : Nat.Prime 289612613 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1291, 1), (3299, 1)]) (.cons p2 (.cons p17 (.cons p1291 (.cons p3299 .nil)))) (by decide +kernel)
private theorem row4253 : Covered 4253 4254 :=
  one (certified_pair (j:=4253) (d:=291) p289612031 p289612613 (by decide +kernel))
private theorem p20231 : Nat.Prime 20231 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (7, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p289748383 : Nat.Prime 289748383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (31, 1), (20231, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 (.cons p20231 .nil)))))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p289748581 : Nat.Prime 289748581 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (443, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p443 (.cons p991 .nil)))))) (by decide +kernel)
private theorem row4254 : Covered 4254 4255 :=
  one (certified_pair (j:=4254) (d:=99) p289748383 p289748581 (by decide +kernel))
private theorem p3370751 : Nat.Prime 3370751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 3), (97, 1), (139, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p139 .nil)))) (by decide +kernel)
private theorem p289884587 : Nat.Prime 289884587 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (3370751, 1)]) (.cons p2 (.cons p43 (.cons p3370751 .nil))) (by decide +kernel)
private theorem p16069 : Nat.Prime 16069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p289884761 : Nat.Prime 289884761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (41, 1), (16069, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p16069 .nil))))) (by decide +kernel)
private theorem row4255 : Covered 4255 4256 :=
  one (certified_pair (j:=4255) (d:=87) p289884587 p289884761 (by decide +kernel))
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p290020667 : Nat.Prime 290020667 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (2063, 1), (5407, 1)]) (.cons p2 (.cons p13 (.cons p2063 (.cons p5407 .nil)))) (by decide +kernel)
private theorem p7309 : Nat.Prime 7309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p36252641 : Nat.Prime 36252641 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (31, 1), (7309, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p7309 .nil)))) (by decide +kernel)
private theorem p290021129 : Nat.Prime 290021129 :=
  certified_prime (a:=3) (f:=[(2, 3), (36252641, 1)]) (.cons p2 (.cons p36252641 .nil)) (by decide +kernel)
private theorem row4256 : Covered 4256 4257 :=
  one (certified_pair (j:=4256) (d:=231) p290020667 p290021129 (by decide +kernel))
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p16903 : Nat.Prime 16903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p290156899 : Nat.Prime 290156899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2861, 1), (16903, 1)]) (.cons p2 (.cons p3 (.cons p2861 (.cons p16903 .nil)))) (by decide +kernel)
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p290157409 : Nat.Prime 290157409 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (127, 1), (7933, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p7933 .nil)))) (by decide +kernel)
private theorem row4257 : Covered 4257 4258 :=
  one (certified_pair (j:=4257) (d:=255) p290156899 p290157409 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p290293151 : Nat.Prime 290293151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (47, 1), (2521, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p2521 .nil))))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p20323 : Nat.Prime 20323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1129, 1)]) (.cons p2 (.cons p3 (.cons p1129 .nil))) (by decide +kernel)
private theorem p290293733 : Nat.Prime 290293733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3571, 1), (20323, 1)]) (.cons p2 (.cons p3571 (.cons p20323 .nil))) (by decide +kernel)
private theorem row4258 : Covered 4258 4259 :=
  one (certified_pair (j:=4258) (d:=291) p290293151 p290293733 (by decide +kernel))
private theorem p21067 : Nat.Prime 21067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p3511 .nil))) (by decide +kernel)
private theorem p290429663 : Nat.Prime 290429663 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (113, 1), (21067, 1)]) (.cons p2 (.cons p61 (.cons p113 (.cons p21067 .nil)))) (by decide +kernel)
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p290429861 : Nat.Prime 290429861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (59, 1), (5023, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p5023 .nil))))) (by decide +kernel)
private theorem row4259 : Covered 4259 4260 :=
  one (certified_pair (j:=4259) (d:=99) p290429663 p290429861 (by decide +kernel))
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p290565571 : Nat.Prime 290565571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (83, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p83 (.cons p1913 .nil)))))) (by decide +kernel)
private theorem p21019 : Nat.Prime 21019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p113 .nil)))) (by decide +kernel)
private theorem p290566657 : Nat.Prime 290566657 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 3), (21019, 1)]) (.cons p2 (.cons p3 (.cons p21019 .nil))) (by decide +kernel)
private theorem row4260 : Covered 4260 4261 :=
  one (certified_pair (j:=4260) (d:=543) p290565571 p290566657 (by decide +kernel))
private theorem p2382803 : Nat.Prime 2382803 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (103, 1), (269, 1)]) (.cons p2 (.cons p43 (.cons p103 (.cons p269 .nil)))) (by decide +kernel)
private theorem p290701967 : Nat.Prime 290701967 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (2382803, 1)]) (.cons p2 (.cons p61 (.cons p2382803 .nil))) (by decide +kernel)
private theorem p943841 : Nat.Prime 943841 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (17, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p347 .nil)))) (by decide +kernel)
private theorem p290703029 : Nat.Prime 290703029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (943841, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p943841 .nil)))) (by decide +kernel)
private theorem row4261 : Covered 4261 4262 :=
  one (certified_pair (j:=4261) (d:=531) p290701967 p290703029 (by decide +kernel))
private theorem p8009 : Nat.Prime 8009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p290838827 : Nat.Prime 290838827 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (271, 1), (8009, 1)]) (.cons p2 (.cons p67 (.cons p271 (.cons p8009 .nil)))) (by decide +kernel)
private theorem p48473 : Nat.Prime 48473 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p290839 : Nat.Prime 290839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (48473, 1)]) (.cons p2 (.cons p3 (.cons p48473 .nil))) (by decide +kernel)
private theorem p290839001 : Nat.Prime 290839001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (290839, 1)]) (.cons p2 (.cons p5 (.cons p290839 .nil))) (by decide +kernel)
private theorem row4262 : Covered 4262 4263 :=
  one (certified_pair (j:=4262) (d:=87) p290838827 p290839001 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p242479 : Nat.Prime 242479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p709 .nil)))) (by decide +kernel)
private theorem p2424791 : Nat.Prime 2424791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (242479, 1)]) (.cons p2 (.cons p5 (.cons p242479 .nil))) (by decide +kernel)
private theorem p290974921 : Nat.Prime 290974921 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (2424791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2424791 .nil)))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p47221 : Nat.Prime 47221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p787 .nil)))) (by decide +kernel)
private theorem p290975803 : Nat.Prime 290975803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1), (47221, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 (.cons p47221 .nil))))) (by decide +kernel)
private theorem row4263 : Covered 4263 4264 :=
  one (certified_pair (j:=4263) (d:=441) p290974921 p290975803 (by decide +kernel))
private theorem p8537 : Nat.Prime 8537 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p97 .nil))) (by decide +kernel)
private theorem p291111701 : Nat.Prime 291111701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (31, 1), (8537, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 (.cons p8537 .nil))))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p49627 : Nat.Prime 49627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (919, 1)]) (.cons p2 (.cons p3 (.cons p919 .nil))) (by decide +kernel)
private theorem p291111983 : Nat.Prime 291111983 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (419, 1), (49627, 1)]) (.cons p2 (.cons p7 (.cons p419 (.cons p49627 .nil)))) (by decide +kernel)
private theorem row4264 : Covered 4264 4265 :=
  one (certified_pair (j:=4264) (d:=141) p291111701 p291111983 (by decide +kernel))
private theorem p94561 : Nat.Prime 94561 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p2647709 : Nat.Prime 2647709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (94561, 1)]) (.cons p2 (.cons p7 (.cons p94561 .nil))) (by decide +kernel)
private theorem p291247991 : Nat.Prime 291247991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (2647709, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2647709 .nil)))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p63647 : Nat.Prime 63647 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (263, 1)]) (.cons p2 (.cons p11 (.cons p263 .nil))) (by decide +kernel)
private theorem p6619289 : Nat.Prime 6619289 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (63647, 1)]) (.cons p2 (.cons p13 (.cons p63647 .nil))) (by decide +kernel)
private theorem p291248717 : Nat.Prime 291248717 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (6619289, 1)]) (.cons p2 (.cons p11 (.cons p6619289 .nil))) (by decide +kernel)
private theorem row4265 : Covered 4265 4266 :=
  one (certified_pair (j:=4265) (d:=363) p291247991 p291248717 (by decide +kernel))
private theorem p57269 : Nat.Prime 57269 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (139, 1)]) (.cons p2 (.cons p103 (.cons p139 .nil))) (by decide +kernel)
private theorem p291384673 : Nat.Prime 291384673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (53, 1), (57269, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p57269 .nil)))) (by decide +kernel)
private theorem p63649 : Nat.Prime 63649 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p291385123 : Nat.Prime 291385123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (109, 1), (63649, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 (.cons p63649 .nil))))) (by decide +kernel)
private theorem row4266 : Covered 4266 4267 :=
  one (certified_pair (j:=4266) (d:=225) p291384673 p291385123 (by decide +kernel))
private theorem p560617 : Nat.Prime 560617 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (7, 1), (47, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p71 .nil))))) (by decide +kernel)
private theorem p291520841 : Nat.Prime 291520841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (560617, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p560617 .nil)))) (by decide +kernel)
private theorem p516883 : Nat.Prime 516883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (277, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p311 .nil)))) (by decide +kernel)
private theorem p3101299 : Nat.Prime 3101299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (516883, 1)]) (.cons p2 (.cons p3 (.cons p516883 .nil))) (by decide +kernel)
private theorem p291522107 : Nat.Prime 291522107 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (3101299, 1)]) (.cons p2 (.cons p47 (.cons p3101299 .nil))) (by decide +kernel)
private theorem row4267 : Covered 4267 4268 :=
  one (certified_pair (j:=4267) (d:=633) p291520841 p291522107 (by decide +kernel))
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p68917 : Nat.Prime 68917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (5743, 1)]) (.cons p2 (.cons p3 (.cons p5743 .nil))) (by decide +kernel)
private theorem p275669 : Nat.Prime 275669 :=
  certified_prime (a:=2) (f:=[(2, 2), (68917, 1)]) (.cons p2 (.cons p68917 .nil)) (by decide +kernel)
private theorem p291657803 : Nat.Prime 291657803 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 2), (275669, 1)]) (.cons p2 (.cons p23 (.cons p275669 .nil))) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p291658361 : Nat.Prime 291658361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (19, 1), (73, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p73 (.cons p751 .nil)))))) (by decide +kernel)
private theorem row4268 : Covered 4268 4269 :=
  one (certified_pair (j:=4268) (d:=279) p291657803 p291658361 (by decide +kernel))
private theorem p29983 : Nat.Prime 29983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p263 .nil)))) (by decide +kernel)
private theorem p291794557 : Nat.Prime 291794557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (811, 1), (29983, 1)]) (.cons p2 (.cons p3 (.cons p811 (.cons p29983 .nil)))) (by decide +kernel)
private theorem p600401 : Nat.Prime 600401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (19, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p291794887 : Nat.Prime 291794887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (600401, 1)]) (.cons p2 (.cons p3 (.cons p600401 .nil))) (by decide +kernel)
private theorem row4269 : Covered 4269 4270 :=
  one (certified_pair (j:=4269) (d:=165) p291794557 p291794887 (by decide +kernel))
private theorem p291931391 : Nat.Prime 291931391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (1181, 1), (1301, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1181 (.cons p1301 .nil))))) (by decide +kernel)
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8543 : Nat.Prime 8543 :=
  certified_prime (a:=5) (f:=[(2, 1), (4271, 1)]) (.cons p2 (.cons p4271 .nil)) (by decide +kernel)
private theorem p291931397 : Nat.Prime 291931397 :=
  certified_prime (a:=2) (f:=[(2, 2), (8543, 2)]) (.cons p2 (.cons p8543 .nil)) (by decide +kernel)
private theorem row4270 : Covered 4270 4271 :=
  one (certified_pair (j:=4270) (d:=3) p291931391 p291931397 (by decide +kernel))
private theorem p52267 : Nat.Prime 52267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p281 .nil)))) (by decide +kernel)
private theorem p146033999 : Nat.Prime 146033999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (127, 1), (52267, 1)]) (.cons p2 (.cons p11 (.cons p127 (.cons p52267 .nil)))) (by decide +kernel)
private theorem p292067999 : Nat.Prime 292067999 :=
  certified_prime (a:=11) (f:=[(2, 1), (146033999, 1)]) (.cons p2 (.cons p146033999 .nil)) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p292068197 : Nat.Prime 292068197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2287, 1), (4561, 1)]) (.cons p2 (.cons p7 (.cons p2287 (.cons p4561 .nil)))) (by decide +kernel)
private theorem row4271 : Covered 4271 4272 :=
  one (certified_pair (j:=4271) (d:=99) p292067999 p292068197 (by decide +kernel))
private theorem p8887 : Nat.Prime 8887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p1481 .nil))) (by decide +kernel)
private theorem p2435039 : Nat.Prime 2435039 :=
  certified_prime (a:=17) (f:=[(2, 1), (137, 1), (8887, 1)]) (.cons p2 (.cons p137 (.cons p8887 .nil))) (by decide +kernel)
private theorem p292204681 : Nat.Prime 292204681 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (2435039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2435039 .nil)))) (by decide +kernel)
private theorem p20233 : Nat.Prime 20233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p292204987 : Nat.Prime 292204987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (83, 1), (20233, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p83 (.cons p20233 .nil))))) (by decide +kernel)
private theorem row4272 : Covered 4272 4273 :=
  one (certified_pair (j:=4272) (d:=153) p292204681 p292204987 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p63059 : Nat.Prime 63059 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (769, 1)]) (.cons p2 (.cons p41 (.cons p769 .nil))) (by decide +kernel)
private theorem p146170763 : Nat.Prime 146170763 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (61, 1), (63059, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p63059 .nil)))) (by decide +kernel)
private theorem p292341527 : Nat.Prime 292341527 :=
  certified_prime (a:=5) (f:=[(2, 1), (146170763, 1)]) (.cons p2 (.cons p146170763 .nil)) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p292341677 : Nat.Prime 292341677 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (241, 1), (1451, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p241 (.cons p1451 .nil))))) (by decide +kernel)
private theorem row4273 : Covered 4273 4274 :=
  one (certified_pair (j:=4273) (d:=75) p292341527 p292341677 (by decide +kernel))
private theorem p28901 : Nat.Prime 28901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 2)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p14623907 : Nat.Prime 14623907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (28901, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p28901 .nil)))) (by decide +kernel)
private theorem p292478141 : Nat.Prime 292478141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (14623907, 1)]) (.cons p2 (.cons p5 (.cons p14623907 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p67829 : Nat.Prime 67829 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (547, 1)]) (.cons p2 (.cons p31 (.cons p547 .nil))) (by decide +kernel)
private theorem p20891333 : Nat.Prime 20891333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (67829, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p67829 .nil)))) (by decide +kernel)
private theorem p292478663 : Nat.Prime 292478663 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (20891333, 1)]) (.cons p2 (.cons p7 (.cons p20891333 .nil))) (by decide +kernel)
private theorem row4274 : Covered 4274 4275 :=
  one (certified_pair (j:=4274) (d:=261) p292478141 p292478663 (by decide +kernel))
private theorem p312623 : Nat.Prime 312623 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (2333, 1)]) (.cons p2 (.cons p67 (.cons p2333 .nil))) (by decide +kernel)
private theorem p3751477 : Nat.Prime 3751477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (312623, 1)]) (.cons p2 (.cons p3 (.cons p312623 .nil))) (by decide +kernel)
private theorem p292615207 : Nat.Prime 292615207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (3751477, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3751477 .nil)))) (by decide +kernel)
private theorem p99529 : Nat.Prime 99529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p292615261 : Nat.Prime 292615261 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (99529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p99529 .nil))))) (by decide +kernel)
private theorem row4275 : Covered 4275 4276 :=
  one (certified_pair (j:=4275) (d:=27) p292615207 p292615261 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p292751999 : Nat.Prime 292751999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 2), (43, 1), (4019, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 (.cons p4019 .nil))))) (by decide +kernel)
private theorem p84221 : Nat.Prime 84221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4211, 1)]) (.cons p2 (.cons p5 (.cons p4211 .nil))) (by decide +kernel)
private theorem p292752197 : Nat.Prime 292752197 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (79, 1), (84221, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p84221 .nil)))) (by decide +kernel)
private theorem row4276 : Covered 4276 4277 :=
  one (certified_pair (j:=4276) (d:=99) p292751999 p292752197 (by decide +kernel))
private theorem p35753 : Nat.Prime 35753 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (109, 1)]) (.cons p2 (.cons p41 (.cons p109 .nil))) (by decide +kernel)
private theorem p292888577 : Nat.Prime 292888577 :=
  certified_prime (a:=3) (f:=[(2, 13), (35753, 1)]) (.cons p2 (.cons p35753 .nil)) (by decide +kernel)
private theorem p3271 : Nat.Prime 3271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p71963 : Nat.Prime 71963 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3271, 1)]) (.cons p2 (.cons p11 (.cons p3271 .nil))) (by decide +kernel)
private theorem p292889411 : Nat.Prime 292889411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (37, 1), (71963, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p71963 .nil))))) (by decide +kernel)
private theorem row4277 : Covered 4277 4278 :=
  one (certified_pair (j:=4277) (d:=417) p292888577 p292889411 (by decide +kernel))
private theorem p8429 : Nat.Prime 8429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p293025757 : Nat.Prime 293025757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2897, 1), (8429, 1)]) (.cons p2 (.cons p3 (.cons p2897 (.cons p8429 .nil)))) (by decide +kernel)
private theorem p1808803 : Nat.Prime 1808803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (317, 2)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p293026087 : Nat.Prime 293026087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (1808803, 1)]) (.cons p2 (.cons p3 (.cons p1808803 .nil))) (by decide +kernel)
private theorem row4278 : Covered 4278 4279 :=
  one (certified_pair (j:=4278) (d:=165) p293025757 p293026087 (by decide +kernel))
private theorem p1069933 : Nat.Prime 1069933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (163, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p547 .nil)))) (by decide +kernel)
private theorem p293161643 : Nat.Prime 293161643 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (1069933, 1)]) (.cons p2 (.cons p137 (.cons p1069933 .nil))) (by decide +kernel)
private theorem p7329103 : Nat.Prime 7329103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (293, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p293 (.cons p379 .nil))))) (by decide +kernel)
private theorem p293164121 : Nat.Prime 293164121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7329103, 1)]) (.cons p2 (.cons p5 (.cons p7329103 .nil))) (by decide +kernel)
private theorem row4279 : Covered 4279 4280 :=
  one (certified_pair (j:=4279) (d:=1239) p293161643 p293164121 (by decide +kernel))
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p14664983 : Nat.Prime 14664983 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (181, 1), (2383, 1)]) (.cons p2 (.cons p17 (.cons p181 (.cons p2383 .nil)))) (by decide +kernel)
private theorem p293299661 : Nat.Prime 293299661 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (14664983, 1)]) (.cons p2 (.cons p5 (.cons p14664983 .nil))) (by decide +kernel)
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p19603 : Nat.Prime 19603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p293300087 : Nat.Prime 293300087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7481, 1), (19603, 1)]) (.cons p2 (.cons p7481 (.cons p19603 .nil))) (by decide +kernel)
private theorem row4280 : Covered 4280 4281 :=
  one (certified_pair (j:=4280) (d:=213) p293299661 p293300087 (by decide +kernel))
private theorem p1063177 : Nat.Prime 1063177 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (31, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p293436853 : Nat.Prime 293436853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (1063177, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1063177 .nil)))) (by decide +kernel)
private theorem p48906157 : Nat.Prime 48906157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (37, 2), (229, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p229 .nil))))) (by decide +kernel)
private theorem p293436943 : Nat.Prime 293436943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (48906157, 1)]) (.cons p2 (.cons p3 (.cons p48906157 .nil))) (by decide +kernel)
private theorem row4281 : Covered 4281 4282 :=
  one (certified_pair (j:=4281) (d:=45) p293436853 p293436943 (by decide +kernel))
private theorem p36696731 : Nat.Prime 36696731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (23, 2), (991, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p991 .nil))))) (by decide +kernel)
private theorem p293573849 : Nat.Prime 293573849 :=
  certified_prime (a:=3) (f:=[(2, 3), (36696731, 1)]) (.cons p2 (.cons p36696731 .nil)) (by decide +kernel)
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p293574059 : Nat.Prime 293574059 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (457, 1), (8681, 1)]) (.cons p2 (.cons p37 (.cons p457 (.cons p8681 .nil)))) (by decide +kernel)
private theorem row4282 : Covered 4282 4283 :=
  one (certified_pair (j:=4282) (d:=105) p293573849 p293574059 (by decide +kernel))
private theorem p31541 : Nat.Prime 31541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p378493 : Nat.Prime 378493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31541, 1)]) (.cons p2 (.cons p3 (.cons p31541 .nil))) (by decide +kernel)
private theorem p1513973 : Nat.Prime 1513973 :=
  certified_prime (a:=2) (f:=[(2, 2), (378493, 1)]) (.cons p2 (.cons p378493 .nil)) (by decide +kernel)
private theorem p293710763 : Nat.Prime 293710763 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (1513973, 1)]) (.cons p2 (.cons p97 (.cons p1513973 .nil))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p293711321 : Nat.Prime 293711321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (587, 1), (1787, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p587 (.cons p1787 .nil))))) (by decide +kernel)
private theorem row4283 : Covered 4283 4284 :=
  one (certified_pair (j:=4283) (d:=279) p293710763 p293711321 (by decide +kernel))
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p24487343 : Nat.Prime 24487343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (593, 1), (1877, 1)]) (.cons p2 (.cons p11 (.cons p593 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p48974687 : Nat.Prime 48974687 :=
  certified_prime (a:=5) (f:=[(2, 1), (24487343, 1)]) (.cons p2 (.cons p24487343 .nil)) (by decide +kernel)
private theorem p293848123 : Nat.Prime 293848123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (48974687, 1)]) (.cons p2 (.cons p3 (.cons p48974687 .nil))) (by decide +kernel)
private theorem p163249 : Nat.Prime 163249 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p179 .nil)))) (by decide +kernel)
private theorem p293848201 : Nat.Prime 293848201 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 2), (163249, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163249 .nil)))) (by decide +kernel)
private theorem row4284 : Covered 4284 4285 :=
  one (certified_pair (j:=4284) (d:=39) p293848123 p293848201 (by decide +kernel))
private theorem p146407 : Nat.Prime 146407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (1877, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p293985257 : Nat.Prime 293985257 :=
  certified_prime (a:=3) (f:=[(2, 3), (251, 1), (146407, 1)]) (.cons p2 (.cons p251 (.cons p146407 .nil))) (by decide +kernel)
private theorem p2857 : Nat.Prime 2857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4199791 : Nat.Prime 4199791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (2857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2857 .nil))))) (by decide +kernel)
private theorem p293985371 : Nat.Prime 293985371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (4199791, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4199791 .nil)))) (by decide +kernel)
private theorem row4285 : Covered 4285 4286 :=
  one (certified_pair (j:=4285) (d:=57) p293985257 p293985371 (by decide +kernel))
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p294122303 : Nat.Prime 294122303 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (251, 1), (5801, 1)]) (.cons p2 (.cons p101 (.cons p251 (.cons p5801 .nil)))) (by decide +kernel)
private theorem p19391 : Nat.Prime 19391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p73530673 : Nat.Prime 73530673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1), (19391, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p19391 .nil)))) (by decide +kernel)
private theorem p294122693 : Nat.Prime 294122693 :=
  certified_prime (a:=2) (f:=[(2, 2), (73530673, 1)]) (.cons p2 (.cons p73530673 .nil)) (by decide +kernel)
private theorem row4286 : Covered 4286 4287 :=
  one (certified_pair (j:=4286) (d:=195) p294122303 p294122693 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p294259597 : Nat.Prime 294259597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (1087, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1087 (.cons p1327 .nil))))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p9808661 : Nat.Prime 9808661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 2), (1697, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1697 .nil)))) (by decide +kernel)
private theorem p294259831 : Nat.Prime 294259831 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (9808661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9808661 .nil)))) (by decide +kernel)
private theorem row4287 : Covered 4287 4288 :=
  one (certified_pair (j:=4287) (d:=117) p294259597 p294259831 (by decide +kernel))
private theorem p296771 : Nat.Prime 296771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p503 .nil)))) (by decide +kernel)
private theorem p294396833 : Nat.Prime 294396833 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (296771, 1)]) (.cons p2 (.cons p31 (.cons p296771 .nil))) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p2264593 : Nat.Prime 2264593 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (4289, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4289 .nil)))) (by decide +kernel)
private theorem p294397091 : Nat.Prime 294397091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (2264593, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2264593 .nil)))) (by decide +kernel)
private theorem row4288 : Covered 4288 4289 :=
  one (certified_pair (j:=4288) (d:=129) p294396833 p294397091 (by decide +kernel))
private theorem p10093 : Nat.Prime 10093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p14591 : Nat.Prime 14591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1459, 1)]) (.cons p2 (.cons p5 (.cons p1459 .nil))) (by decide +kernel)
private theorem p294533927 : Nat.Prime 294533927 :=
  certified_prime (a:=5) (f:=[(2, 1), (10093, 1), (14591, 1)]) (.cons p2 (.cons p10093 (.cons p14591 .nil))) (by decide +kernel)
private theorem p9439 : Nat.Prime 9439 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p294534557 : Nat.Prime 294534557 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (269, 1), (9439, 1)]) (.cons p2 (.cons p29 (.cons p269 (.cons p9439 .nil)))) (by decide +kernel)
private theorem row4289 : Covered 4289 4290 :=
  one (certified_pair (j:=4289) (d:=315) p294533927 p294534557 (by decide +kernel))
private theorem p294671431 : Nat.Prime 294671431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (31, 2), (3407, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p3407 .nil))))) (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p294671677 : Nat.Prime 294671677 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (23, 1), (4831, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p23 (.cons p4831 .nil)))))) (by decide +kernel)
private theorem row4290 : Covered 4290 4291 :=
  one (certified_pair (j:=4290) (d:=123) p294671431 p294671677 (by decide +kernel))
private theorem p541927 : Nat.Prime 541927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p294808289 : Nat.Prime 294808289 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (541927, 1)]) (.cons p2 (.cons p17 (.cons p541927 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p121621 : Nat.Prime 121621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2027 .nil)))) (by decide +kernel)
private theorem p1459453 : Nat.Prime 1459453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (121621, 1)]) (.cons p2 (.cons p3 (.cons p121621 .nil))) (by decide +kernel)
private theorem p294809507 : Nat.Prime 294809507 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (1459453, 1)]) (.cons p2 (.cons p101 (.cons p1459453 .nil))) (by decide +kernel)
private theorem row4291 : Covered 4291 4292 :=
  one (certified_pair (j:=4291) (d:=609) p294808289 p294809507 (by decide +kernel))
private theorem p10459 : Nat.Prime 10459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p125509 : Nat.Prime 125509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10459, 1)]) (.cons p2 (.cons p3 (.cons p10459 .nil))) (by decide +kernel)
private theorem p294946151 : Nat.Prime 294946151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1), (125509, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p125509 .nil)))) (by decide +kernel)
private theorem p32369 : Nat.Prime 32369 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p4337447 : Nat.Prime 4337447 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (32369, 1)]) (.cons p2 (.cons p67 (.cons p32369 .nil))) (by decide +kernel)
private theorem p294946397 : Nat.Prime 294946397 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (4337447, 1)]) (.cons p2 (.cons p17 (.cons p4337447 .nil))) (by decide +kernel)
private theorem row4292 : Covered 4292 4293 :=
  one (certified_pair (j:=4292) (d:=123) p294946151 p294946397 (by decide +kernel))
private theorem p6133 : Nat.Prime 6133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p295083163 : Nat.Prime 295083163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 7), (11, 1), (6133, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6133 .nil)))) (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p295084201 : Nat.Prime 295084201 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (151, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p3257 .nil))))) (by decide +kernel)
private theorem row4293 : Covered 4293 4294 :=
  one (certified_pair (j:=4293) (d:=519) p295083163 p295084201 (by decide +kernel))
private theorem p295221041 : Nat.Prime 295221041 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (83, 1), (173, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p173 (.cons p257 .nil))))) (by decide +kernel)
private theorem p7499 : Nat.Prime 7499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p23 (.cons p163 .nil))) (by decide +kernel)
private theorem p554927 : Nat.Prime 554927 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (7499, 1)]) (.cons p2 (.cons p37 (.cons p7499 .nil))) (by decide +kernel)
private theorem p7768979 : Nat.Prime 7768979 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (554927, 1)]) (.cons p2 (.cons p7 (.cons p554927 .nil))) (by decide +kernel)
private theorem p295221203 : Nat.Prime 295221203 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (7768979, 1)]) (.cons p2 (.cons p19 (.cons p7768979 .nil))) (by decide +kernel)
private theorem row4294 : Covered 4294 4295 :=
  one (certified_pair (j:=4294) (d:=81) p295221041 p295221203 (by decide +kernel))
private theorem p65287 : Nat.Prime 65287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5092387 : Nat.Prime 5092387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (65287, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p65287 .nil)))) (by decide +kernel)
private theorem p295358447 : Nat.Prime 295358447 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (5092387, 1)]) (.cons p2 (.cons p29 (.cons p5092387 .nil))) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p14767937 : Nat.Prime 14767937 :=
  certified_prime (a:=3) (f:=[(2, 6), (59, 1), (3911, 1)]) (.cons p2 (.cons p59 (.cons p3911 .nil))) (by decide +kernel)
private theorem p295358741 : Nat.Prime 295358741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (14767937, 1)]) (.cons p2 (.cons p5 (.cons p14767937 .nil))) (by decide +kernel)
private theorem row4295 : Covered 4295 4296 :=
  one (certified_pair (j:=4295) (d:=147) p295358447 p295358741 (by decide +kernel))
private theorem p3847 : Nat.Prime 3847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p1331063 : Nat.Prime 1331063 :=
  certified_prime (a:=5) (f:=[(2, 1), (173, 1), (3847, 1)]) (.cons p2 (.cons p173 (.cons p3847 .nil))) (by decide +kernel)
private theorem p295495987 : Nat.Prime 295495987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (1331063, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1331063 .nil)))) (by decide +kernel)
private theorem p295496209 : Nat.Prime 295496209 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (7, 1), (19, 1), (37, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 (.cons p139 .nil)))))) (by decide +kernel)
private theorem row4296 : Covered 4296 4297 :=
  one (certified_pair (j:=4296) (d:=111) p295495987 p295496209 (by decide +kernel))
private theorem p147816803 : Nat.Prime 147816803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (199, 1), (3121, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p199 (.cons p3121 .nil))))) (by decide +kernel)
private theorem p295633607 : Nat.Prime 295633607 :=
  certified_prime (a:=5) (f:=[(2, 1), (147816803, 1)]) (.cons p2 (.cons p147816803 .nil)) (by decide +kernel)
private theorem p5113 : Nat.Prime 5113 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p295633661 : Nat.Prime 295633661 :=
  certified_prime (a:=12) (f:=[(2, 2), (5, 1), (7, 2), (59, 1), (5113, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p5113 .nil))))) (by decide +kernel)
private theorem row4297 : Covered 4297 4298 :=
  one (certified_pair (j:=4297) (d:=27) p295633607 p295633661 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p16127 : Nat.Prime 16127 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (733, 1)]) (.cons p2 (.cons p11 (.cons p733 .nil))) (by decide +kernel)
private theorem p225779 : Nat.Prime 225779 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (16127, 1)]) (.cons p2 (.cons p7 (.cons p16127 .nil))) (by decide +kernel)
private theorem p295770491 : Nat.Prime 295770491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (131, 1), (225779, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p225779 .nil)))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p31147 : Nat.Prime 31147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p179 .nil)))) (by decide +kernel)
private theorem p295771913 : Nat.Prime 295771913 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1), (31147, 1)]) (.cons p2 (.cons p1187 (.cons p31147 .nil))) (by decide +kernel)
private theorem row4298 : Covered 4298 4299 :=
  one (certified_pair (j:=4298) (d:=711) p295770491 p295771913 (by decide +kernel))
private theorem p295908763 : Nat.Prime 295908763 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (229, 1), (283, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p283 (.cons p761 .nil))))) (by decide +kernel)
private theorem p7541 : Nat.Prime 7541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p295908841 : Nat.Prime 295908841 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (109, 1), (7541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p7541 .nil))))) (by decide +kernel)
private theorem row4299 : Covered 4299 4300 :=
  one (certified_pair (j:=4299) (d:=39) p295908763 p295908841 (by decide +kernel))
private theorem p13901 : Nat.Prime 13901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (139, 1)]) (.cons p2 (.cons p5 (.cons p139 .nil))) (by decide +kernel)
private theorem p27803 : Nat.Prime 27803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13901, 1)]) (.cons p2 (.cons p13901 .nil)) (by decide +kernel)
private theorem p6728327 : Nat.Prime 6728327 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (27803, 1)]) (.cons p2 (.cons p11 (.cons p27803 .nil))) (by decide +kernel)
private theorem p296046389 : Nat.Prime 296046389 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (6728327, 1)]) (.cons p2 (.cons p11 (.cons p6728327 .nil))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p296046479 : Nat.Prime 296046479 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (13, 1), (23, 1), (197, 1), (359, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p197 (.cons p359 .nil)))))) (by decide +kernel)
private theorem row4300 : Covered 4300 4301 :=
  one (certified_pair (j:=4300) (d:=45) p296046389 p296046479 (by decide +kernel))
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p9255749 : Nat.Prime 9255749 :=
  certified_prime (a:=2) (f:=[(2, 2), (599, 1), (3863, 1)]) (.cons p2 (.cons p599 (.cons p3863 .nil))) (by decide +kernel)
private theorem p296183969 : Nat.Prime 296183969 :=
  certified_prime (a:=3) (f:=[(2, 5), (9255749, 1)]) (.cons p2 (.cons p9255749 .nil)) (by decide +kernel)
private theorem p14737 : Nat.Prime 14737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p296184227 : Nat.Prime 296184227 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (773, 1), (14737, 1)]) (.cons p2 (.cons p13 (.cons p773 (.cons p14737 .nil)))) (by decide +kernel)
private theorem row4301 : Covered 4301 4302 :=
  one (certified_pair (j:=4301) (d:=129) p296183969 p296184227 (by decide +kernel))
private theorem p1028893 : Nat.Prime 1028893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (179, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p479 .nil)))) (by decide +kernel)
private theorem p12346717 : Nat.Prime 12346717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1028893, 1)]) (.cons p2 (.cons p3 (.cons p1028893 .nil))) (by decide +kernel)
private theorem p296321209 : Nat.Prime 296321209 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (12346717, 1)]) (.cons p2 (.cons p3 (.cons p12346717 .nil))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p86341 : Nat.Prime 86341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (1439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p4489733 : Nat.Prime 4489733 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (86341, 1)]) (.cons p2 (.cons p13 (.cons p86341 .nil))) (by decide +kernel)
private theorem p296322379 : Nat.Prime 296322379 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (4489733, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4489733 .nil)))) (by decide +kernel)
private theorem row4302 : Covered 4302 4303 :=
  one (certified_pair (j:=4302) (d:=585) p296321209 p296322379 (by decide +kernel))
private theorem p398467 : Nat.Prime 398467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (47, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p157 .nil)))) (by decide +kernel)
private theorem p74114863 : Nat.Prime 74114863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (398467, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p398467 .nil)))) (by decide +kernel)
private theorem p296459453 : Nat.Prime 296459453 :=
  certified_prime (a:=2) (f:=[(2, 2), (74114863, 1)]) (.cons p2 (.cons p74114863 .nil)) (by decide +kernel)
private theorem p63211 : Nat.Prime 63211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p296459591 : Nat.Prime 296459591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (67, 1), (63211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p63211 .nil))))) (by decide +kernel)
private theorem row4303 : Covered 4303 4304 :=
  one (certified_pair (j:=4303) (d:=69) p296459453 p296459591 (by decide +kernel))
private theorem p296597027 : Nat.Prime 296597027 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (421, 1), (1033, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p421 (.cons p1033 .nil))))) (by decide +kernel)
private theorem p9268673 : Nat.Prime 9268673 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (17, 1), (1217, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1217 .nil)))) (by decide +kernel)
private theorem p296597537 : Nat.Prime 296597537 :=
  certified_prime (a:=3) (f:=[(2, 5), (9268673, 1)]) (.cons p2 (.cons p9268673 .nil)) (by decide +kernel)
private theorem row4304 : Covered 4304 4305 :=
  one (certified_pair (j:=4304) (d:=255) p296597027 p296597537 (by decide +kernel))
private theorem p296735011 : Nat.Prime 296735011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (13, 1), (263, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p263 .nil)))))) (by decide +kernel)
private theorem p296735137 : Nat.Prime 296735137 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (17, 1), (173, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p173 (.cons p1051 .nil))))) (by decide +kernel)
private theorem row4305 : Covered 4305 4306 :=
  one (certified_pair (j:=4305) (d:=63) p296735011 p296735137 (by decide +kernel))
private theorem p883549 : Nat.Prime 883549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 7), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p74218117 : Nat.Prime 74218117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (883549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p883549 .nil)))) (by decide +kernel)
private theorem p296872469 : Nat.Prime 296872469 :=
  certified_prime (a:=2) (f:=[(2, 2), (74218117, 1)]) (.cons p2 (.cons p74218117 .nil)) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p71261 : Nat.Prime 71261 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p509 .nil)))) (by decide +kernel)
private theorem p296873327 : Nat.Prime 296873327 :=
  certified_prime (a:=5) (f:=[(2, 1), (2083, 1), (71261, 1)]) (.cons p2 (.cons p2083 (.cons p71261 .nil))) (by decide +kernel)
private theorem row4306 : Covered 4306 4307 :=
  one (certified_pair (j:=4306) (d:=429) p296872469 p296873327 (by decide +kernel))
private theorem p6959 : Nat.Prime 6959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p297010121 : Nat.Prime 297010121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (97, 1), (6959, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 (.cons p6959 .nil))))) (by decide +kernel)
private theorem p1247947 : Nat.Prime 1247947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p691 .nil))))) (by decide +kernel)
private theorem p297011387 : Nat.Prime 297011387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (1247947, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1247947 .nil)))) (by decide +kernel)
private theorem row4307 : Covered 4307 4308 :=
  one (certified_pair (j:=4307) (d:=633) p297010121 p297011387 (by decide +kernel))
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p49524731 : Nat.Prime 49524731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2143, 1), (2311, 1)]) (.cons p2 (.cons p5 (.cons p2143 (.cons p2311 .nil)))) (by decide +kernel)
private theorem p297148387 : Nat.Prime 297148387 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (49524731, 1)]) (.cons p2 (.cons p3 (.cons p49524731 .nil))) (by decide +kernel)
private theorem p8527 : Nat.Prime 8527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p297148897 : Nat.Prime 297148897 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (11, 2), (8527, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8527 .nil)))) (by decide +kernel)
private theorem row4308 : Covered 4308 4309 :=
  one (certified_pair (j:=4308) (d:=255) p297148387 p297148897 (by decide +kernel))
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p297286481 : Nat.Prime 297286481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (79, 1), (2767, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p79 (.cons p2767 .nil))))) (by decide +kernel)
private theorem p240913 : Nat.Prime 240913 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p297286643 : Nat.Prime 297286643 :=
  certified_prime (a:=2) (f:=[(2, 1), (617, 1), (240913, 1)]) (.cons p2 (.cons p617 (.cons p240913 .nil))) (by decide +kernel)
private theorem row4309 : Covered 4309 4310 :=
  one (certified_pair (j:=4309) (d:=81) p297286481 p297286643 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4248919 : Nat.Prime 4248919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (137, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p297424331 : Nat.Prime 297424331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (4248919, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4248919 .nil)))) (by decide +kernel)
private theorem p44207 : Nat.Prime 44207 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (31, 2)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p297424697 : Nat.Prime 297424697 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 2), (44207, 1)]) (.cons p2 (.cons p29 (.cons p44207 .nil))) (by decide +kernel)
private theorem row4310 : Covered 4310 4311 :=
  one (certified_pair (j:=4310) (d:=183) p297424331 p297424697 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p8719 : Nat.Prime 8719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p1453 .nil))) (by decide +kernel)
private theorem p49593673 : Nat.Prime 49593673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (79, 1), (8719, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p8719 .nil)))) (by decide +kernel)
private theorem p297562039 : Nat.Prime 297562039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (49593673, 1)]) (.cons p2 (.cons p3 (.cons p49593673 .nil))) (by decide +kernel)
private theorem p278617 : Nat.Prime 278617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p47 .nil))))) (by decide +kernel)
private theorem p297562957 : Nat.Prime 297562957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (278617, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p278617 .nil)))) (by decide +kernel)
private theorem row4311 : Covered 4311 4312 :=
  one (certified_pair (j:=4311) (d:=459) p297562039 p297562957 (by decide +kernel))
private theorem p8443 : Nat.Prime 8443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p297700181 : Nat.Prime 297700181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (43, 1), (8443, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p43 (.cons p8443 .nil))))) (by decide +kernel)
private theorem p10632173 : Nat.Prime 10632173 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (37, 1), (199, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p199 .nil)))) (by decide +kernel)
private theorem p148850423 : Nat.Prime 148850423 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (10632173, 1)]) (.cons p2 (.cons p7 (.cons p10632173 .nil))) (by decide +kernel)
private theorem p297700847 : Nat.Prime 297700847 :=
  certified_prime (a:=5) (f:=[(2, 1), (148850423, 1)]) (.cons p2 (.cons p148850423 .nil)) (by decide +kernel)
private theorem row4312 : Covered 4312 4313 :=
  one (certified_pair (j:=4312) (d:=333) p297700181 p297700847 (by decide +kernel))
private theorem p11971 : Nat.Prime 11971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 .nil))))) (by decide +kernel)
private theorem p297838481 : Nat.Prime 297838481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (311, 1), (11971, 1)]) (.cons p2 (.cons p5 (.cons p311 (.cons p11971 .nil)))) (by decide +kernel)
private theorem p270271 : Nat.Prime 270271 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 .nil)))))) (by decide +kernel)
private theorem p297838643 : Nat.Prime 297838643 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (29, 1), (270271, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p270271 .nil)))) (by decide +kernel)
private theorem row4313 : Covered 4313 4314 :=
  one (certified_pair (j:=4313) (d:=81) p297838481 p297838643 (by decide +kernel))
private theorem p24831361 : Nat.Prime 24831361 :=
  certified_prime (a:=17) (f:=[(2, 7), (3, 4), (5, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p479 .nil)))) (by decide +kernel)
private theorem p297976333 : Nat.Prime 297976333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (24831361, 1)]) (.cons p2 (.cons p3 (.cons p24831361 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p297976951 : Nat.Prime 297976951 :=
  certified_prime (a:=29) (f:=[(2, 1), (3, 2), (5, 2), (409, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p409 (.cons p1619 .nil))))) (by decide +kernel)
private theorem row4314 : Covered 4314 4315 :=
  one (certified_pair (j:=4314) (d:=309) p297976333 p297976951 (by decide +kernel))
private theorem p5962289 : Nat.Prime 5962289 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (79, 1), (89, 1)]) (.cons p2 (.cons p53 (.cons p79 (.cons p89 .nil)))) (by decide +kernel)
private theorem p298114451 : Nat.Prime 298114451 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (5962289, 1)]) (.cons p2 (.cons p5 (.cons p5962289 .nil))) (by decide +kernel)
private theorem p18632191 : Nat.Prime 18632191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (167, 1), (3719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p3719 .nil))))) (by decide +kernel)
private theorem p298115057 : Nat.Prime 298115057 :=
  certified_prime (a:=3) (f:=[(2, 4), (18632191, 1)]) (.cons p2 (.cons p18632191 .nil)) (by decide +kernel)
private theorem row4315 : Covered 4315 4316 :=
  one (certified_pair (j:=4315) (d:=303) p298114451 p298115057 (by decide +kernel))
private theorem p123449 : Nat.Prime 123449 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (1187, 1)]) (.cons p2 (.cons p13 (.cons p1187 .nil))) (by decide +kernel)
private theorem p37281599 : Nat.Prime 37281599 :=
  certified_prime (a:=11) (f:=[(2, 1), (151, 1), (123449, 1)]) (.cons p2 (.cons p151 (.cons p123449 .nil))) (by decide +kernel)
private theorem p298252793 : Nat.Prime 298252793 :=
  certified_prime (a:=3) (f:=[(2, 3), (37281599, 1)]) (.cons p2 (.cons p37281599 .nil)) (by decide +kernel)
private theorem p1000849 : Nat.Prime 1000849 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (29, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p719 .nil)))) (by decide +kernel)
private theorem p298253003 : Nat.Prime 298253003 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (1000849, 1)]) (.cons p2 (.cons p149 (.cons p1000849 .nil))) (by decide +kernel)
private theorem row4316 : Covered 4316 4317 :=
  one (certified_pair (j:=4316) (d:=105) p298252793 p298253003 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p57163 : Nat.Prime 57163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p298390861 : Nat.Prime 298390861 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (29, 1), (57163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p57163 .nil))))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p113027 : Nat.Prime 113027 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1823, 1)]) (.cons p2 (.cons p31 (.cons p1823 .nil))) (by decide +kernel)
private theorem p49731881 : Nat.Prime 49731881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (113027, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p113027 .nil)))) (by decide +kernel)
private theorem p298391287 : Nat.Prime 298391287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (49731881, 1)]) (.cons p2 (.cons p3 (.cons p49731881 .nil))) (by decide +kernel)
private theorem row4317 : Covered 4317 4318 :=
  one (certified_pair (j:=4317) (d:=213) p298390861 p298391287 (by decide +kernel))
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p380777 : Nat.Prime 380777 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (4327, 1)]) (.cons p2 (.cons p11 (.cons p4327 .nil))) (by decide +kernel)
private theorem p21323513 : Nat.Prime 21323513 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (380777, 1)]) (.cons p2 (.cons p7 (.cons p380777 .nil))) (by decide +kernel)
private theorem p298529183 : Nat.Prime 298529183 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (21323513, 1)]) (.cons p2 (.cons p7 (.cons p21323513 .nil))) (by decide +kernel)
private theorem p8161 : Nat.Prime 8161 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p298529381 : Nat.Prime 298529381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (59, 1), (8161, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p59 (.cons p8161 .nil))))) (by decide +kernel)
private theorem row4318 : Covered 4318 4319 :=
  one (certified_pair (j:=4318) (d:=99) p298529183 p298529381 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p298667183 : Nat.Prime 298667183 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (37, 1), (163, 1), (2251, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p163 (.cons p2251 .nil))))) (by decide +kernel)
private theorem p49123 : Nat.Prime 49123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2729, 1)]) (.cons p2 (.cons p3 (.cons p2729 .nil))) (by decide +kernel)
private theorem p14933393 : Nat.Prime 14933393 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (49123, 1)]) (.cons p2 (.cons p19 (.cons p49123 .nil))) (by decide +kernel)
private theorem p298667861 : Nat.Prime 298667861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (14933393, 1)]) (.cons p2 (.cons p5 (.cons p14933393 .nil))) (by decide +kernel)
private theorem row4319 : Covered 4319 4320 :=
  one (certified_pair (j:=4319) (d:=339) p298667183 p298667861 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p4861 : Nat.Prime 4861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p298805671 : Nat.Prime 298805671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (683, 1), (4861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p683 (.cons p4861 .nil))))) (by decide +kernel)
private theorem p2075041 : Nat.Prime 2075041 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (5, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p131 .nil))))) (by decide +kernel)
private theorem p24900493 : Nat.Prime 24900493 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (2075041, 1)]) (.cons p2 (.cons p3 (.cons p2075041 .nil))) (by decide +kernel)
private theorem p298805917 : Nat.Prime 298805917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (24900493, 1)]) (.cons p2 (.cons p3 (.cons p24900493 .nil))) (by decide +kernel)
private theorem row4320 : Covered 4320 4321 :=
  one (certified_pair (j:=4320) (d:=123) p298805671 p298805917 (by decide +kernel))
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3050447 : Nat.Prime 3050447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (17, 1), (1831, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1831 .nil)))) (by decide +kernel)
private theorem p298943807 : Nat.Prime 298943807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (3050447, 1)]) (.cons p2 (.cons p7 (.cons p3050447 .nil))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p298944389 : Nat.Prime 298944389 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1801, 1), (2441, 1)]) (.cons p2 (.cons p17 (.cons p1801 (.cons p2441 .nil)))) (by decide +kernel)
private theorem row4321 : Covered 4321 4322 :=
  one (certified_pair (j:=4321) (d:=291) p298943807 p298944389 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p650179 : Nat.Prime 650179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p881 .nil)))) (by decide +kernel)
private theorem p299082341 : Nat.Prime 299082341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (650179, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p650179 .nil)))) (by decide +kernel)
private theorem p10037 : Nat.Prime 10037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (193, 1)]) (.cons p2 (.cons p13 (.cons p193 .nil))) (by decide +kernel)
private theorem p299082527 : Nat.Prime 299082527 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (317, 1), (10037, 1)]) (.cons p2 (.cons p47 (.cons p317 (.cons p10037 .nil)))) (by decide +kernel)
private theorem row4322 : Covered 4322 4323 :=
  one (certified_pair (j:=4322) (d:=93) p299082341 p299082527 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p91673 : Nat.Prime 91673 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1637, 1)]) (.cons p2 (.cons p7 (.cons p1637 .nil))) (by decide +kernel)
private theorem p299220673 : Nat.Prime 299220673 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (17, 1), (91673, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p91673 .nil)))) (by decide +kernel)
private theorem p299220931 : Nat.Prime 299220931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (233, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p233 (.cons p751 .nil)))))) (by decide +kernel)
private theorem row4323 : Covered 4323 4324 :=
  one (certified_pair (j:=4323) (d:=129) p299220673 p299220931 (by decide +kernel))
private theorem p9431 : Nat.Prime 9431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p299358803 : Nat.Prime 299358803 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (269, 1), (9431, 1)]) (.cons p2 (.cons p59 (.cons p269 (.cons p9431 .nil)))) (by decide +kernel)
private theorem p299359601 : Nat.Prime 299359601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (37, 1), (113, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p113 (.cons p179 .nil))))) (by decide +kernel)
private theorem row4324 : Covered 4324 4325 :=
  one (certified_pair (j:=4324) (d:=399) p299358803 p299359601 (by decide +kernel))
private theorem p217027 : Nat.Prime 217027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (4019, 1)]) (.cons p2 (.cons p3 (.cons p4019 .nil))) (by decide +kernel)
private theorem p29949727 : Nat.Prime 29949727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (217027, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p217027 .nil)))) (by decide +kernel)
private theorem p299497271 : Nat.Prime 299497271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (29949727, 1)]) (.cons p2 (.cons p5 (.cons p29949727 .nil))) (by decide +kernel)
private theorem p9491 : Nat.Prime 9491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p299497997 : Nat.Prime 299497997 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (23, 1), (9491, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p9491 .nil)))) (by decide +kernel)
private theorem row4325 : Covered 4325 4326 :=
  one (certified_pair (j:=4325) (d:=363) p299497271 p299497997 (by decide +kernel))
private theorem p367201 : Nat.Prime 367201 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 3), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p299636017 : Nat.Prime 299636017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (367201, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p367201 .nil)))) (by decide +kernel)
private theorem p299636179 : Nat.Prime 299636179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (617, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p617 (.cons p2791 .nil))))) (by decide +kernel)
private theorem row4326 : Covered 4326 4327 :=
  one (certified_pair (j:=4326) (d:=81) p299636017 p299636179 (by decide +kernel))
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2341987 : Nat.Prime 2341987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (5347, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p5347 .nil)))) (by decide +kernel)
private theorem p9367949 : Nat.Prime 9367949 :=
  certified_prime (a:=2) (f:=[(2, 2), (2341987, 1)]) (.cons p2 (.cons p2341987 .nil)) (by decide +kernel)
private theorem p299774369 : Nat.Prime 299774369 :=
  certified_prime (a:=3) (f:=[(2, 5), (9367949, 1)]) (.cons p2 (.cons p9367949 .nil)) (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p1126973 : Nat.Prime 1126973 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (3659, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p3659 .nil)))) (by decide +kernel)
private theorem p299774819 : Nat.Prime 299774819 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 1), (19, 1), (1126973, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1126973 .nil)))) (by decide +kernel)
private theorem row4327 : Covered 4327 4328 :=
  one (certified_pair (j:=4327) (d:=225) p299774369 p299774819 (by decide +kernel))
private theorem p10369 : Nat.Prime 10369 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p299912957 : Nat.Prime 299912957 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (1033, 1), (10369, 1)]) (.cons p2 (.cons p7 (.cons p1033 (.cons p10369 .nil)))) (by decide +kernel)
private theorem p299913287 : Nat.Prime 299913287 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (2521, 1), (3499, 1)]) (.cons p2 (.cons p17 (.cons p2521 (.cons p3499 .nil)))) (by decide +kernel)
private theorem row4328 : Covered 4328 4329 :=
  one (certified_pair (j:=4328) (d:=165) p299912957 p299913287 (by decide +kernel))
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p300051517 : Nat.Prime 300051517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (139, 1), (6203, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p139 (.cons p6203 .nil))))) (by decide +kernel)
private theorem p171851 : Nat.Prime 171851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (491, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p491 .nil)))) (by decide +kernel)
private theorem p300051847 : Nat.Prime 300051847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (97, 1), (171851, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p171851 .nil)))) (by decide +kernel)
private theorem row4329 : Covered 4329 4330 :=
  one (certified_pair (j:=4329) (d:=165) p300051517 p300051847 (by decide +kernel))
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p300190169 : Nat.Prime 300190169 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (131, 1), (2953, 1)]) (.cons p2 (.cons p97 (.cons p131 (.cons p2953 .nil)))) (by decide +kernel)
private theorem p7547 : Nat.Prime 7547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p332069 : Nat.Prime 332069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (7547, 1)]) (.cons p2 (.cons p11 (.cons p7547 .nil))) (by decide +kernel)
private theorem p150095189 : Nat.Prime 150095189 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (332069, 1)]) (.cons p2 (.cons p113 (.cons p332069 .nil))) (by decide +kernel)
private theorem p300190379 : Nat.Prime 300190379 :=
  certified_prime (a:=2) (f:=[(2, 1), (150095189, 1)]) (.cons p2 (.cons p150095189 .nil)) (by decide +kernel)
private theorem row4330 : Covered 4330 4331 :=
  one (certified_pair (j:=4330) (d:=105) p300190169 p300190379 (by decide +kernel))
private theorem p1950187 : Nat.Prime 1950187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p787 .nil))))) (by decide +kernel)
private theorem p300328799 : Nat.Prime 300328799 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (11, 1), (1950187, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1950187 .nil)))) (by decide +kernel)
private theorem p3769 : Nat.Prime 3769 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p300328997 : Nat.Prime 300328997 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (1811, 1), (3769, 1)]) (.cons p2 (.cons p11 (.cons p1811 (.cons p3769 .nil)))) (by decide +kernel)
private theorem row4331 : Covered 4331 4332 :=
  one (certified_pair (j:=4331) (d:=99) p300328799 p300328997 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p300467131 : Nat.Prime 300467131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (2447, 1), (4093, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2447 (.cons p4093 .nil))))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p300467977 : Nat.Prime 300467977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (97, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 (.cons p6793 .nil))))) (by decide +kernel)
private theorem row4332 : Covered 4332 4333 :=
  one (certified_pair (j:=4332) (d:=423) p300467131 p300467977 (by decide +kernel))
private theorem p722611 : Nat.Prime 722611 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p11561777 : Nat.Prime 11561777 :=
  certified_prime (a:=3) (f:=[(2, 4), (722611, 1)]) (.cons p2 (.cons p722611 .nil)) (by decide +kernel)
private theorem p300606203 : Nat.Prime 300606203 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (11561777, 1)]) (.cons p2 (.cons p13 (.cons p11561777 .nil))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p300606281 : Nat.Prime 300606281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (293, 1), (1973, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p293 (.cons p1973 .nil))))) (by decide +kernel)
private theorem row4333 : Covered 4333 4334 :=
  one (certified_pair (j:=4333) (d:=39) p300606203 p300606281 (by decide +kernel))
private theorem p38557 : Nat.Prime 38557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1156711 : Nat.Prime 1156711 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (38557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p38557 .nil)))) (by decide +kernel)
private theorem p11567111 : Nat.Prime 11567111 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (1156711, 1)]) (.cons p2 (.cons p5 (.cons p1156711 .nil))) (by decide +kernel)
private theorem p300744887 : Nat.Prime 300744887 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (11567111, 1)]) (.cons p2 (.cons p13 (.cons p11567111 .nil))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p331217 : Nat.Prime 331217 :=
  certified_prime (a:=3) (f:=[(2, 4), (127, 1), (163, 1)]) (.cons p2 (.cons p127 (.cons p163 .nil))) (by decide +kernel)
private theorem p300745037 : Nat.Prime 300745037 :=
  certified_prime (a:=2) (f:=[(2, 2), (227, 1), (331217, 1)]) (.cons p2 (.cons p227 (.cons p331217 .nil))) (by decide +kernel)
private theorem row4334 : Covered 4334 4335 :=
  one (certified_pair (j:=4334) (d:=75) p300744887 p300745037 (by decide +kernel))
private theorem p29761 : Nat.Prime 29761 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p300883711 : Nat.Prime 300883711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (337, 1), (29761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 (.cons p29761 .nil))))) (by decide +kernel)
private theorem p300883717 : Nat.Prime 300883717 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7, 4), (59, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem row4335 : Covered 4335 4336 :=
  one (certified_pair (j:=4335) (d:=3) p300883711 p300883717 (by decide +kernel))
private theorem p301022177 : Nat.Prime 301022177 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (13, 1), (167, 1), (619, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p167 (.cons p619 .nil))))) (by decide +kernel)
private theorem p2119879 : Nat.Prime 2119879 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (37, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p301022819 : Nat.Prime 301022819 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (2119879, 1)]) (.cons p2 (.cons p71 (.cons p2119879 .nil))) (by decide +kernel)
private theorem row4336 : Covered 4336 4337 :=
  one (certified_pair (j:=4336) (d:=321) p301022177 p301022819 (by decide +kernel))
private theorem p301160861 : Nat.Prime 301160861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 3), (11, 1), (13, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p307 .nil)))))) (by decide +kernel)
private theorem p205993 : Nat.Prime 205993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (2861, 1)]) (.cons p2 (.cons p3 (.cons p2861 .nil))) (by decide +kernel)
private theorem p301161767 : Nat.Prime 301161767 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (43, 1), (205993, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p205993 .nil)))) (by decide +kernel)
private theorem row4337 : Covered 4337 4338 :=
  one (certified_pair (j:=4337) (d:=453) p301160861 p301161767 (by decide +kernel))
private theorem p301299433 : Nat.Prime 301299433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 3), (17, 1), (2153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2153 .nil))))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p83003 : Nat.Prime 83003 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (883, 1)]) (.cons p2 (.cons p47 (.cons p883 .nil))) (by decide +kernel)
private theorem p301300891 : Nat.Prime 301300891 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (83003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83003 .nil))))) (by decide +kernel)
private theorem row4338 : Covered 4338 4339 :=
  one (certified_pair (j:=4338) (d:=729) p301299433 p301300891 (by decide +kernel))
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p232591 : Nat.Prime 232591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7753 .nil)))) (by decide +kernel)
private theorem p4186639 : Nat.Prime 4186639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (232591, 1)]) (.cons p2 (.cons p3 (.cons p232591 .nil))) (by decide +kernel)
private theorem p75359503 : Nat.Prime 75359503 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (4186639, 1)]) (.cons p2 (.cons p3 (.cons p4186639 .nil))) (by decide +kernel)
private theorem p301438013 : Nat.Prime 301438013 :=
  certified_prime (a:=2) (f:=[(2, 2), (75359503, 1)]) (.cons p2 (.cons p75359503 .nil)) (by decide +kernel)
private theorem p9497 : Nat.Prime 9497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p56983 : Nat.Prime 56983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9497, 1)]) (.cons p2 (.cons p3 (.cons p9497 .nil))) (by decide +kernel)
private theorem p301440071 : Nat.Prime 301440071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 2), (56983, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p56983 .nil)))) (by decide +kernel)
private theorem row4339 : Covered 4339 4340 :=
  one (certified_pair (j:=4339) (d:=1029) p301438013 p301440071 (by decide +kernel))
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p27617 : Nat.Prime 27617 :=
  certified_prime (a:=3) (f:=[(2, 5), (863, 1)]) (.cons p2 (.cons p863 .nil)) (by decide +kernel)
private theorem p10770631 : Nat.Prime 10770631 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (27617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p27617 .nil))))) (by decide +kernel)
private theorem p301577669 : Nat.Prime 301577669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (10770631, 1)]) (.cons p2 (.cons p7 (.cons p10770631 .nil))) (by decide +kernel)
private theorem p301578239 : Nat.Prime 301578239 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (97, 1), (197, 1), (607, 1)]) (.cons p2 (.cons p13 (.cons p97 (.cons p197 (.cons p607 .nil))))) (by decide +kernel)
private theorem row4340 : Covered 4340 4341 :=
  one (certified_pair (j:=4340) (d:=285) p301577669 p301578239 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p301716859 : Nat.Prime 301716859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (691, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p691 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p4190513 : Nat.Prime 4190513 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1), (1447, 1)]) (.cons p2 (.cons p181 (.cons p1447 .nil))) (by decide +kernel)
private theorem p301716937 : Nat.Prime 301716937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (4190513, 1)]) (.cons p2 (.cons p3 (.cons p4190513 .nil))) (by decide +kernel)
private theorem row4341 : Covered 4341 4342 :=
  one (certified_pair (j:=4341) (d:=39) p301716859 p301716937 (by decide +kernel))
private theorem p400339 : Nat.Prime 400339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p967 .nil)))) (by decide +kernel)
private theorem p301855607 : Nat.Prime 301855607 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (29, 1), (400339, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p400339 .nil)))) (by decide +kernel)
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p301856141 : Nat.Prime 301856141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (127, 1), (5167, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p127 (.cons p5167 .nil))))) (by decide +kernel)
private theorem row4342 : Covered 4342 4343 :=
  one (certified_pair (j:=4342) (d:=267) p301855607 p301856141 (by decide +kernel))
private theorem p140593 : Nat.Prime 140593 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (29, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p101 .nil)))) (by decide +kernel)
private theorem p843559 : Nat.Prime 843559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (140593, 1)]) (.cons p2 (.cons p3 (.cons p140593 .nil))) (by decide +kernel)
private theorem p301994123 : Nat.Prime 301994123 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (843559, 1)]) (.cons p2 (.cons p179 (.cons p843559 .nil))) (by decide +kernel)
private theorem p9767 : Nat.Prime 9767 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (257, 1)]) (.cons p2 (.cons p19 (.cons p257 .nil))) (by decide +kernel)
private theorem p301995641 : Nat.Prime 301995641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (773, 1), (9767, 1)]) (.cons p2 (.cons p5 (.cons p773 (.cons p9767 .nil)))) (by decide +kernel)
private theorem row4343 : Covered 4343 4344 :=
  one (certified_pair (j:=4343) (d:=759) p301994123 p301995641 (by decide +kernel))
private theorem p17681 : Nat.Prime 17681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p565793 : Nat.Prime 565793 :=
  certified_prime (a:=3) (f:=[(2, 5), (17681, 1)]) (.cons p2 (.cons p17681 .nil)) (by decide +kernel)
private theorem p302133463 : Nat.Prime 302133463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (565793, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p565793 .nil)))) (by decide +kernel)
private theorem p5035573 : Nat.Prime 5035573 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (137, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p302134381 : Nat.Prime 302134381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5035573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5035573 .nil)))) (by decide +kernel)
private theorem row4344 : Covered 4344 4345 :=
  one (certified_pair (j:=4344) (d:=459) p302133463 p302134381 (by decide +kernel))
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p302272781 : Nat.Prime 302272781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (191, 1), (1493, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p191 (.cons p1493 .nil))))) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p5211607 : Nat.Prime 5211607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (269, 1), (3229, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p3229 .nil)))) (by decide +kernel)
private theorem p302273207 : Nat.Prime 302273207 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (5211607, 1)]) (.cons p2 (.cons p29 (.cons p5211607 .nil))) (by decide +kernel)
private theorem row4345 : Covered 4345 4346 :=
  one (certified_pair (j:=4345) (d:=213) p302272781 p302273207 (by decide +kernel))
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p302411957 : Nat.Prime 302411957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (113, 1), (8689, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p113 (.cons p8689 .nil))))) (by decide +kernel)
private theorem p7213 : Nat.Prime 7213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p20963 : Nat.Prime 20963 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (223, 1)]) (.cons p2 (.cons p47 (.cons p223 .nil))) (by decide +kernel)
private theorem p302412239 : Nat.Prime 302412239 :=
  certified_prime (a:=31) (f:=[(2, 1), (7213, 1), (20963, 1)]) (.cons p2 (.cons p7213 (.cons p20963 .nil))) (by decide +kernel)
private theorem row4346 : Covered 4346 4347 :=
  one (certified_pair (j:=4346) (d:=141) p302411957 p302412239 (by decide +kernel))
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p302551129 : Nat.Prime 302551129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (73, 1), (5233, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p5233 .nil))))) (by decide +kernel)
private theorem p302551339 : Nat.Prime 302551339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (61, 1), (127, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 (.cons p127 (.cons p283 .nil)))))) (by decide +kernel)
private theorem row4347 : Covered 4347 4348 :=
  one (certified_pair (j:=4347) (d:=105) p302551129 p302551339 (by decide +kernel))
private theorem p30269 : Nat.Prime 30269 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p15134501 : Nat.Prime 15134501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (30269, 1)]) (.cons p2 (.cons p5 (.cons p30269 .nil))) (by decide +kernel)
private theorem p302690021 : Nat.Prime 302690021 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (15134501, 1)]) (.cons p2 (.cons p5 (.cons p15134501 .nil))) (by decide +kernel)
private theorem p3691351 : Nat.Prime 3691351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (13, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p631 .nil))))) (by decide +kernel)
private theorem p302690783 : Nat.Prime 302690783 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (3691351, 1)]) (.cons p2 (.cons p41 (.cons p3691351 .nil))) (by decide +kernel)
private theorem row4348 : Covered 4348 4349 :=
  one (certified_pair (j:=4348) (d:=381) p302690021 p302690783 (by decide +kernel))
private theorem p151414751 : Nat.Prime 151414751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 3), (17, 1), (23, 1), (1549, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p302829503 : Nat.Prime 302829503 :=
  certified_prime (a:=5) (f:=[(2, 1), (151414751, 1)]) (.cons p2 (.cons p151414751 .nil)) (by decide +kernel)
private theorem p97687 : Nat.Prime 97687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 6), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p302829701 : Nat.Prime 302829701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (31, 1), (97687, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p97687 .nil)))) (by decide +kernel)
private theorem row4349 : Covered 4349 4350 :=
  one (certified_pair (j:=4349) (d:=99) p302829503 p302829701 (by decide +kernel))
private theorem p74257 : Nat.Prime 74257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p10098953 : Nat.Prime 10098953 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (74257, 1)]) (.cons p2 (.cons p17 (.cons p74257 .nil))) (by decide +kernel)
private theorem p302968591 : Nat.Prime 302968591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (10098953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10098953 .nil)))) (by decide +kernel)
private theorem p3169 : Nat.Prime 3169 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p302969077 : Nat.Prime 302969077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (257, 1), (3169, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p257 (.cons p3169 .nil))))) (by decide +kernel)
private theorem row4350 : Covered 4350 4351 :=
  one (certified_pair (j:=4350) (d:=243) p302968591 p302969077 (by decide +kernel))
private theorem p475091 : Nat.Prime 475091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (617, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p617 .nil))))) (by decide +kernel)
private theorem p303108059 : Nat.Prime 303108059 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (475091, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p475091 .nil)))) (by decide +kernel)
private theorem p9472129 : Nat.Prime 9472129 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (17, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1451 .nil)))) (by decide +kernel)
private theorem p37888517 : Nat.Prime 37888517 :=
  certified_prime (a:=2) (f:=[(2, 2), (9472129, 1)]) (.cons p2 (.cons p9472129 .nil)) (by decide +kernel)
private theorem p303108137 : Nat.Prime 303108137 :=
  certified_prime (a:=3) (f:=[(2, 3), (37888517, 1)]) (.cons p2 (.cons p37888517 .nil)) (by decide +kernel)
private theorem row4351 : Covered 4351 4352 :=
  one (certified_pair (j:=4351) (d:=39) p303108059 p303108137 (by decide +kernel))
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2527061 : Nat.Prime 2527061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (4357, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p4357 .nil)))) (by decide +kernel)
private theorem p30324733 : Nat.Prime 30324733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2527061, 1)]) (.cons p2 (.cons p3 (.cons p2527061 .nil))) (by decide +kernel)
private theorem p303247331 : Nat.Prime 303247331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (30324733, 1)]) (.cons p2 (.cons p5 (.cons p30324733 .nil))) (by decide +kernel)
private theorem p13291 : Nat.Prime 13291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p443 .nil)))) (by decide +kernel)
private theorem p303247457 : Nat.Prime 303247457 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (31, 1), (13291, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p13291 .nil)))) (by decide +kernel)
private theorem row4352 : Covered 4352 4353 :=
  one (certified_pair (j:=4352) (d:=63) p303247331 p303247457 (by decide +kernel))
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p303386443 : Nat.Prime 303386443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5107, 1), (9901, 1)]) (.cons p2 (.cons p3 (.cons p5107 (.cons p9901 .nil)))) (by decide +kernel)
private theorem p14447 : Nat.Prime 14447 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (233, 1)]) (.cons p2 (.cons p31 (.cons p233 .nil))) (by decide +kernel)
private theorem p303387001 : Nat.Prime 303387001 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 3), (7, 1), (14447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p14447 .nil))))) (by decide +kernel)
private theorem row4353 : Covered 4353 4354 :=
  one (certified_pair (j:=4353) (d:=279) p303386443 p303387001 (by decide +kernel))
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p303525947 : Nat.Prime 303525947 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (1367, 1), (1657, 1)]) (.cons p2 (.cons p67 (.cons p1367 (.cons p1657 .nil)))) (by decide +kernel)
private theorem p303526217 : Nat.Prime 303526217 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (23, 1), (79, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 (.cons p79 (.cons p157 .nil)))))) (by decide +kernel)
private theorem row4354 : Covered 4354 4355 :=
  one (certified_pair (j:=4354) (d:=135) p303525947 p303526217 (by decide +kernel))
private theorem p30366547 : Nat.Prime 30366547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (83, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p83 (.cons p281 .nil)))))) (by decide +kernel)
private theorem p303665471 : Nat.Prime 303665471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (30366547, 1)]) (.cons p2 (.cons p5 (.cons p30366547 .nil))) (by decide +kernel)
private theorem p8713 : Nat.Prime 8713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p303665477 : Nat.Prime 303665477 :=
  certified_prime (a:=2) (f:=[(2, 2), (8713, 2)]) (.cons p2 (.cons p8713 .nil)) (by decide +kernel)
private theorem row4355 : Covered 4355 4356 :=
  one (certified_pair (j:=4355) (d:=3) p303665471 p303665477 (by decide +kernel))
private theorem p303804859 : Nat.Prime 303804859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (463, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p463 (.cons p919 .nil)))))) (by decide +kernel)
private theorem p4219513 : Nat.Prime 4219513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 2), (1453, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1453 .nil)))) (by decide +kernel)
private theorem p303804937 : Nat.Prime 303804937 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (4219513, 1)]) (.cons p2 (.cons p3 (.cons p4219513 .nil))) (by decide +kernel)
private theorem row4356 : Covered 4356 4357 :=
  one (certified_pair (j:=4356) (d:=39) p303804859 p303804937 (by decide +kernel))
private theorem p4663 : Nat.Prime 4663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p303943667 : Nat.Prime 303943667 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (109, 1), (4663, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p109 (.cons p4663 .nil))))) (by decide +kernel)
private theorem p303945041 : Nat.Prime 303945041 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (7, 2), (17, 1), (4561, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p4561 .nil))))) (by decide +kernel)
private theorem row4357 : Covered 4357 4358 :=
  one (certified_pair (j:=4357) (d:=687) p303943667 p303945041 (by decide +kernel))
private theorem p304083677 : Nat.Prime 304083677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (29, 1), (10613, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p29 (.cons p10613 .nil))))) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p116329 : Nat.Prime 116329 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (37, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p131 .nil)))) (by decide +kernel)
private theorem p304084007 : Nat.Prime 304084007 :=
  certified_prime (a:=5) (f:=[(2, 1), (1307, 1), (116329, 1)]) (.cons p2 (.cons p1307 (.cons p116329 .nil))) (by decide +kernel)
private theorem row4358 : Covered 4358 4359 :=
  one (certified_pair (j:=4358) (d:=165) p304083677 p304084007 (by decide +kernel))
private theorem p304223281 : Nat.Prime 304223281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (41, 1), (43, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p43 (.cons p719 .nil)))))) (by decide +kernel)
private theorem p768241 : Nat.Prime 768241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p97 .nil))))) (by decide +kernel)
private theorem p50703907 : Nat.Prime 50703907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (768241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p768241 .nil)))) (by decide +kernel)
private theorem p304223443 : Nat.Prime 304223443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (50703907, 1)]) (.cons p2 (.cons p3 (.cons p50703907 .nil))) (by decide +kernel)
private theorem row4359 : Covered 4359 4360 :=
  one (certified_pair (j:=4359) (d:=81) p304223281 p304223443 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p304362599 : Nat.Prime 304362599 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (41, 1), (149, 1), (859, 1)]) (.cons p2 (.cons p29 (.cons p41 (.cons p149 (.cons p859 .nil))))) (by decide +kernel)
private theorem p9739 : Nat.Prime 9739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p304363229 : Nat.Prime 304363229 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (601, 1), (9739, 1)]) (.cons p2 (.cons p13 (.cons p601 (.cons p9739 .nil)))) (by decide +kernel)
private theorem row4360 : Covered 4360 4361 :=
  one (certified_pair (j:=4360) (d:=315) p304362599 p304363229 (by decide +kernel))
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p8819 : Nat.Prime 8819 :=
  certified_prime (a:=2) (f:=[(2, 1), (4409, 1)]) (.cons p2 (.cons p4409 .nil)) (by decide +kernel)
private theorem p11711633 : Nat.Prime 11711633 :=
  certified_prime (a:=3) (f:=[(2, 4), (83, 1), (8819, 1)]) (.cons p2 (.cons p83 (.cons p8819 .nil))) (by decide +kernel)
private theorem p304502459 : Nat.Prime 304502459 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (11711633, 1)]) (.cons p2 (.cons p13 (.cons p11711633 .nil))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12149 : Nat.Prime 12149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3037, 1)]) (.cons p2 (.cons p3037 .nil)) (by decide +kernel)
private theorem p304502537 : Nat.Prime 304502537 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (241, 1), (12149, 1)]) (.cons p2 (.cons p13 (.cons p241 (.cons p12149 .nil)))) (by decide +kernel)
private theorem row4361 : Covered 4361 4362 :=
  one (certified_pair (j:=4361) (d:=39) p304502459 p304502537 (by decide +kernel))
private theorem p304642081 : Nat.Prime 304642081 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 3), (5, 1), (97, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p727 .nil))))) (by decide +kernel)
private theorem p6373 : Nat.Prime 6373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p304642147 : Nat.Prime 304642147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (257, 1), (6373, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p257 (.cons p6373 .nil))))) (by decide +kernel)
private theorem row4362 : Covered 4362 4363 :=
  one (certified_pair (j:=4362) (d:=33) p304642081 p304642147 (by decide +kernel))
private theorem p47533 : Nat.Prime 47533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p233 .nil)))) (by decide +kernel)
private theorem p304781597 : Nat.Prime 304781597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (229, 1), (47533, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p47533 .nil)))) (by decide +kernel)
private theorem p8951 : Nat.Prime 8951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p17903 : Nat.Prime 17903 :=
  certified_prime (a:=5) (f:=[(2, 1), (8951, 1)]) (.cons p2 (.cons p8951 .nil)) (by decide +kernel)
private theorem p250643 : Nat.Prime 250643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17903, 1)]) (.cons p2 (.cons p7 (.cons p17903 .nil))) (by decide +kernel)
private theorem p8020577 : Nat.Prime 8020577 :=
  certified_prime (a:=3) (f:=[(2, 5), (250643, 1)]) (.cons p2 (.cons p250643 .nil)) (by decide +kernel)
private theorem p304781927 : Nat.Prime 304781927 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (8020577, 1)]) (.cons p2 (.cons p19 (.cons p8020577 .nil))) (by decide +kernel)
private theorem row4363 : Covered 4363 4364 :=
  one (certified_pair (j:=4363) (d:=165) p304781597 p304781927 (by decide +kernel))
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p624839 : Nat.Prime 624839 :=
  certified_prime (a:=13) (f:=[(2, 1), (151, 1), (2069, 1)]) (.cons p2 (.cons p151 (.cons p2069 .nil))) (by decide +kernel)
private theorem p304921433 : Nat.Prime 304921433 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (624839, 1)]) (.cons p2 (.cons p61 (.cons p624839 .nil))) (by decide +kernel)
private theorem p6098429 : Nat.Prime 6098429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (353, 1), (617, 1)]) (.cons p2 (.cons p7 (.cons p353 (.cons p617 .nil)))) (by decide +kernel)
private theorem p304921451 : Nat.Prime 304921451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (6098429, 1)]) (.cons p2 (.cons p5 (.cons p6098429 .nil))) (by decide +kernel)
private theorem row4364 : Covered 4364 4365 :=
  one (certified_pair (j:=4364) (d:=9) p304921433 p304921451 (by decide +kernel))
private theorem p12911 : Nat.Prime 12911 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (1291, 1)]) (.cons p2 (.cons p5 (.cons p1291 .nil))) (by decide +kernel)
private theorem p305061109 : Nat.Prime 305061109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (179, 1), (12911, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 (.cons p12911 .nil))))) (by decide +kernel)
private theorem p19853 : Nat.Prime 19853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (709, 1)]) (.cons p2 (.cons p7 (.cons p709 .nil))) (by decide +kernel)
private theorem p305061199 : Nat.Prime 305061199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (197, 1), (19853, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p197 (.cons p19853 .nil))))) (by decide +kernel)
private theorem row4365 : Covered 4365 4366 :=
  one (certified_pair (j:=4365) (d:=45) p305061109 p305061199 (by decide +kernel))
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p2384381 : Nat.Prime 2384381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (4111, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p4111 .nil)))) (by decide +kernel)
private theorem p305200769 : Nat.Prime 305200769 :=
  certified_prime (a:=3) (f:=[(2, 7), (2384381, 1)]) (.cons p2 (.cons p2384381 .nil)) (by decide +kernel)
private theorem p165331 : Nat.Prime 165331 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p167 .nil))))) (by decide +kernel)
private theorem p305201027 : Nat.Prime 305201027 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (71, 1), (165331, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p165331 .nil)))) (by decide +kernel)
private theorem row4366 : Covered 4366 4367 :=
  one (certified_pair (j:=4366) (d:=129) p305200769 p305201027 (by decide +kernel))
private theorem p44201 : Nat.Prime 44201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p305340509 : Nat.Prime 305340509 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (157, 1), (44201, 1)]) (.cons p2 (.cons p11 (.cons p157 (.cons p44201 .nil)))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1261739 : Nat.Prime 1261739 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1), (829, 1)]) (.cons p2 (.cons p761 (.cons p829 .nil))) (by decide +kernel)
private theorem p305340839 : Nat.Prime 305340839 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (1261739, 1)]) (.cons p2 (.cons p11 (.cons p1261739 .nil))) (by decide +kernel)
private theorem row4367 : Covered 4367 4368 :=
  one (certified_pair (j:=4367) (d:=165) p305340509 p305340839 (by decide +kernel))
private theorem p925697 : Nat.Prime 925697 :=
  certified_prime (a:=3) (f:=[(2, 13), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p305480011 : Nat.Prime 305480011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (925697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p925697 .nil))))) (by decide +kernel)
private theorem p606113 : Nat.Prime 606113 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p305480953 : Nat.Prime 305480953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (606113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p606113 .nil)))) (by decide +kernel)
private theorem row4368 : Covered 4368 4369 :=
  one (certified_pair (j:=4368) (d:=471) p305480011 p305480953 (by decide +kernel))
private theorem p15073 : Nat.Prime 15073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p4130003 : Nat.Prime 4130003 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (15073, 1)]) (.cons p2 (.cons p137 (.cons p15073 .nil))) (by decide +kernel)
private theorem p305620223 : Nat.Prime 305620223 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (4130003, 1)]) (.cons p2 (.cons p37 (.cons p4130003 .nil))) (by decide +kernel)
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p17189 : Nat.Prime 17189 :=
  certified_prime (a:=2) (f:=[(2, 2), (4297, 1)]) (.cons p2 (.cons p4297 .nil)) (by decide +kernel)
private theorem p305620421 : Nat.Prime 305620421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (127, 1), (17189, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p127 (.cons p17189 .nil))))) (by decide +kernel)
private theorem row4369 : Covered 4369 4370 :=
  one (certified_pair (j:=4369) (d:=99) p305620223 p305620421 (by decide +kernel))
private theorem p244217 : Nat.Prime 244217 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 3), (89, 1)]) (.cons p2 (.cons p7 (.cons p89 .nil))) (by decide +kernel)
private theorem p152879843 : Nat.Prime 152879843 :=
  certified_prime (a:=2) (f:=[(2, 1), (313, 1), (244217, 1)]) (.cons p2 (.cons p313 (.cons p244217 .nil))) (by decide +kernel)
private theorem p305759687 : Nat.Prime 305759687 :=
  certified_prime (a:=5) (f:=[(2, 1), (152879843, 1)]) (.cons p2 (.cons p152879843 .nil)) (by decide +kernel)
private theorem p436801 : Nat.Prime 436801 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (5, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p305760701 : Nat.Prime 305760701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (436801, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p436801 .nil)))) (by decide +kernel)
private theorem row4370 : Covered 4370 4371 :=
  one (certified_pair (j:=4370) (d:=507) p305759687 p305760701 (by decide +kernel))
private theorem p16994449 : Nat.Prime 16994449 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 6), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p305900083 : Nat.Prime 305900083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (16994449, 1)]) (.cons p2 (.cons p3 (.cons p16994449 .nil))) (by decide +kernel)
private theorem p8839 : Nat.Prime 8839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (491, 1)]) (.cons p2 (.cons p3 (.cons p491 .nil))) (by decide +kernel)
private theorem p305900113 : Nat.Prime 305900113 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (7, 1), (103, 1), (8839, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p8839 .nil))))) (by decide +kernel)
private theorem row4371 : Covered 4371 4372 :=
  one (certified_pair (j:=4371) (d:=15) p305900083 p305900113 (by decide +kernel))
private theorem p753793 : Nat.Prime 753793 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p151 .nil)))) (by decide +kernel)
private theorem p306039959 : Nat.Prime 306039959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (753793, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p753793 .nil)))) (by decide +kernel)
private theorem p6955457 : Nat.Prime 6955457 :=
  certified_prime (a:=3) (f:=[(2, 6), (191, 1), (569, 1)]) (.cons p2 (.cons p191 (.cons p569 .nil))) (by decide +kernel)
private theorem p306040109 : Nat.Prime 306040109 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (6955457, 1)]) (.cons p2 (.cons p11 (.cons p6955457 .nil))) (by decide +kernel)
private theorem row4372 : Covered 4372 4373 :=
  one (certified_pair (j:=4372) (d:=75) p306039959 p306040109 (by decide +kernel))
private theorem p9568121 : Nat.Prime 9568121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (251, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p953 .nil)))) (by decide +kernel)
private theorem p306179873 : Nat.Prime 306179873 :=
  certified_prime (a:=3) (f:=[(2, 5), (9568121, 1)]) (.cons p2 (.cons p9568121 .nil)) (by decide +kernel)
private theorem p8087 : Nat.Prime 8087 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (311, 1)]) (.cons p2 (.cons p13 (.cons p311 .nil))) (by decide +kernel)
private theorem p48523 : Nat.Prime 48523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8087, 1)]) (.cons p2 (.cons p3 (.cons p8087 .nil))) (by decide +kernel)
private theorem p306180131 : Nat.Prime 306180131 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (631, 1), (48523, 1)]) (.cons p2 (.cons p5 (.cons p631 (.cons p48523 .nil)))) (by decide +kernel)
private theorem row4373 : Covered 4373 4374 :=
  one (certified_pair (j:=4373) (d:=129) p306179873 p306180131 (by decide +kernel))
private theorem p306319987 : Nat.Prime 306319987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (71, 1), (97, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p97 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p6381667 : Nat.Prime 6381667 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 7), (1459, 1)]) (.cons p2 (.cons p3 (.cons p1459 .nil))) (by decide +kernel)
private theorem p306320017 : Nat.Prime 306320017 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (6381667, 1)]) (.cons p2 (.cons p3 (.cons p6381667 .nil))) (by decide +kernel)
private theorem row4374 : Covered 4374 4375 :=
  one (certified_pair (j:=4374) (d:=15) p306319987 p306320017 (by decide +kernel))
private theorem p306459611 : Nat.Prime 306459611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (409, 1), (74929, 1)]) (.cons p2 (.cons p5 (.cons p409 (.cons p74929 .nil)))) (by decide +kernel)
private theorem p1368127 : Nat.Prime 1368127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 2), (263, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p263 .nil)))) (by decide +kernel)
private theorem p38307557 : Nat.Prime 38307557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1368127, 1)]) (.cons p2 (.cons p7 (.cons p1368127 .nil))) (by decide +kernel)
private theorem p306460457 : Nat.Prime 306460457 :=
  certified_prime (a:=3) (f:=[(2, 3), (38307557, 1)]) (.cons p2 (.cons p38307557 .nil)) (by decide +kernel)
private theorem row4375 : Covered 4375 4376 :=
  one (certified_pair (j:=4375) (d:=423) p306459611 p306460457 (by decide +kernel))
private theorem p6211 : Nat.Prime 6211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p21899987 : Nat.Prime 21899987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (43, 1), (6211, 1)]) (.cons p2 (.cons p41 (.cons p43 (.cons p6211 .nil)))) (by decide +kernel)
private theorem p306599819 : Nat.Prime 306599819 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (21899987, 1)]) (.cons p2 (.cons p7 (.cons p21899987 .nil))) (by decide +kernel)
private theorem p60737 : Nat.Prime 60737 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p306600377 : Nat.Prime 306600377 :=
  certified_prime (a:=3) (f:=[(2, 3), (631, 1), (60737, 1)]) (.cons p2 (.cons p631 (.cons p60737 .nil))) (by decide +kernel)
private theorem row4376 : Covered 4376 4377 :=
  one (certified_pair (j:=4376) (d:=279) p306599819 p306600377 (by decide +kernel))
private theorem p306740107 : Nat.Prime 306740107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (227, 1), (1831, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p227 (.cons p1831 .nil))))) (by decide +kernel)
private theorem p306740281 : Nat.Prime 306740281 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1), (89, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p89 (.cons p373 .nil))))))) (by decide +kernel)
private theorem row4377 : Covered 4377 4378 :=
  one (certified_pair (j:=4377) (d:=87) p306740107 p306740281 (by decide +kernel))
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p290057 : Nat.Prime 290057 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (2789, 1)]) (.cons p2 (.cons p13 (.cons p2789 .nil))) (by decide +kernel)
private theorem p306880307 : Nat.Prime 306880307 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 2), (290057, 1)]) (.cons p2 (.cons p23 (.cons p290057 .nil))) (by decide +kernel)
private theorem p9103 : Nat.Prime 9103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p306880337 : Nat.Prime 306880337 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (43, 1), (9103, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p9103 .nil)))) (by decide +kernel)
private theorem row4378 : Covered 4378 4379 :=
  one (certified_pair (j:=4378) (d:=15) p306880307 p306880337 (by decide +kernel))
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p37579 : Nat.Prime 37579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6263, 1)]) (.cons p2 (.cons p3 (.cons p6263 .nil))) (by decide +kernel)
private theorem p307020431 : Nat.Prime 307020431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (43, 1), (37579, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 (.cons p37579 .nil))))) (by decide +kernel)
private theorem p12589 : Nat.Prime 12589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p1049 .nil))) (by decide +kernel)
private theorem p307020533 : Nat.Prime 307020533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (67, 1), (12589, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p67 (.cons p12589 .nil))))) (by decide +kernel)
private theorem row4379 : Covered 4379 4380 :=
  one (certified_pair (j:=4379) (d:=51) p307020431 p307020533 (by decide +kernel))
private theorem p17659 : Nat.Prime 17659 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p307160647 : Nat.Prime 307160647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (223, 1), (17659, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p223 (.cons p17659 .nil))))) (by decide +kernel)
private theorem p13297 : Nat.Prime 13297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p307160701 : Nat.Prime 307160701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (11, 1), (13297, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13297 .nil)))))) (by decide +kernel)
private theorem row4380 : Covered 4380 4381 :=
  one (certified_pair (j:=4380) (d:=27) p307160647 p307160701 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p76825087 : Nat.Prime 76825087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (311, 1), (3167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p311 (.cons p3167 .nil))))) (by decide +kernel)
private theorem p307300349 : Nat.Prime 307300349 :=
  certified_prime (a:=2) (f:=[(2, 2), (76825087, 1)]) (.cons p2 (.cons p76825087 .nil)) (by decide +kernel)
private theorem p52837 : Nat.Prime 52837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 .nil))))) (by decide +kernel)
private theorem p211349 : Nat.Prime 211349 :=
  certified_prime (a:=2) (f:=[(2, 2), (52837, 1)]) (.cons p2 (.cons p52837 .nil)) (by decide +kernel)
private theorem p307301447 : Nat.Prime 307301447 :=
  certified_prime (a:=5) (f:=[(2, 1), (727, 1), (211349, 1)]) (.cons p2 (.cons p727 (.cons p211349 .nil))) (by decide +kernel)
private theorem row4381 : Covered 4381 4382 :=
  one (certified_pair (j:=4381) (d:=549) p307300349 p307301447 (by decide +kernel))
private theorem p65053 : Nat.Prime 65053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p139 .nil)))) (by decide +kernel)
private theorem p307440479 : Nat.Prime 307440479 :=
  certified_prime (a:=11) (f:=[(2, 1), (17, 1), (139, 1), (65053, 1)]) (.cons p2 (.cons p17 (.cons p139 (.cons p65053 .nil)))) (by decide +kernel)
private theorem p49877 : Nat.Prime 49877 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (337, 1)]) (.cons p2 (.cons p37 (.cons p337 .nil))) (by decide +kernel)
private theorem p307441829 : Nat.Prime 307441829 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (67, 1), (49877, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p49877 .nil)))) (by decide +kernel)
private theorem row4382 : Covered 4382 4383 :=
  one (certified_pair (j:=4382) (d:=675) p307440479 p307441829 (by decide +kernel))
private theorem p434437 : Nat.Prime 434437 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (41, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p883 .nil)))) (by decide +kernel)
private theorem p307581397 : Nat.Prime 307581397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1), (434437, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p434437 .nil)))) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p48869 : Nat.Prime 48869 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (643, 1)]) (.cons p2 (.cons p19 (.cons p643 .nil))) (by decide +kernel)
private theorem p307581487 : Nat.Prime 307581487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1049, 1), (48869, 1)]) (.cons p2 (.cons p3 (.cons p1049 (.cons p48869 .nil)))) (by decide +kernel)
private theorem row4383 : Covered 4383 4384 :=
  one (certified_pair (j:=4383) (d:=45) p307581397 p307581487 (by decide +kernel))
private theorem p15386087 : Nat.Prime 15386087 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (181, 1), (2237, 1)]) (.cons p2 (.cons p19 (.cons p181 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p307721741 : Nat.Prime 307721741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (15386087, 1)]) (.cons p2 (.cons p5 (.cons p15386087 .nil))) (by decide +kernel)
private theorem p157483 : Nat.Prime 157483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p673 .nil)))) (by decide +kernel)
private theorem p307721783 : Nat.Prime 307721783 :=
  certified_prime (a:=5) (f:=[(2, 1), (977, 1), (157483, 1)]) (.cons p2 (.cons p977 (.cons p157483 .nil))) (by decide +kernel)
private theorem row4384 : Covered 4384 4385 :=
  one (certified_pair (j:=4384) (d:=21) p307721741 p307721783 (by decide +kernel))
private theorem p25247 : Nat.Prime 25247 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (971, 1)]) (.cons p2 (.cons p13 (.cons p971 .nil))) (by decide +kernel)
private theorem p307861919 : Nat.Prime 307861919 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (67, 1), (25247, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p67 (.cons p25247 .nil))))) (by decide +kernel)
private theorem p493369 : Nat.Prime 493369 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (61, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p337 .nil)))) (by decide +kernel)
private theorem p5920429 : Nat.Prime 5920429 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (493369, 1)]) (.cons p2 (.cons p3 (.cons p493369 .nil))) (by decide +kernel)
private theorem p307862309 : Nat.Prime 307862309 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (5920429, 1)]) (.cons p2 (.cons p13 (.cons p5920429 .nil))) (by decide +kernel)
private theorem row4385 : Covered 4385 4386 :=
  one (certified_pair (j:=4385) (d:=195) p307861919 p307862309 (by decide +kernel))
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p308002363 : Nat.Prime 308002363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (709, 1), (4259, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p709 (.cons p4259 .nil))))) (by decide +kernel)
private theorem p308002633 : Nat.Prime 308002633 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 2), (181, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p1447 .nil))))) (by decide +kernel)
private theorem row4386 : Covered 4386 4387 :=
  one (certified_pair (j:=4386) (d:=135) p308002363 p308002633 (by decide +kernel))
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p308142599 : Nat.Prime 308142599 :=
  certified_prime (a:=7) (f:=[(2, 1), (61, 1), (761, 1), (3319, 1)]) (.cons p2 (.cons p61 (.cons p761 (.cons p3319 .nil)))) (by decide +kernel)
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p19597 : Nat.Prime 19597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 .nil)))) (by decide +kernel)
private theorem p308143229 : Nat.Prime 308143229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3931, 1), (19597, 1)]) (.cons p2 (.cons p3931 (.cons p19597 .nil))) (by decide +kernel)
private theorem row4387 : Covered 4387 4388 :=
  one (certified_pair (j:=4387) (d:=315) p308142599 p308143229 (by decide +kernel))
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p308283317 : Nat.Prime 308283317 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (157, 1), (4057, 1)]) (.cons p2 (.cons p11 (.cons p157 (.cons p4057 .nil)))) (by decide +kernel)
private theorem p292489 : Nat.Prime 292489 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (1741, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p308283407 : Nat.Prime 308283407 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (31, 1), (292489, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p292489 .nil)))) (by decide +kernel)
private theorem row4388 : Covered 4388 4389 :=
  one (certified_pair (j:=4388) (d:=45) p308283317 p308283407 (by decide +kernel))
private theorem p311539 : Nat.Prime 311539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p379 .nil)))) (by decide +kernel)
private theorem p308423611 : Nat.Prime 308423611 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (311539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p311539 .nil))))) (by decide +kernel)
private theorem p9199 : Nat.Prime 9199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p308424073 : Nat.Prime 308424073 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (127, 1), (9199, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p127 (.cons p9199 .nil))))) (by decide +kernel)
private theorem row4389 : Covered 4389 4390 :=
  one (certified_pair (j:=4389) (d:=231) p308423611 p308424073 (by decide +kernel))
private theorem p717589 : Nat.Prime 717589 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (31, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p643 .nil)))) (by decide +kernel)
private theorem p308563271 : Nat.Prime 308563271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1), (717589, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p717589 .nil)))) (by decide +kernel)
private theorem p2268863 : Nat.Prime 2268863 :=
  certified_prime (a:=5) (f:=[(2, 1), (167, 1), (6793, 1)]) (.cons p2 (.cons p167 (.cons p6793 .nil))) (by decide +kernel)
private theorem p4537727 : Nat.Prime 4537727 :=
  certified_prime (a:=5) (f:=[(2, 1), (2268863, 1)]) (.cons p2 (.cons p2268863 .nil)) (by decide +kernel)
private theorem p308565437 : Nat.Prime 308565437 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (4537727, 1)]) (.cons p2 (.cons p17 (.cons p4537727 .nil))) (by decide +kernel)
private theorem row4390 : Covered 4390 4391 :=
  one (certified_pair (j:=4390) (d:=1083) p308563271 p308565437 (by decide +kernel))
private theorem p308704667 : Nat.Prime 308704667 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (23, 1), (79, 1), (263, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p23 (.cons p79 (.cons p263 .nil)))))) (by decide +kernel)
private theorem p482351 : Nat.Prime 482351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (877, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p877 .nil)))) (by decide +kernel)
private theorem p964703 : Nat.Prime 964703 :=
  certified_prime (a:=5) (f:=[(2, 1), (482351, 1)]) (.cons p2 (.cons p482351 .nil)) (by decide +kernel)
private theorem p1929407 : Nat.Prime 1929407 :=
  certified_prime (a:=5) (f:=[(2, 1), (964703, 1)]) (.cons p2 (.cons p964703 .nil)) (by decide +kernel)
private theorem p38588141 : Nat.Prime 38588141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1929407, 1)]) (.cons p2 (.cons p5 (.cons p1929407 .nil))) (by decide +kernel)
private theorem p308705129 : Nat.Prime 308705129 :=
  certified_prime (a:=3) (f:=[(2, 3), (38588141, 1)]) (.cons p2 (.cons p38588141 .nil)) (by decide +kernel)
private theorem row4391 : Covered 4391 4392 :=
  one (certified_pair (j:=4391) (d:=231) p308704667 p308705129 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p134047 : Nat.Prime 134047 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p677 .nil)))) (by decide +kernel)
private theorem p536189 : Nat.Prime 536189 :=
  certified_prime (a:=2) (f:=[(2, 2), (134047, 1)]) (.cons p2 (.cons p134047 .nil)) (by decide +kernel)
private theorem p4289513 : Nat.Prime 4289513 :=
  certified_prime (a:=3) (f:=[(2, 3), (536189, 1)]) (.cons p2 (.cons p536189 .nil)) (by decide +kernel)
private theorem p308844937 : Nat.Prime 308844937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (4289513, 1)]) (.cons p2 (.cons p3 (.cons p4289513 .nil))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p308846011 : Nat.Prime 308846011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (199, 1), (4703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p199 (.cons p4703 .nil)))))) (by decide +kernel)
private theorem row4392 : Covered 4392 4393 :=
  one (certified_pair (j:=4392) (d:=537) p308844937 p308846011 (by decide +kernel))
private theorem p22481 : Nat.Prime 22481 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p281 .nil))) (by decide +kernel)
private theorem p44963 : Nat.Prime 44963 :=
  certified_prime (a:=2) (f:=[(2, 1), (22481, 1)]) (.cons p2 (.cons p22481 .nil)) (by decide +kernel)
private theorem p308985737 : Nat.Prime 308985737 :=
  certified_prime (a:=3) (f:=[(2, 3), (859, 1), (44963, 1)]) (.cons p2 (.cons p859 (.cons p44963 .nil))) (by decide +kernel)
private theorem p15787 : Nat.Prime 15787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (877, 1)]) (.cons p2 (.cons p3 (.cons p877 .nil))) (by decide +kernel)
private theorem p94723 : Nat.Prime 94723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (15787, 1)]) (.cons p2 (.cons p3 (.cons p15787 .nil))) (by decide +kernel)
private theorem p308986427 : Nat.Prime 308986427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (233, 1), (94723, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p94723 .nil)))) (by decide +kernel)
private theorem row4393 : Covered 4393 4394 :=
  one (certified_pair (j:=4393) (d:=345) p308985737 p308986427 (by decide +kernel))
private theorem p227299 : Nat.Prime 227299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p881 .nil)))) (by decide +kernel)
private theorem p309126641 : Nat.Prime 309126641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (227299, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p227299 .nil)))) (by decide +kernel)
private theorem p8677 : Nat.Prime 8677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p309126803 : Nat.Prime 309126803 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (379, 1), (8677, 1)]) (.cons p2 (.cons p47 (.cons p379 (.cons p8677 .nil)))) (by decide +kernel)
private theorem row4394 : Covered 4394 4395 :=
  one (certified_pair (j:=4394) (d:=81) p309126641 p309126803 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p309266989 : Nat.Prime 309266989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (79, 1), (113, 1), (2887, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p113 (.cons p2887 .nil))))) (by decide +kernel)
private theorem p320153 : Nat.Prime 320153 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (5717, 1)]) (.cons p2 (.cons p7 (.cons p5717 .nil))) (by decide +kernel)
private theorem p309267799 : Nat.Prime 309267799 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (23, 1), (320153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p320153 .nil))))) (by decide +kernel)
private theorem row4395 : Covered 4395 4396 :=
  one (certified_pair (j:=4395) (d:=405) p309266989 p309267799 (by decide +kernel))
private theorem p154703963 : Nat.Prime 154703963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (137, 1), (1021, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p137 (.cons p1021 .nil))))) (by decide +kernel)
private theorem p309407927 : Nat.Prime 309407927 :=
  certified_prime (a:=5) (f:=[(2, 1), (154703963, 1)]) (.cons p2 (.cons p154703963 .nil)) (by decide +kernel)
private theorem p991693 : Nat.Prime 991693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p163 .nil)))) (by decide +kernel)
private theorem p5950159 : Nat.Prime 5950159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (991693, 1)]) (.cons p2 (.cons p3 (.cons p991693 .nil))) (by decide +kernel)
private theorem p309408269 : Nat.Prime 309408269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (5950159, 1)]) (.cons p2 (.cons p13 (.cons p5950159 .nil))) (by decide +kernel)
private theorem row4396 : Covered 4396 4397 :=
  one (certified_pair (j:=4396) (d:=171) p309407927 p309408269 (by decide +kernel))
private theorem p309548819 : Nat.Prime 309548819 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1217, 1), (7481, 1)]) (.cons p2 (.cons p17 (.cons p1217 (.cons p7481 .nil)))) (by decide +kernel)
private theorem p2763829 : Nat.Prime 2763829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (157, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p163 .nil)))) (by decide +kernel)
private theorem p309548849 : Nat.Prime 309548849 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (2763829, 1)]) (.cons p2 (.cons p7 (.cons p2763829 .nil))) (by decide +kernel)
private theorem row4397 : Covered 4397 4398 :=
  one (certified_pair (j:=4397) (d:=15) p309548819 p309548849 (by decide +kernel))
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p109819 : Nat.Prime 109819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (6101, 1)]) (.cons p2 (.cons p3 (.cons p6101 .nil))) (by decide +kernel)
private theorem p309689581 : Nat.Prime 309689581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (109819, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p109819 .nil))))) (by decide +kernel)
private theorem p521363 : Nat.Prime 521363 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (89, 1), (101, 1)]) (.cons p2 (.cons p29 (.cons p89 (.cons p101 .nil)))) (by decide +kernel)
private theorem p309689623 : Nat.Prime 309689623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (521363, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p521363 .nil)))) (by decide +kernel)
private theorem row4398 : Covered 4398 4399 :=
  one (certified_pair (j:=4398) (d:=21) p309689581 p309689623 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p154915121 : Nat.Prime 154915121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (59, 1), (1427, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p59 (.cons p1427 .nil))))) (by decide +kernel)
private theorem p309830243 : Nat.Prime 309830243 :=
  certified_prime (a:=2) (f:=[(2, 1), (154915121, 1)]) (.cons p2 (.cons p154915121 .nil)) (by decide +kernel)
private theorem p12413 : Nat.Prime 12413 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (107, 1)]) (.cons p2 (.cons p29 (.cons p107 .nil))) (by decide +kernel)
private theorem p148957 : Nat.Prime 148957 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (12413, 1)]) (.cons p2 (.cons p3 (.cons p12413 .nil))) (by decide +kernel)
private theorem p309830561 : Nat.Prime 309830561 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (13, 1), (148957, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p148957 .nil)))) (by decide +kernel)
private theorem row4399 : Covered 4399 4400 :=
  one (certified_pair (j:=4399) (d:=159) p309830243 p309830561 (by decide +kernel))
private theorem p1823357 : Nat.Prime 1823357 :=
  certified_prime (a:=2) (f:=[(2, 2), (599, 1), (761, 1)]) (.cons p2 (.cons p599 (.cons p761 .nil))) (by decide +kernel)
private theorem p309970691 : Nat.Prime 309970691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (1823357, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1823357 .nil)))) (by decide +kernel)
private theorem p254911 : Nat.Prime 254911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p293 .nil))))) (by decide +kernel)
private theorem p309971777 : Nat.Prime 309971777 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1), (254911, 1)]) (.cons p2 (.cons p19 (.cons p254911 .nil))) (by decide +kernel)
private theorem row4400 : Covered 4400 4401 :=
  one (certified_pair (j:=4400) (d:=543) p309970691 p309971777 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p310111609 : Nat.Prime 310111609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2591, 1), (4987, 1)]) (.cons p2 (.cons p3 (.cons p2591 (.cons p4987 .nil)))) (by decide +kernel)
private theorem p310112587 : Nat.Prime 310112587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (701, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p701 (.cons p3511 .nil))))) (by decide +kernel)
private theorem row4401 : Covered 4401 4402 :=
  one (certified_pair (j:=4401) (d:=489) p310111609 p310112587 (by decide +kernel))
private theorem p41257 : Nat.Prime 41257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p15512633 : Nat.Prime 15512633 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (41257, 1)]) (.cons p2 (.cons p47 (.cons p41257 .nil))) (by decide +kernel)
private theorem p310252661 : Nat.Prime 310252661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (15512633, 1)]) (.cons p2 (.cons p5 (.cons p15512633 .nil))) (by decide +kernel)
private theorem p8971 : Nat.Prime 8971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p1184173 : Nat.Prime 1184173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (8971, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8971 .nil)))) (by decide +kernel)
private theorem p310253327 : Nat.Prime 310253327 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1), (1184173, 1)]) (.cons p2 (.cons p131 (.cons p1184173 .nil))) (by decide +kernel)
private theorem row4402 : Covered 4402 4403 :=
  one (certified_pair (j:=4402) (d:=333) p310252661 p310253327 (by decide +kernel))
private theorem p49663 : Nat.Prime 49663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p89 .nil)))) (by decide +kernel)
private theorem p310393751 : Nat.Prime 310393751 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 5), (49663, 1)]) (.cons p2 (.cons p5 (.cons p49663 .nil))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p268507 : Nat.Prime 268507 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (2131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2131 .nil)))) (by decide +kernel)
private theorem p310394093 : Nat.Prime 310394093 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 2), (268507, 1)]) (.cons p2 (.cons p17 (.cons p268507 .nil))) (by decide +kernel)
private theorem row4403 : Covered 4403 4404 :=
  one (certified_pair (j:=4403) (d:=171) p310393751 p310394093 (by decide +kernel))
private theorem p310534831 : Nat.Prime 310534831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (71, 1), (97, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p97 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p310534933 : Nat.Prime 310534933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (331, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p331 (.cons p2113 .nil))))) (by decide +kernel)
private theorem row4404 : Covered 4404 4405 :=
  one (certified_pair (j:=4404) (d:=51) p310534831 p310534933 (by decide +kernel))
private theorem p8175677 : Nat.Prime 8175677 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (47533, 1)]) (.cons p2 (.cons p43 (.cons p47533 .nil))) (by decide +kernel)
private theorem p310675727 : Nat.Prime 310675727 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (8175677, 1)]) (.cons p2 (.cons p19 (.cons p8175677 .nil))) (by decide +kernel)
private theorem p913753 : Nat.Prime 913753 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p310676021 : Nat.Prime 310676021 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (17, 1), (913753, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p913753 .nil)))) (by decide +kernel)
private theorem row4405 : Covered 4405 4406 :=
  one (certified_pair (j:=4405) (d:=147) p310675727 p310676021 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p126143 : Nat.Prime 126143 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (1069, 1)]) (.cons p2 (.cons p59 (.cons p1069 .nil))) (by decide +kernel)
private theorem p1766003 : Nat.Prime 1766003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (126143, 1)]) (.cons p2 (.cons p7 (.cons p126143 .nil))) (by decide +kernel)
private theorem p310816529 : Nat.Prime 310816529 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (1766003, 1)]) (.cons p2 (.cons p11 (.cons p1766003 .nil))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p42139 : Nat.Prime 42139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2341, 1)]) (.cons p2 (.cons p3 (.cons p2341 .nil))) (by decide +kernel)
private theorem p155408633 : Nat.Prime 155408633 :=
  certified_prime (a:=3) (f:=[(2, 3), (461, 1), (42139, 1)]) (.cons p2 (.cons p461 (.cons p42139 .nil))) (by decide +kernel)
private theorem p310817267 : Nat.Prime 310817267 :=
  certified_prime (a:=2) (f:=[(2, 1), (155408633, 1)]) (.cons p2 (.cons p155408633 .nil)) (by decide +kernel)
private theorem row4406 : Covered 4406 4407 :=
  one (certified_pair (j:=4406) (d:=369) p310816529 p310817267 (by decide +kernel))
private theorem p3455087 : Nat.Prime 3455087 :=
  certified_prime (a:=5) (f:=[(2, 1), (193, 1), (8951, 1)]) (.cons p2 (.cons p193 (.cons p8951 .nil))) (by decide +kernel)
private theorem p310957831 : Nat.Prime 310957831 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (5, 1), (3455087, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3455087 .nil)))) (by decide +kernel)
private theorem p18121 : Nat.Prime 18121 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p181211 : Nat.Prime 181211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (18121, 1)]) (.cons p2 (.cons p5 (.cons p18121 .nil))) (by decide +kernel)
private theorem p310958077 : Nat.Prime 310958077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (181211, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p181211 .nil))))) (by decide +kernel)
private theorem row4407 : Covered 4407 4408 :=
  one (certified_pair (j:=4407) (d:=123) p310957831 p310958077 (by decide +kernel))
private theorem p248879 : Nat.Prime 248879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (613, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p613 .nil)))) (by decide +kernel)
private theorem p311098751 : Nat.Prime 311098751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 4), (248879, 1)]) (.cons p2 (.cons p5 (.cons p248879 .nil))) (by decide +kernel)
private theorem p96137 : Nat.Prime 96137 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (197, 1)]) (.cons p2 (.cons p61 (.cons p197 .nil))) (by decide +kernel)
private theorem p311099333 : Nat.Prime 311099333 :=
  certified_prime (a:=2) (f:=[(2, 2), (809, 1), (96137, 1)]) (.cons p2 (.cons p809 (.cons p96137 .nil))) (by decide +kernel)
private theorem row4408 : Covered 4408 4409 :=
  one (certified_pair (j:=4408) (d:=291) p311098751 p311099333 (by decide +kernel))
private theorem p311240141 : Nat.Prime 311240141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (23, 1), (149, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p149 (.cons p239 .nil)))))) (by decide +kernel)
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p311240183 : Nat.Prime 311240183 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (17, 1), (139, 1), (5987, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p139 (.cons p5987 .nil))))) (by decide +kernel)
private theorem row4409 : Covered 4409 4410 :=
  one (certified_pair (j:=4409) (d:=21) p311240141 p311240183 (by decide +kernel))
private theorem p40013 : Nat.Prime 40013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1429, 1)]) (.cons p2 (.cons p7 (.cons p1429 .nil))) (by decide +kernel)
private theorem p311381167 : Nat.Prime 311381167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1297, 1), (40013, 1)]) (.cons p2 (.cons p3 (.cons p1297 (.cons p40013 .nil)))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p133069 : Nat.Prime 133069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p853 .nil)))) (by decide +kernel)
private theorem p311381461 : Nat.Prime 311381461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (133069, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p133069 .nil))))) (by decide +kernel)
private theorem row4410 : Covered 4410 4411 :=
  one (certified_pair (j:=4410) (d:=147) p311381167 p311381461 (by decide +kernel))
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p311522429 : Nat.Prime 311522429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (89, 1), (3049, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p89 (.cons p3049 .nil))))) (by decide +kernel)
private theorem p152857 : Nat.Prime 152857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p311522567 : Nat.Prime 311522567 :=
  certified_prime (a:=5) (f:=[(2, 1), (1019, 1), (152857, 1)]) (.cons p2 (.cons p1019 (.cons p152857 .nil))) (by decide +kernel)
private theorem row4411 : Covered 4411 4412 :=
  one (certified_pair (j:=4411) (d:=69) p311522429 p311522567 (by decide +kernel))
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p7127 : Nat.Prime 7127 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (509, 1)]) (.cons p2 (.cons p7 (.cons p509 .nil))) (by decide +kernel)
private theorem p311663711 : Nat.Prime 311663711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (4373, 1), (7127, 1)]) (.cons p2 (.cons p5 (.cons p4373 (.cons p7127 .nil)))) (by decide +kernel)
private theorem p311663717 : Nat.Prime 311663717 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 2), (97, 2)]) (.cons p2 (.cons p7 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem row4412 : Covered 4412 4413 :=
  one (certified_pair (j:=4412) (d:=3) p311663711 p311663717 (by decide +kernel))
private theorem p41081 : Nat.Prime 41081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p311804791 : Nat.Prime 311804791 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1), (41081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p41081 .nil)))))) (by decide +kernel)
private theorem p29527 : Nat.Prime 29527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p25983761 : Nat.Prime 25983761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (29527, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29527 .nil)))) (by decide +kernel)
private theorem p311805133 : Nat.Prime 311805133 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (25983761, 1)]) (.cons p2 (.cons p3 (.cons p25983761 .nil))) (by decide +kernel)
private theorem row4413 : Covered 4413 4414 :=
  one (certified_pair (j:=4413) (d:=171) p311804791 p311805133 (by decide +kernel))
private theorem p30643 : Nat.Prime 30643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5107, 1)]) (.cons p2 (.cons p3 (.cons p5107 .nil))) (by decide +kernel)
private theorem p311945741 : Nat.Prime 311945741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (509, 1), (30643, 1)]) (.cons p2 (.cons p5 (.cons p509 (.cons p30643 .nil)))) (by decide +kernel)
private theorem p311946743 : Nat.Prime 311946743 :=
  certified_prime (a:=5) (f:=[(2, 1), (197, 2), (4019, 1)]) (.cons p2 (.cons p197 (.cons p4019 .nil))) (by decide +kernel)
private theorem row4414 : Covered 4414 4415 :=
  one (certified_pair (j:=4414) (d:=501) p311945741 p311946743 (by decide +kernel))
private theorem p312087401 : Nat.Prime 312087401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (89, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p197 .nil)))) (by decide +kernel)
private theorem p147629 : Nat.Prime 147629 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (167, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p167 .nil)))) (by decide +kernel)
private theorem p312087707 : Nat.Prime 312087707 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (151, 1), (147629, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p147629 .nil)))) (by decide +kernel)
private theorem row4415 : Covered 4415 4416 :=
  one (certified_pair (j:=4415) (d:=153) p312087401 p312087707 (by decide +kernel))
private theorem p1239001 : Nat.Prime 1239001 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 3), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 .nil))))) (by decide +kernel)
private theorem p312228253 : Nat.Prime 312228253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (1239001, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1239001 .nil)))) (by decide +kernel)
private theorem p52038257 : Nat.Prime 52038257 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 2), (1759, 1)]) (.cons p2 (.cons p43 (.cons p1759 .nil))) (by decide +kernel)
private theorem p312229543 : Nat.Prime 312229543 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (52038257, 1)]) (.cons p2 (.cons p3 (.cons p52038257 .nil))) (by decide +kernel)
private theorem row4416 : Covered 4416 4417 :=
  one (certified_pair (j:=4416) (d:=645) p312228253 p312229543 (by decide +kernel))
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p312369767 : Nat.Prime 312369767 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (2371, 1), (3467, 1)]) (.cons p2 (.cons p19 (.cons p2371 (.cons p3467 .nil)))) (by decide +kernel)
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p312370781 : Nat.Prime 312370781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (101, 1), (2621, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p101 (.cons p2621 .nil))))) (by decide +kernel)
private theorem row4417 : Covered 4417 4418 :=
  one (certified_pair (j:=4417) (d:=507) p312369767 p312370781 (by decide +kernel))
private theorem p7109 : Nat.Prime 7109 :=
  certified_prime (a:=2) (f:=[(2, 2), (1777, 1)]) (.cons p2 (.cons p1777 .nil)) (by decide +kernel)
private theorem p156255821 : Nat.Prime 156255821 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (157, 1), (7109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p157 (.cons p7109 .nil))))) (by decide +kernel)
private theorem p312511643 : Nat.Prime 312511643 :=
  certified_prime (a:=2) (f:=[(2, 1), (156255821, 1)]) (.cons p2 (.cons p156255821 .nil)) (by decide +kernel)
private theorem p312511721 : Nat.Prime 312511721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (109, 1), (229, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p229 (.cons p313 .nil))))) (by decide +kernel)
private theorem row4418 : Covered 4418 4419 :=
  one (certified_pair (j:=4418) (d:=39) p312511643 p312511721 (by decide +kernel))
private theorem p4397 : Nat.Prime 4397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p157 .nil))) (by decide +kernel)
private theorem p312653083 : Nat.Prime 312653083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1693, 1), (4397, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1693 (.cons p4397 .nil))))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p11897 : Nat.Prime 11897 :=
  certified_prime (a:=3) (f:=[(2, 3), (1487, 1)]) (.cons p2 (.cons p1487 .nil)) (by decide +kernel)
private theorem p312653161 : Nat.Prime 312653161 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (73, 1), (11897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p11897 .nil))))) (by decide +kernel)
private theorem row4419 : Covered 4419 4420 :=
  one (certified_pair (j:=4419) (d:=39) p312653083 p312653161 (by decide +kernel))
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p26347 : Nat.Prime 26347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4391, 1)]) (.cons p2 (.cons p3 (.cons p4391 .nil))) (by decide +kernel)
private theorem p105389 : Nat.Prime 105389 :=
  certified_prime (a:=2) (f:=[(2, 2), (26347, 1)]) (.cons p2 (.cons p26347 .nil)) (by decide +kernel)
private theorem p22342469 : Nat.Prime 22342469 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (105389, 1)]) (.cons p2 (.cons p53 (.cons p105389 .nil))) (by decide +kernel)
private theorem p312794567 : Nat.Prime 312794567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (22342469, 1)]) (.cons p2 (.cons p7 (.cons p22342469 .nil))) (by decide +kernel)
private theorem p1563973 : Nat.Prime 1563973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p59 .nil)))) (by decide +kernel)
private theorem p15639731 : Nat.Prime 15639731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1563973, 1)]) (.cons p2 (.cons p5 (.cons p1563973 .nil))) (by decide +kernel)
private theorem p312794621 : Nat.Prime 312794621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (15639731, 1)]) (.cons p2 (.cons p5 (.cons p15639731 .nil))) (by decide +kernel)
private theorem row4420 : Covered 4420 4421 :=
  one (certified_pair (j:=4420) (d:=27) p312794567 p312794621 (by decide +kernel))
private theorem p14593 : Nat.Prime 14593 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p87559 : Nat.Prime 87559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14593, 1)]) (.cons p2 (.cons p3 (.cons p14593 .nil))) (by decide +kernel)
private theorem p312935867 : Nat.Prime 312935867 :=
  certified_prime (a:=2) (f:=[(2, 1), (1787, 1), (87559, 1)]) (.cons p2 (.cons p1787 (.cons p87559 .nil))) (by decide +kernel)
private theorem p15773 : Nat.Prime 15773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3943, 1)]) (.cons p2 (.cons p3943 .nil)) (by decide +kernel)
private theorem p39117041 : Nat.Prime 39117041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (31, 1), (15773, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p15773 .nil)))) (by decide +kernel)
private theorem p312936329 : Nat.Prime 312936329 :=
  certified_prime (a:=3) (f:=[(2, 3), (39117041, 1)]) (.cons p2 (.cons p39117041 .nil)) (by decide +kernel)
private theorem row4421 : Covered 4421 4422 :=
  one (certified_pair (j:=4421) (d:=231) p312935867 p312936329 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p6047 : Nat.Prime 6047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3023, 1)]) (.cons p2 (.cons p3023 .nil)) (by decide +kernel)
private theorem p8629 : Nat.Prime 8629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p313077379 : Nat.Prime 313077379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6047, 1), (8629, 1)]) (.cons p2 (.cons p3 (.cons p6047 (.cons p8629 .nil)))) (by decide +kernel)
private theorem p271769 : Nat.Prime 271769 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p211 .nil)))) (by decide +kernel)
private theorem p313077889 : Nat.Prime 313077889 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (271769, 1)]) (.cons p2 (.cons p3 (.cons p271769 .nil))) (by decide +kernel)
private theorem row4422 : Covered 4422 4423 :=
  one (certified_pair (j:=4422) (d:=255) p313077379 p313077889 (by decide +kernel))
private theorem p360851 : Nat.Prime 360851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (1031, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p721703 : Nat.Prime 721703 :=
  certified_prime (a:=5) (f:=[(2, 1), (360851, 1)]) (.cons p2 (.cons p360851 .nil)) (by decide +kernel)
private theorem p313219103 : Nat.Prime 313219103 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (721703, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p721703 .nil)))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p20743 : Nat.Prime 20743 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3457, 1)]) (.cons p2 (.cons p3 (.cons p3457 .nil))) (by decide +kernel)
private theorem p313219301 : Nat.Prime 313219301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (151, 1), (20743, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p20743 .nil)))) (by decide +kernel)
private theorem row4423 : Covered 4423 4424 :=
  one (certified_pair (j:=4423) (d:=99) p313219103 p313219301 (by decide +kernel))
private theorem p14533 : Nat.Prime 14533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p313360547 : Nat.Prime 313360547 :=
  certified_prime (a:=2) (f:=[(2, 1), (10781, 1), (14533, 1)]) (.cons p2 (.cons p10781 (.cons p14533 .nil))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p313361057 : Nat.Prime 313361057 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1), (107, 1), (1289, 1)]) (.cons p2 (.cons p71 (.cons p107 (.cons p1289 .nil)))) (by decide +kernel)
private theorem row4424 : Covered 4424 4425 :=
  one (certified_pair (j:=4424) (d:=255) p313360547 p313361057 (by decide +kernel))
private theorem p187951 : Nat.Prime 187951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p179 .nil))))) (by decide +kernel)
private theorem p313502269 : Nat.Prime 313502269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (139, 1), (187951, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p187951 .nil)))) (by decide +kernel)
private theorem p313502599 : Nat.Prime 313502599 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (857, 1), (20323, 1)]) (.cons p2 (.cons p3 (.cons p857 (.cons p20323 .nil)))) (by decide +kernel)
private theorem row4425 : Covered 4425 4426 :=
  one (certified_pair (j:=4425) (d:=165) p313502269 p313502599 (by decide +kernel))
private theorem p22741 : Nat.Prime 22741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p379 .nil)))) (by decide +kernel)
private theorem p313643873 : Nat.Prime 313643873 :=
  certified_prime (a:=3) (f:=[(2, 5), (431, 1), (22741, 1)]) (.cons p2 (.cons p431 (.cons p22741 .nil))) (by decide +kernel)
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p214531 : Nat.Prime 214531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7151 .nil)))) (by decide +kernel)
private theorem p313644323 : Nat.Prime 313644323 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (43, 1), (214531, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p214531 .nil)))) (by decide +kernel)
private theorem row4426 : Covered 4426 4427 :=
  one (certified_pair (j:=4426) (d:=225) p313643873 p313644323 (by decide +kernel))
private theorem p313785761 : Nat.Prime 313785761 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1), (233, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p233 (.cons p443 .nil))))) (by decide +kernel)
private theorem p313785827 : Nat.Prime 313785827 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (37, 1), (263, 1), (701, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p263 (.cons p701 .nil))))) (by decide +kernel)
private theorem row4427 : Covered 4427 4428 :=
  one (certified_pair (j:=4427) (d:=33) p313785761 p313785827 (by decide +kernel))
private theorem p1635037 : Nat.Prime 1635037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (47, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p223 .nil))))) (by decide +kernel)
private theorem p26160593 : Nat.Prime 26160593 :=
  certified_prime (a:=3) (f:=[(2, 4), (1635037, 1)]) (.cons p2 (.cons p1635037 .nil)) (by decide +kernel)
private theorem p52321187 : Nat.Prime 52321187 :=
  certified_prime (a:=2) (f:=[(2, 1), (26160593, 1)]) (.cons p2 (.cons p26160593 .nil)) (by decide +kernel)
private theorem p313927123 : Nat.Prime 313927123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (52321187, 1)]) (.cons p2 (.cons p3 (.cons p52321187 .nil))) (by decide +kernel)
private theorem p313927921 : Nat.Prime 313927921 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (5, 1), (23, 1), (71, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p71 (.cons p89 .nil)))))) (by decide +kernel)
private theorem row4428 : Covered 4428 4429 :=
  one (certified_pair (j:=4428) (d:=399) p313927123 p313927921 (by decide +kernel))
private theorem p10259 : Nat.Prime 10259 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (223, 1)]) (.cons p2 (.cons p23 (.cons p223 .nil))) (by decide +kernel)
private theorem p15307 : Nat.Prime 15307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2551, 1)]) (.cons p2 (.cons p3 (.cons p2551 .nil))) (by decide +kernel)
private theorem p314069027 : Nat.Prime 314069027 :=
  certified_prime (a:=2) (f:=[(2, 1), (10259, 1), (15307, 1)]) (.cons p2 (.cons p10259 (.cons p15307 .nil))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p314069537 : Nat.Prime 314069537 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 2), (29, 1), (2797, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p2797 .nil)))) (by decide +kernel)
private theorem row4429 : Covered 4429 4430 :=
  one (certified_pair (j:=4429) (d:=255) p314069027 p314069537 (by decide +kernel))
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p22443647 : Nat.Prime 22443647 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (191, 1), (1433, 1)]) (.cons p2 (.cons p41 (.cons p191 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p314211059 : Nat.Prime 314211059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (22443647, 1)]) (.cons p2 (.cons p7 (.cons p22443647 .nil))) (by decide +kernel)
private theorem p19638193 : Nat.Prime 19638193 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (211, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 (.cons p277 .nil))))) (by decide +kernel)
private theorem p314211089 : Nat.Prime 314211089 :=
  certified_prime (a:=3) (f:=[(2, 4), (19638193, 1)]) (.cons p2 (.cons p19638193 .nil)) (by decide +kernel)
private theorem row4430 : Covered 4430 4431 :=
  one (certified_pair (j:=4430) (d:=15) p314211059 p314211089 (by decide +kernel))
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p314352667 : Nat.Prime 314352667 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (37, 1), (113, 1), (4177, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p113 (.cons p4177 .nil))))) (by decide +kernel)
private theorem p13217 : Nat.Prime 13217 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p314353129 : Nat.Prime 314353129 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (991, 1), (13217, 1)]) (.cons p2 (.cons p3 (.cons p991 (.cons p13217 .nil)))) (by decide +kernel)
private theorem row4431 : Covered 4431 4432 :=
  one (certified_pair (j:=4431) (d:=231) p314352667 p314353129 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p204749 : Nat.Prime 204749 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (3011, 1)]) (.cons p2 (.cons p17 (.cons p3011 .nil))) (by decide +kernel)
private theorem p78623617 : Nat.Prime 78623617 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 1), (204749, 1)]) (.cons p2 (.cons p3 (.cons p204749 .nil))) (by decide +kernel)
private theorem p314494469 : Nat.Prime 314494469 :=
  certified_prime (a:=2) (f:=[(2, 2), (78623617, 1)]) (.cons p2 (.cons p78623617 .nil)) (by decide +kernel)
private theorem p1099633 : Nat.Prime 1099633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (31, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p739 .nil)))) (by decide +kernel)
private theorem p314495039 : Nat.Prime 314495039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (13, 1), (1099633, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1099633 .nil)))) (by decide +kernel)
private theorem row4432 : Covered 4432 4433 :=
  one (certified_pair (j:=4432) (d:=285) p314494469 p314495039 (by decide +kernel))
private theorem p600451 : Nat.Prime 600451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (4003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4003 .nil)))) (by decide +kernel)
private theorem p157318163 : Nat.Prime 157318163 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (600451, 1)]) (.cons p2 (.cons p131 (.cons p600451 .nil))) (by decide +kernel)
private theorem p314636327 : Nat.Prime 314636327 :=
  certified_prime (a:=5) (f:=[(2, 1), (157318163, 1)]) (.cons p2 (.cons p157318163 .nil)) (by decide +kernel)
private theorem p78659239 : Nat.Prime 78659239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (41, 1), (2687, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p41 (.cons p2687 .nil)))))) (by decide +kernel)
private theorem p314636957 : Nat.Prime 314636957 :=
  certified_prime (a:=2) (f:=[(2, 2), (78659239, 1)]) (.cons p2 (.cons p78659239 .nil)) (by decide +kernel)
private theorem row4433 : Covered 4433 4434 :=
  one (certified_pair (j:=4433) (d:=315) p314636327 p314636957 (by decide +kernel))
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p314778547 : Nat.Prime 314778547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2857, 1), (6121, 1)]) (.cons p2 (.cons p3 (.cons p2857 (.cons p6121 .nil)))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p21787 : Nat.Prime 21787 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p3631 .nil))) (by decide +kernel)
private theorem p314778577 : Nat.Prime 314778577 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (43, 1), (21787, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p21787 .nil))))) (by decide +kernel)
private theorem row4434 : Covered 4434 4435 :=
  one (certified_pair (j:=4434) (d:=15) p314778547 p314778577 (by decide +kernel))
private theorem p38593 : Nat.Prime 38593 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p231559 : Nat.Prime 231559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (38593, 1)]) (.cons p2 (.cons p3 (.cons p38593 .nil))) (by decide +kernel)
private theorem p314920241 : Nat.Prime 314920241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (231559, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p231559 .nil)))) (by decide +kernel)
private theorem p879667 : Nat.Prime 879667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (271, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p541 .nil)))) (by decide +kernel)
private theorem p314920787 : Nat.Prime 314920787 :=
  certified_prime (a:=2) (f:=[(2, 1), (179, 1), (879667, 1)]) (.cons p2 (.cons p179 (.cons p879667 .nil))) (by decide +kernel)
private theorem row4435 : Covered 4435 4436 :=
  one (certified_pair (j:=4435) (d:=273) p314920241 p314920787 (by decide +kernel))
private theorem p829111 : Nat.Prime 829111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p953 .nil))))) (by decide +kernel)
private theorem p8291111 : Nat.Prime 8291111 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (829111, 1)]) (.cons p2 (.cons p5 (.cons p829111 .nil))) (by decide +kernel)
private theorem p315062219 : Nat.Prime 315062219 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (8291111, 1)]) (.cons p2 (.cons p19 (.cons p8291111 .nil))) (by decide +kernel)
private theorem p315062777 : Nat.Prime 315062777 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (907, 1), (6203, 1)]) (.cons p2 (.cons p7 (.cons p907 (.cons p6203 .nil)))) (by decide +kernel)
private theorem row4436 : Covered 4436 4437 :=
  one (certified_pair (j:=4436) (d:=279) p315062219 p315062777 (by decide +kernel))
private theorem p19937 : Nat.Prime 19937 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (89, 1)]) (.cons p2 (.cons p7 (.cons p89 .nil))) (by decide +kernel)
private theorem p315203971 : Nat.Prime 315203971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (31, 1), (19937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p19937 .nil)))))) (by decide +kernel)
private theorem p315205057 : Nat.Prime 315205057 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (61, 1), (8971, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p8971 .nil)))) (by decide +kernel)
private theorem row4437 : Covered 4437 4438 :=
  one (certified_pair (j:=4437) (d:=543) p315203971 p315205057 (by decide +kernel))
private theorem p19163 : Nat.Prime 19163 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p7166963 : Nat.Prime 7166963 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (19163, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19163 .nil)))) (by decide +kernel)
private theorem p315346373 : Nat.Prime 315346373 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (7166963, 1)]) (.cons p2 (.cons p11 (.cons p7166963 .nil))) (by decide +kernel)
private theorem p1261387 : Nat.Prime 1261387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1), (47, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p71 .nil))))) (by decide +kernel)
private theorem p315346751 : Nat.Prime 315346751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 3), (1261387, 1)]) (.cons p2 (.cons p5 (.cons p1261387 .nil))) (by decide +kernel)
private theorem row4438 : Covered 4438 4439 :=
  one (certified_pair (j:=4438) (d:=189) p315346373 p315346751 (by decide +kernel))
private theorem p315488501 : Nat.Prime 315488501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (71, 1), (8887, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p8887 .nil)))) (by decide +kernel)
private theorem p138251 : Nat.Prime 138251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p315488783 : Nat.Prime 315488783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (163, 1), (138251, 1)]) (.cons p2 (.cons p7 (.cons p163 (.cons p138251 .nil)))) (by decide +kernel)
private theorem row4439 : Covered 4439 4440 :=
  one (certified_pair (j:=4439) (d:=141) p315488501 p315488783 (by decide +kernel))
private theorem p52605121 : Nat.Prime 52605121 :=
  certified_prime (a:=33) (f:=[(2, 6), (3, 1), (5, 1), (37, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p1481 .nil))))) (by decide +kernel)
private theorem p315630727 : Nat.Prime 315630727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (52605121, 1)]) (.cons p2 (.cons p3 (.cons p52605121 .nil))) (by decide +kernel)
private theorem p181397 : Nat.Prime 181397 :=
  certified_prime (a:=2) (f:=[(2, 2), (101, 1), (449, 1)]) (.cons p2 (.cons p101 (.cons p449 .nil))) (by decide +kernel)
private theorem p315630781 : Nat.Prime 315630781 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (181397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p181397 .nil))))) (by decide +kernel)
private theorem row4440 : Covered 4440 4441 :=
  one (certified_pair (j:=4440) (d:=27) p315630727 p315630781 (by decide +kernel))
private theorem p773953 : Nat.Prime 773953 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (29, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p139 .nil)))) (by decide +kernel)
private theorem p9287437 : Nat.Prime 9287437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (773953, 1)]) (.cons p2 (.cons p3 (.cons p773953 .nil))) (by decide +kernel)
private theorem p315772859 : Nat.Prime 315772859 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (9287437, 1)]) (.cons p2 (.cons p17 (.cons p9287437 .nil))) (by decide +kernel)
private theorem p19273 : Nat.Prime 19273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p77093 : Nat.Prime 77093 :=
  certified_prime (a:=2) (f:=[(2, 2), (19273, 1)]) (.cons p2 (.cons p19273 .nil)) (by decide +kernel)
private theorem p39471617 : Nat.Prime 39471617 :=
  certified_prime (a:=3) (f:=[(2, 9), (77093, 1)]) (.cons p2 (.cons p77093 .nil)) (by decide +kernel)
private theorem p315772937 : Nat.Prime 315772937 :=
  certified_prime (a:=3) (f:=[(2, 3), (39471617, 1)]) (.cons p2 (.cons p39471617 .nil)) (by decide +kernel)
private theorem row4441 : Covered 4441 4442 :=
  one (certified_pair (j:=4441) (d:=39) p315772859 p315772937 (by decide +kernel))
private theorem p195977 : Nat.Prime 195977 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p131 .nil)))) (by decide +kernel)
private theorem p5095403 : Nat.Prime 5095403 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (195977, 1)]) (.cons p2 (.cons p13 (.cons p195977 .nil))) (by decide +kernel)
private theorem p315914987 : Nat.Prime 315914987 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (5095403, 1)]) (.cons p2 (.cons p31 (.cons p5095403 .nil))) (by decide +kernel)
private theorem p179497 : Nat.Prime 179497 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 4), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p717989 : Nat.Prime 717989 :=
  certified_prime (a:=2) (f:=[(2, 2), (179497, 1)]) (.cons p2 (.cons p179497 .nil)) (by decide +kernel)
private theorem p315915161 : Nat.Prime 315915161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (717989, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p717989 .nil)))) (by decide +kernel)
private theorem row4442 : Covered 4442 4443 :=
  one (certified_pair (j:=4442) (d:=87) p315914987 p315915161 (by decide +kernel))
private theorem p67189 : Nat.Prime 67189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p509 .nil)))) (by decide +kernel)
private theorem p316057057 : Nat.Prime 316057057 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (7, 2), (67189, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67189 .nil)))) (by decide +kernel)
private theorem p17911 : Nat.Prime 17911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p316057507 : Nat.Prime 316057507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (173, 1), (17911, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p173 (.cons p17911 .nil))))) (by decide +kernel)
private theorem row4443 : Covered 4443 4444 :=
  one (certified_pair (j:=4443) (d:=225) p316057057 p316057507 (by decide +kernel))
private theorem p117809 : Nat.Prime 117809 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (199, 1)]) (.cons p2 (.cons p37 (.cons p199 .nil))) (by decide +kernel)
private theorem p316199357 : Nat.Prime 316199357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (61, 1), (117809, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p117809 .nil)))) (by decide +kernel)
private theorem p42649 : Nat.Prime 42649 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p316199687 : Nat.Prime 316199687 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (337, 1), (42649, 1)]) (.cons p2 (.cons p11 (.cons p337 (.cons p42649 .nil)))) (by decide +kernel)
private theorem row4444 : Covered 4444 4445 :=
  one (certified_pair (j:=4444) (d:=165) p316199357 p316199687 (by decide +kernel))
private theorem p43597 : Nat.Prime 43597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p174389 : Nat.Prime 174389 :=
  certified_prime (a:=2) (f:=[(2, 2), (43597, 1)]) (.cons p2 (.cons p43597 .nil)) (by decide +kernel)
private theorem p316341647 : Nat.Prime 316341647 :=
  certified_prime (a:=5) (f:=[(2, 1), (907, 1), (174389, 1)]) (.cons p2 (.cons p907 (.cons p174389 .nil))) (by decide +kernel)
private theorem p27847 : Nat.Prime 27847 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p15817097 : Nat.Prime 15817097 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (27847, 1)]) (.cons p2 (.cons p71 (.cons p27847 .nil))) (by decide +kernel)
private theorem p316341941 : Nat.Prime 316341941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (15817097, 1)]) (.cons p2 (.cons p5 (.cons p15817097 .nil))) (by decide +kernel)
private theorem row4445 : Covered 4445 4446 :=
  one (certified_pair (j:=4445) (d:=147) p316341647 p316341941 (by decide +kernel))
private theorem p14951 : Nat.Prime 14951 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p627943 : Nat.Prime 627943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (14951, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p14951 .nil)))) (by decide +kernel)
private theorem p316483273 : Nat.Prime 316483273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (627943, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p627943 .nil)))) (by decide +kernel)
private theorem p176413 : Nat.Prime 176413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (61, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p241 .nil)))) (by decide +kernel)
private theorem p316484923 : Nat.Prime 316484923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (23, 1), (176413, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p176413 .nil))))) (by decide +kernel)
private theorem row4446 : Covered 4446 4447 :=
  one (certified_pair (j:=4446) (d:=825) p316483273 p316484923 (by decide +kernel))
private theorem p23071 : Nat.Prime 23071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p769 .nil)))) (by decide +kernel)
private theorem p158313203 : Nat.Prime 158313203 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (73, 1), (23071, 1)]) (.cons p2 (.cons p47 (.cons p73 (.cons p23071 .nil)))) (by decide +kernel)
private theorem p316626407 : Nat.Prime 316626407 :=
  certified_prime (a:=5) (f:=[(2, 1), (158313203, 1)]) (.cons p2 (.cons p158313203 .nil)) (by decide +kernel)
private theorem p63073 : Nat.Prime 63073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p316626461 : Nat.Prime 316626461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (251, 1), (63073, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p63073 .nil)))) (by decide +kernel)
private theorem row4447 : Covered 4447 4448 :=
  one (certified_pair (j:=4447) (d:=27) p316626407 p316626461 (by decide +kernel))
private theorem p5413 : Nat.Prime 5413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p158384381 : Nat.Prime 158384381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (19, 1), (5413, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p5413 .nil)))))) (by decide +kernel)
private theorem p316768763 : Nat.Prime 316768763 :=
  certified_prime (a:=2) (f:=[(2, 1), (158384381, 1)]) (.cons p2 (.cons p158384381 .nil)) (by decide +kernel)
private theorem p214033 : Nat.Prime 214033 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 3), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p316768841 : Nat.Prime 316768841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (214033, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p214033 .nil)))) (by decide +kernel)
private theorem row4448 : Covered 4448 4449 :=
  one (certified_pair (j:=4448) (d:=39) p316768763 p316768841 (by decide +kernel))
private theorem p316911097 : Nat.Prime 316911097 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (971, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p971 (.cons p1511 .nil)))) (by decide +kernel)
private theorem p15091 : Nat.Prime 15091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p1056371 : Nat.Prime 1056371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (15091, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p15091 .nil)))) (by decide +kernel)
private theorem p52818551 : Nat.Prime 52818551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (1056371, 1)]) (.cons p2 (.cons p5 (.cons p1056371 .nil))) (by decide +kernel)
private theorem p316911307 : Nat.Prime 316911307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (52818551, 1)]) (.cons p2 (.cons p3 (.cons p52818551 .nil))) (by decide +kernel)
private theorem row4449 : Covered 4449 4450 :=
  one (certified_pair (j:=4449) (d:=105) p316911097 p316911307 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p317053439 : Nat.Prime 317053439 :=
  certified_prime (a:=17) (f:=[(2, 1), (13, 1), (2473, 1), (4931, 1)]) (.cons p2 (.cons p13 (.cons p2473 (.cons p4931 .nil)))) (by decide +kernel)
private theorem p871027 : Nat.Prime 871027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (859, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p859 .nil)))) (by decide +kernel)
private theorem p317053829 : Nat.Prime 317053829 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (871027, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p871027 .nil)))) (by decide +kernel)
private theorem row4450 : Covered 4450 4451 :=
  one (certified_pair (j:=4450) (d:=195) p317053439 p317053829 (by decide +kernel))
private theorem p33773 : Nat.Prime 33773 :=
  certified_prime (a:=2) (f:=[(2, 2), (8443, 1)]) (.cons p2 (.cons p8443 .nil)) (by decide +kernel)
private theorem p317196017 : Nat.Prime 317196017 :=
  certified_prime (a:=3) (f:=[(2, 4), (587, 1), (33773, 1)]) (.cons p2 (.cons p587 (.cons p33773 .nil))) (by decide +kernel)
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p11423 : Nat.Prime 11423 :=
  certified_prime (a:=5) (f:=[(2, 1), (5711, 1)]) (.cons p2 (.cons p5711 .nil)) (by decide +kernel)
private theorem p137077 : Nat.Prime 137077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11423, 1)]) (.cons p2 (.cons p3 (.cons p11423 .nil))) (by decide +kernel)
private theorem p317196179 : Nat.Prime 317196179 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (89, 1), (137077, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p137077 .nil)))) (by decide +kernel)
private theorem row4451 : Covered 4451 4452 :=
  one (certified_pair (j:=4451) (d:=81) p317196017 p317196179 (by decide +kernel))
private theorem p13222427 : Nat.Prime 13222427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (269, 1), (3511, 1)]) (.cons p2 (.cons p7 (.cons p269 (.cons p3511 .nil)))) (by decide +kernel)
private theorem p317338249 : Nat.Prime 317338249 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13222427, 1)]) (.cons p2 (.cons p3 (.cons p13222427 .nil))) (by decide +kernel)
private theorem p317338939 : Nat.Prime 317338939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (29, 1), (28949, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p28949 .nil))))) (by decide +kernel)
private theorem row4452 : Covered 4452 4453 :=
  one (certified_pair (j:=4452) (d:=345) p317338249 p317338939 (by decide +kernel))
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p37483 : Nat.Prime 37483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6247, 1)]) (.cons p2 (.cons p3 (.cons p6247 .nil))) (by decide +kernel)
private theorem p317481011 : Nat.Prime 317481011 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (11, 2), (37483, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p37483 .nil))))) (by decide +kernel)
private theorem p31799 : Nat.Prime 31799 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (1223, 1)]) (.cons p2 (.cons p13 (.cons p1223 .nil))) (by decide +kernel)
private theorem p19842577 : Nat.Prime 19842577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (31799, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31799 .nil)))) (by decide +kernel)
private theorem p317481233 : Nat.Prime 317481233 :=
  certified_prime (a:=3) (f:=[(2, 4), (19842577, 1)]) (.cons p2 (.cons p19842577 .nil)) (by decide +kernel)
private theorem row4453 : Covered 4453 4454 :=
  one (certified_pair (j:=4453) (d:=111) p317481011 p317481233 (by decide +kernel))
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p97073 : Nat.Prime 97073 :=
  certified_prime (a:=3) (f:=[(2, 4), (6067, 1)]) (.cons p2 (.cons p6067 .nil)) (by decide +kernel)
private theorem p317622857 : Nat.Prime 317622857 :=
  certified_prime (a:=3) (f:=[(2, 3), (409, 1), (97073, 1)]) (.cons p2 (.cons p409 (.cons p97073 .nil))) (by decide +kernel)
private theorem p27457 : Nat.Prime 27457 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p164743 : Nat.Prime 164743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (27457, 1)]) (.cons p2 (.cons p3 (.cons p27457 .nil))) (by decide +kernel)
private theorem p158812253 : Nat.Prime 158812253 :=
  certified_prime (a:=2) (f:=[(2, 2), (241, 1), (164743, 1)]) (.cons p2 (.cons p241 (.cons p164743 .nil))) (by decide +kernel)
private theorem p317624507 : Nat.Prime 317624507 :=
  certified_prime (a:=2) (f:=[(2, 1), (158812253, 1)]) (.cons p2 (.cons p158812253 .nil)) (by decide +kernel)
private theorem row4454 : Covered 4454 4455 :=
  one (certified_pair (j:=4454) (d:=825) p317622857 p317624507 (by decide +kernel))
private theorem p317765977 : Nat.Prime 317765977 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (23, 1), (59, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p59 (.cons p887 .nil)))))) (by decide +kernel)
private theorem p87539 : Nat.Prime 87539 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (173, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p173 .nil)))) (by decide +kernel)
private theorem p317766571 : Nat.Prime 317766571 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (11, 2), (87539, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p87539 .nil))))) (by decide +kernel)
private theorem row4455 : Covered 4455 4456 :=
  one (certified_pair (j:=4455) (d:=297) p317765977 p317766571 (by decide +kernel))
private theorem p151241 : Nat.Prime 151241 :=
  certified_prime (a:=7) (f:=[(2, 3), (5, 1), (19, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p199 .nil)))) (by decide +kernel)
private theorem p317908583 : Nat.Prime 317908583 :=
  certified_prime (a:=5) (f:=[(2, 1), (1051, 1), (151241, 1)]) (.cons p2 (.cons p1051 (.cons p151241 .nil))) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p24767 : Nat.Prime 24767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p61 .nil)))) (by decide +kernel)
private theorem p317909213 : Nat.Prime 317909213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3209, 1), (24767, 1)]) (.cons p2 (.cons p3209 (.cons p24767 .nil))) (by decide +kernel)
private theorem row4456 : Covered 4456 4457 :=
  one (certified_pair (j:=4456) (d:=315) p317908583 p317909213 (by decide +kernel))
private theorem p318051527 : Nat.Prime 318051527 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (29, 1), (149, 2)]) (.cons p2 (.cons p13 (.cons p19 (.cons p29 (.cons p149 .nil))))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p34421 : Nat.Prime 34421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1721, 1)]) (.cons p2 (.cons p5 (.cons p1721 .nil))) (by decide +kernel)
private theorem p206527 : Nat.Prime 206527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (34421, 1)]) (.cons p2 (.cons p3 (.cons p34421 .nil))) (by decide +kernel)
private theorem p318051581 : Nat.Prime 318051581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (206527, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p206527 .nil))))) (by decide +kernel)
private theorem row4457 : Covered 4457 4458 :=
  one (certified_pair (j:=4457) (d:=27) p318051527 p318051581 (by decide +kernel))
private theorem p4643 : Nat.Prime 4643 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p211 .nil))) (by decide +kernel)
private theorem p318194077 : Nat.Prime 318194077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (4643, 1), (5711, 1)]) (.cons p2 (.cons p3 (.cons p4643 (.cons p5711 .nil)))) (by decide +kernel)
private theorem p318194407 : Nat.Prime 318194407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (17, 1), (19, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p2027 .nil))))) (by decide +kernel)
private theorem row4458 : Covered 4458 4459 :=
  one (certified_pair (j:=4458) (d:=165) p318194077 p318194407 (by decide +kernel))
private theorem p1136917 : Nat.Prime 1136917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (11, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p318336761 : Nat.Prime 318336761 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (7, 1), (1136917, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1136917 .nil)))) (by decide +kernel)
private theorem p318337163 : Nat.Prime 318337163 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (61, 1), (71, 1), (257, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p61 (.cons p71 (.cons p257 .nil)))))) (by decide +kernel)
private theorem row4459 : Covered 4459 4460 :=
  one (certified_pair (j:=4459) (d:=201) p318336761 p318337163 (by decide +kernel))
private theorem p692347 : Nat.Prime 692347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p173 .nil))))) (by decide +kernel)
private theorem p318479621 : Nat.Prime 318479621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (692347, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p692347 .nil)))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p159239903 : Nat.Prime 159239903 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (523, 1), (6619, 1)]) (.cons p2 (.cons p23 (.cons p523 (.cons p6619 .nil)))) (by decide +kernel)
private theorem p318479807 : Nat.Prime 318479807 :=
  certified_prime (a:=5) (f:=[(2, 1), (159239903, 1)]) (.cons p2 (.cons p159239903 .nil)) (by decide +kernel)
private theorem row4460 : Covered 4460 4461 :=
  one (certified_pair (j:=4460) (d:=93) p318479621 p318479807 (by decide +kernel))
private theorem p318622033 : Nat.Prime 318622033 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (61, 1), (107, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p107 (.cons p113 .nil))))) (by decide +kernel)
private theorem p143137 : Nat.Prime 143137 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p318622963 : Nat.Prime 318622963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (143137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p143137 .nil))))) (by decide +kernel)
private theorem row4461 : Covered 4461 4462 :=
  one (certified_pair (j:=4461) (d:=465) p318622033 p318622963 (by decide +kernel))
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p44483 : Nat.Prime 44483 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (967, 1)]) (.cons p2 (.cons p23 (.cons p967 .nil))) (by decide +kernel)
private theorem p318765179 : Nat.Prime 318765179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3583, 1), (44483, 1)]) (.cons p2 (.cons p3583 (.cons p44483 .nil))) (by decide +kernel)
private theorem p1373989 : Nat.Prime 1373989 :=
  certified_prime (a:=40) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p318765449 : Nat.Prime 318765449 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (1373989, 1)]) (.cons p2 (.cons p29 (.cons p1373989 .nil))) (by decide +kernel)
private theorem row4462 : Covered 4462 4463 :=
  one (certified_pair (j:=4462) (d:=135) p318765179 p318765449 (by decide +kernel))
private theorem p318907241 : Nat.Prime 318907241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1543, 1), (5167, 1)]) (.cons p2 (.cons p5 (.cons p1543 (.cons p5167 .nil)))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p60013 : Nat.Prime 60013 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1667, 1)]) (.cons p2 (.cons p3 (.cons p1667 .nil))) (by decide +kernel)
private theorem p318909083 : Nat.Prime 318909083 :=
  certified_prime (a:=2) (f:=[(2, 1), (2657, 1), (60013, 1)]) (.cons p2 (.cons p2657 (.cons p60013 .nil))) (by decide +kernel)
private theorem row4463 : Covered 4463 4464 :=
  one (certified_pair (j:=4463) (d:=921) p318907241 p318909083 (by decide +kernel))
private theorem p3323447 : Nat.Prime 3323447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (277, 1), (857, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p857 .nil)))) (by decide +kernel)
private theorem p319050913 : Nat.Prime 319050913 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (3323447, 1)]) (.cons p2 (.cons p3 (.cons p3323447 .nil))) (by decide +kernel)
private theorem p319051171 : Nat.Prime 319051171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1), (83, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p83 (.cons p619 .nil)))))) (by decide +kernel)
private theorem row4464 : Covered 4464 4465 :=
  one (certified_pair (j:=4464) (d:=129) p319050913 p319051171 (by decide +kernel))
private theorem p12276683 : Nat.Prime 12276683 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (47, 1), (383, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p47 (.cons p383 .nil))))) (by decide +kernel)
private theorem p319193759 : Nat.Prime 319193759 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (12276683, 1)]) (.cons p2 (.cons p13 (.cons p12276683 .nil))) (by decide +kernel)
private theorem p46153 : Nat.Prime 46153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p319194149 : Nat.Prime 319194149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1), (46153, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p46153 .nil))))) (by decide +kernel)
private theorem row4465 : Covered 4465 4466 :=
  one (certified_pair (j:=4465) (d:=195) p319193759 p319194149 (by decide +kernel))
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p319336697 : Nat.Prime 319336697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1307, 1), (4363, 1)]) (.cons p2 (.cons p7 (.cons p1307 (.cons p4363 .nil)))) (by decide +kernel)
private theorem p1071601 : Nat.Prime 1071601 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p47 .nil))))) (by decide +kernel)
private theorem p319337099 : Nat.Prime 319337099 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (1071601, 1)]) (.cons p2 (.cons p149 (.cons p1071601 .nil))) (by decide +kernel)
private theorem row4466 : Covered 4466 4467 :=
  one (certified_pair (j:=4466) (d:=201) p319336697 p319337099 (by decide +kernel))
private theorem p13311659 : Nat.Prime 13311659 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (173, 1), (487, 1)]) (.cons p2 (.cons p79 (.cons p173 (.cons p487 .nil)))) (by decide +kernel)
private theorem p319479817 : Nat.Prime 319479817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13311659, 1)]) (.cons p2 (.cons p3 (.cons p13311659 .nil))) (by decide +kernel)
private theorem p319479931 : Nat.Prime 319479931 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (11, 3), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p127 .nil)))))) (by decide +kernel)
private theorem row4467 : Covered 4467 4468 :=
  one (certified_pair (j:=4467) (d:=57) p319479817 p319479931 (by decide +kernel))
private theorem p652291 : Nat.Prime 652291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (1279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1279 .nil))))) (by decide +kernel)
private theorem p319622591 : Nat.Prime 319622591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (652291, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p652291 .nil)))) (by decide +kernel)
private theorem p319623173 : Nat.Prime 319623173 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (907, 1), (8009, 1)]) (.cons p2 (.cons p11 (.cons p907 (.cons p8009 .nil)))) (by decide +kernel)
private theorem row4468 : Covered 4468 4469 :=
  one (certified_pair (j:=4468) (d:=291) p319622591 p319623173 (by decide +kernel))
private theorem p319765643 : Nat.Prime 319765643 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (41, 1), (53, 1), (457, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p41 (.cons p53 (.cons p457 .nil)))))) (by decide +kernel)
private theorem p6473 : Nat.Prime 6473 :=
  certified_prime (a:=3) (f:=[(2, 3), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p319766201 : Nat.Prime 319766201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (13, 1), (19, 1), (6473, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p6473 .nil))))) (by decide +kernel)
private theorem row4469 : Covered 4469 4470 :=
  one (certified_pair (j:=4469) (d:=279) p319765643 p319766201 (by decide +kernel))
private theorem p319908961 : Nat.Prime 319908961 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 3), (5, 1), (7, 1), (71, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p101173 : Nat.Prime 101173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8431, 1)]) (.cons p2 (.cons p3 (.cons p8431 .nil))) (by decide +kernel)
private theorem p319909027 : Nat.Prime 319909027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (31, 1), (101173, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p101173 .nil))))) (by decide +kernel)
private theorem row4470 : Covered 4470 4471 :=
  one (certified_pair (j:=4470) (d:=33) p319908961 p319909027 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p320051909 : Nat.Prime 320051909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (947, 1), (7681, 1)]) (.cons p2 (.cons p11 (.cons p947 (.cons p7681 .nil)))) (by decide +kernel)
private theorem p829151 : Nat.Prime 829151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (23, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p103 .nil))))) (by decide +kernel)
private theorem p320052287 : Nat.Prime 320052287 :=
  certified_prime (a:=5) (f:=[(2, 1), (193, 1), (829151, 1)]) (.cons p2 (.cons p193 (.cons p829151 .nil))) (by decide +kernel)
private theorem row4471 : Covered 4471 4472 :=
  one (certified_pair (j:=4471) (d:=189) p320051909 p320052287 (by decide +kernel))
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p1883501 : Nat.Prime 1883501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (3767, 1)]) (.cons p2 (.cons p5 (.cons p3767 .nil))) (by decide +kernel)
private theorem p320195171 : Nat.Prime 320195171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (1883501, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1883501 .nil)))) (by decide +kernel)
private theorem p11969 : Nat.Prime 11969 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (17, 1)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p526637 : Nat.Prime 526637 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (11969, 1)]) (.cons p2 (.cons p11 (.cons p11969 .nil))) (by decide +kernel)
private theorem p320195297 : Nat.Prime 320195297 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (526637, 1)]) (.cons p2 (.cons p19 (.cons p526637 .nil))) (by decide +kernel)
private theorem row4472 : Covered 4472 4473 :=
  one (certified_pair (j:=4472) (d:=63) p320195171 p320195297 (by decide +kernel))
private theorem p13347401 : Nat.Prime 13347401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (11, 1), (6067, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6067 .nil)))) (by decide +kernel)
private theorem p26694803 : Nat.Prime 26694803 :=
  certified_prime (a:=2) (f:=[(2, 1), (13347401, 1)]) (.cons p2 (.cons p13347401 .nil)) (by decide +kernel)
private theorem p53389607 : Nat.Prime 53389607 :=
  certified_prime (a:=5) (f:=[(2, 1), (26694803, 1)]) (.cons p2 (.cons p26694803 .nil)) (by decide +kernel)
private theorem p320337643 : Nat.Prime 320337643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53389607, 1)]) (.cons p2 (.cons p3 (.cons p53389607 .nil))) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p320339161 : Nat.Prime 320339161 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (17, 2), (3079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p3079 .nil))))) (by decide +kernel)
private theorem row4473 : Covered 4473 4474 :=
  one (certified_pair (j:=4473) (d:=759) p320337643 p320339161 (by decide +kernel))
private theorem p48661 : Nat.Prime 48661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p811 .nil)))) (by decide +kernel)
private theorem p320481347 : Nat.Prime 320481347 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (89, 1), (48661, 1)]) (.cons p2 (.cons p37 (.cons p89 (.cons p48661 .nil)))) (by decide +kernel)
private theorem p5007529 : Nat.Prime 5007529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (97, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p239 .nil)))) (by decide +kernel)
private theorem p320481857 : Nat.Prime 320481857 :=
  certified_prime (a:=3) (f:=[(2, 6), (5007529, 1)]) (.cons p2 (.cons p5007529 .nil)) (by decide +kernel)
private theorem row4474 : Covered 4474 4475 :=
  one (certified_pair (j:=4474) (d:=255) p320481347 p320481857 (by decide +kernel))
private theorem p2029271 : Nat.Prime 2029271 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (307, 1), (661, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p661 .nil)))) (by decide +kernel)
private theorem p320624819 : Nat.Prime 320624819 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (2029271, 1)]) (.cons p2 (.cons p79 (.cons p2029271 .nil))) (by decide +kernel)
private theorem p5827 : Nat.Prime 5827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p971 .nil))) (by decide +kernel)
private theorem p320624849 : Nat.Prime 320624849 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (181, 1), (5827, 1)]) (.cons p2 (.cons p19 (.cons p181 (.cons p5827 .nil)))) (by decide +kernel)
private theorem row4475 : Covered 4475 4476 :=
  one (certified_pair (j:=4475) (d:=15) p320624819 p320624849 (by decide +kernel))
private theorem p1485037 : Nat.Prime 1485037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (71, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p83 .nil))))) (by decide +kernel)
private theorem p53461333 : Nat.Prime 53461333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1485037, 1)]) (.cons p2 (.cons p3 (.cons p1485037 .nil))) (by decide +kernel)
private theorem p320767999 : Nat.Prime 320767999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53461333, 1)]) (.cons p2 (.cons p3 (.cons p53461333 .nil))) (by decide +kernel)
private theorem p13033 : Nat.Prime 13033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p320768197 : Nat.Prime 320768197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (293, 1), (13033, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p293 (.cons p13033 .nil))))) (by decide +kernel)
private theorem row4476 : Covered 4476 4477 :=
  one (certified_pair (j:=4476) (d:=99) p320767999 p320768197 (by decide +kernel))
private theorem p44633 : Nat.Prime 44633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (797, 1)]) (.cons p2 (.cons p7 (.cons p797 .nil))) (by decide +kernel)
private theorem p320911271 : Nat.Prime 320911271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (719, 1), (44633, 1)]) (.cons p2 (.cons p5 (.cons p719 (.cons p44633 .nil)))) (by decide +kernel)
private theorem p4719287 : Nat.Prime 4719287 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (29, 1), (569, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p29 (.cons p569 .nil))))) (by decide +kernel)
private theorem p320911517 : Nat.Prime 320911517 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (4719287, 1)]) (.cons p2 (.cons p17 (.cons p4719287 .nil))) (by decide +kernel)
private theorem row4477 : Covered 4477 4478 :=
  one (certified_pair (j:=4477) (d:=123) p320911271 p320911517 (by decide +kernel))
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p321053861 : Nat.Prime 321053861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (53, 1), (139, 1), (2179, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p139 (.cons p2179 .nil))))) (by decide +kernel)
private theorem p321055583 : Nat.Prime 321055583 :=
  certified_prime (a:=5) (f:=[(2, 1), (9497, 1), (16903, 1)]) (.cons p2 (.cons p9497 (.cons p16903 .nil))) (by decide +kernel)
private theorem row4478 : Covered 4478 4479 :=
  one (certified_pair (j:=4478) (d:=861) p321053861 p321055583 (by decide +kernel))
private theorem p3391 : Nat.Prime 3391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p20347 : Nat.Prime 20347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3391, 1)]) (.cons p2 (.cons p3 (.cons p3391 .nil))) (by decide +kernel)
private theorem p321197743 : Nat.Prime 321197743 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (877, 1), (20347, 1)]) (.cons p2 (.cons p3 (.cons p877 (.cons p20347 .nil)))) (by decide +kernel)
private theorem p321198421 : Nat.Prime 321198421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (139, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p139 (.cons p2027 .nil)))))) (by decide +kernel)
private theorem row4479 : Covered 4479 4480 :=
  one (certified_pair (j:=4479) (d:=339) p321197743 p321198421 (by decide +kernel))
private theorem p227257 : Nat.Prime 227257 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p557 .nil)))) (by decide +kernel)
private theorem p321341399 : Nat.Prime 321341399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (101, 1), (227257, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p227257 .nil)))) (by decide +kernel)
private theorem p321341549 : Nat.Prime 321341549 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (17, 1), (353, 1), (1217, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p353 (.cons p1217 .nil))))) (by decide +kernel)
private theorem row4480 : Covered 4480 4481 :=
  one (certified_pair (j:=4480) (d:=75) p321341399 p321341549 (by decide +kernel))
private theorem p248827 : Nat.Prime 248827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p367 .nil)))) (by decide +kernel)
private theorem p8460119 : Nat.Prime 8460119 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (248827, 1)]) (.cons p2 (.cons p17 (.cons p248827 .nil))) (by decide +kernel)
private theorem p321484523 : Nat.Prime 321484523 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (8460119, 1)]) (.cons p2 (.cons p19 (.cons p8460119 .nil))) (by decide +kernel)
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p40185659 : Nat.Prime 40185659 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (47, 1), (10427, 1)]) (.cons p2 (.cons p41 (.cons p47 (.cons p10427 .nil)))) (by decide +kernel)
private theorem p321485273 : Nat.Prime 321485273 :=
  certified_prime (a:=3) (f:=[(2, 3), (40185659, 1)]) (.cons p2 (.cons p40185659 .nil)) (by decide +kernel)
private theorem row4481 : Covered 4481 4482 :=
  one (certified_pair (j:=4481) (d:=375) p321484523 p321485273 (by decide +kernel))
private theorem p321628201 : Nat.Prime 321628201 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (19, 1), (89, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p89 (.cons p317 .nil)))))) (by decide +kernel)
private theorem p115777 : Nat.Prime 115777 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p321628507 : Nat.Prime 321628507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (463, 1), (115777, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p115777 .nil)))) (by decide +kernel)
private theorem row4482 : Covered 4482 4483 :=
  one (certified_pair (j:=4482) (d:=153) p321628201 p321628507 (by decide +kernel))
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5623 : Nat.Prime 5623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p258659 : Nat.Prime 258659 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (5623, 1)]) (.cons p2 (.cons p23 (.cons p5623 .nil))) (by decide +kernel)
private theorem p321771797 : Nat.Prime 321771797 :=
  certified_prime (a:=2) (f:=[(2, 2), (311, 1), (258659, 1)]) (.cons p2 (.cons p311 (.cons p258659 .nil))) (by decide +kernel)
private theorem p25717 : Nat.Prime 25717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2143, 1)]) (.cons p2 (.cons p3 (.cons p2143 .nil))) (by decide +kernel)
private theorem p411473 : Nat.Prime 411473 :=
  certified_prime (a:=3) (f:=[(2, 4), (25717, 1)]) (.cons p2 (.cons p25717 .nil)) (by decide +kernel)
private theorem p321771887 : Nat.Prime 321771887 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 1), (411473, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p411473 .nil)))) (by decide +kernel)
private theorem row4483 : Covered 4483 4484 :=
  one (certified_pair (j:=4483) (d:=45) p321771797 p321771887 (by decide +kernel))
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p3658129 : Nat.Prime 3658129 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (4483, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4483 .nil)))) (by decide +kernel)
private theorem p321915353 : Nat.Prime 321915353 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (3658129, 1)]) (.cons p2 (.cons p11 (.cons p3658129 .nil))) (by decide +kernel)
private theorem p321915371 : Nat.Prime 321915371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (347, 1), (457, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p347 (.cons p457 .nil)))))) (by decide +kernel)
private theorem row4484 : Covered 4484 4485 :=
  one (certified_pair (j:=4484) (d:=9) p321915353 p321915371 (by decide +kernel))
private theorem p7829 : Nat.Prime 7829 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (103, 1)]) (.cons p2 (.cons p19 (.cons p103 .nil))) (by decide +kernel)
private theorem p62633 : Nat.Prime 62633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7829, 1)]) (.cons p2 (.cons p7829 .nil)) (by decide +kernel)
private theorem p322058887 : Nat.Prime 322058887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (857, 1), (62633, 1)]) (.cons p2 (.cons p3 (.cons p857 (.cons p62633 .nil)))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p766807 : Nat.Prime 766807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (227, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p563 .nil)))) (by decide +kernel)
private theorem p322058941 : Nat.Prime 322058941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (766807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p766807 .nil))))) (by decide +kernel)
private theorem row4485 : Covered 4485 4486 :=
  one (certified_pair (j:=4485) (d:=27) p322058887 p322058941 (by decide +kernel))
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p161101229 : Nat.Prime 161101229 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (829, 1), (2557, 1)]) (.cons p2 (.cons p19 (.cons p829 (.cons p2557 .nil)))) (by decide +kernel)
private theorem p322202459 : Nat.Prime 322202459 :=
  certified_prime (a:=2) (f:=[(2, 1), (161101229, 1)]) (.cons p2 (.cons p161101229 .nil)) (by decide +kernel)
private theorem p12473 : Nat.Prime 12473 :=
  certified_prime (a:=3) (f:=[(2, 3), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p322202537 : Nat.Prime 322202537 :=
  certified_prime (a:=3) (f:=[(2, 3), (3229, 1), (12473, 1)]) (.cons p2 (.cons p3229 (.cons p12473 .nil))) (by decide +kernel)
private theorem row4486 : Covered 4486 4487 :=
  one (certified_pair (j:=4486) (d:=39) p322202459 p322202537 (by decide +kernel))
private theorem p26357 : Nat.Prime 26357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (599, 1)]) (.cons p2 (.cons p11 (.cons p599 .nil))) (by decide +kernel)
private theorem p322346111 : Nat.Prime 322346111 :=
  certified_prime (a:=37) (f:=[(2, 1), (5, 1), (1223, 1), (26357, 1)]) (.cons p2 (.cons p5 (.cons p1223 (.cons p26357 .nil)))) (by decide +kernel)
private theorem p322346117 : Nat.Prime 322346117 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2), (191, 2)]) (.cons p2 (.cons p47 (.cons p191 .nil))) (by decide +kernel)
private theorem row4487 : Covered 4487 4488 :=
  one (certified_pair (j:=4487) (d:=3) p322346111 p322346117 (by decide +kernel))
private theorem p4886201 : Nat.Prime 4886201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (11, 1), (2221, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2221 .nil)))) (by decide +kernel)
private theorem p322489267 : Nat.Prime 322489267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (4886201, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4886201 .nil)))) (by decide +kernel)
private theorem p14897 : Nat.Prime 14897 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p322490257 : Nat.Prime 322490257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (41, 1), (14897, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p14897 .nil))))) (by decide +kernel)
private theorem row4488 : Covered 4488 4489 :=
  one (certified_pair (j:=4488) (d:=495) p322489267 p322490257 (by decide +kernel))
private theorem p6151 : Nat.Prime 6151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3432259 : Nat.Prime 3432259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (6151, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p6151 .nil)))) (by decide +kernel)
private theorem p322632347 : Nat.Prime 322632347 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (3432259, 1)]) (.cons p2 (.cons p47 (.cons p3432259 .nil))) (by decide +kernel)
private theorem p8599 : Nat.Prime 8599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p1433 .nil))) (by decide +kernel)
private theorem p5761331 : Nat.Prime 5761331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (67, 1), (8599, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p8599 .nil)))) (by decide +kernel)
private theorem p322634537 : Nat.Prime 322634537 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (5761331, 1)]) (.cons p2 (.cons p7 (.cons p5761331 .nil))) (by decide +kernel)
private theorem row4489 : Covered 4489 4490 :=
  one (certified_pair (j:=4489) (d:=1095) p322632347 p322634537 (by decide +kernel))
private theorem p322776869 : Nat.Prime 322776869 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (313, 1), (2503, 1)]) (.cons p2 (.cons p103 (.cons p313 (.cons p2503 .nil)))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p161388719 : Nat.Prime 161388719 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (43, 1), (59, 1), (1871, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p59 (.cons p1871 .nil))))) (by decide +kernel)
private theorem p322777439 : Nat.Prime 322777439 :=
  certified_prime (a:=17) (f:=[(2, 1), (161388719, 1)]) (.cons p2 (.cons p161388719 .nil)) (by decide +kernel)
private theorem row4490 : Covered 4490 4491 :=
  one (certified_pair (j:=4490) (d:=285) p322776869 p322777439 (by decide +kernel))
private theorem p232987 : Nat.Prime 232987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p103 .nil))))) (by decide +kernel)
private theorem p322919983 : Nat.Prime 322919983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (232987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p232987 .nil))))) (by decide +kernel)
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p205421 : Nat.Prime 205421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (10271, 1)]) (.cons p2 (.cons p5 (.cons p10271 .nil))) (by decide +kernel)
private theorem p322921813 : Nat.Prime 322921813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (131, 1), (205421, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p205421 .nil)))) (by decide +kernel)
private theorem row4491 : Covered 4491 4492 :=
  one (certified_pair (j:=4491) (d:=915) p322919983 p322921813 (by decide +kernel))
private theorem p120817 : Nat.Prime 120817 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (839, 1)]) (.cons p2 (.cons p3 (.cons p839 .nil))) (by decide +kernel)
private theorem p323064659 : Nat.Prime 323064659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (191, 1), (120817, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p120817 .nil)))) (by decide +kernel)
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p323064689 : Nat.Prime 323064689 :=
  certified_prime (a:=3) (f:=[(2, 4), (2797, 1), (7219, 1)]) (.cons p2 (.cons p2797 (.cons p7219 .nil))) (by decide +kernel)
private theorem row4492 : Covered 4492 4493 :=
  one (certified_pair (j:=4492) (d:=15) p323064659 p323064689 (by decide +kernel))
private theorem p1003753 : Nat.Prime 1003753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 4), (1549, 1)]) (.cons p2 (.cons p3 (.cons p1549 .nil))) (by decide +kernel)
private theorem p323208467 : Nat.Prime 323208467 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (1003753, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1003753 .nil)))) (by decide +kernel)
private theorem p1553887 : Nat.Prime 1553887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (173, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p499 .nil)))) (by decide +kernel)
private theorem p323208497 : Nat.Prime 323208497 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (1553887, 1)]) (.cons p2 (.cons p13 (.cons p1553887 .nil))) (by decide +kernel)
private theorem row4493 : Covered 4493 4494 :=
  one (certified_pair (j:=4493) (d:=15) p323208467 p323208497 (by decide +kernel))
private theorem p8447 : Nat.Prime 8447 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p41 (.cons p103 .nil))) (by decide +kernel)
private theorem p371669 : Nat.Prime 371669 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (8447, 1)]) (.cons p2 (.cons p11 (.cons p8447 .nil))) (by decide +kernel)
private theorem p323352031 : Nat.Prime 323352031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (371669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p371669 .nil))))) (by decide +kernel)
private theorem p816547 : Nat.Prime 816547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (61, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 (.cons p97 .nil))))) (by decide +kernel)
private theorem p323352613 : Nat.Prime 323352613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (816547, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p816547 .nil)))) (by decide +kernel)
private theorem row4494 : Covered 4494 4495 :=
  one (certified_pair (j:=4494) (d:=291) p323352031 p323352613 (by decide +kernel))
private theorem p323496161 : Nat.Prime 323496161 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (13, 1), (29, 1), (31, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p31 (.cons p173 .nil)))))) (by decide +kernel)
private theorem p6971 : Nat.Prime 6971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p23203 : Nat.Prime 23203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1289, 1)]) (.cons p2 (.cons p3 (.cons p1289 .nil))) (by decide +kernel)
private theorem p323496227 : Nat.Prime 323496227 :=
  certified_prime (a:=2) (f:=[(2, 1), (6971, 1), (23203, 1)]) (.cons p2 (.cons p6971 (.cons p23203 .nil))) (by decide +kernel)
private theorem row4495 : Covered 4495 4496 :=
  one (certified_pair (j:=4495) (d:=33) p323496161 p323496227 (by decide +kernel))
private theorem p37493 : Nat.Prime 37493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p103 .nil)))) (by decide +kernel)
private theorem p974819 : Nat.Prime 974819 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (37493, 1)]) (.cons p2 (.cons p13 (.cons p37493 .nil))) (by decide +kernel)
private theorem p323639909 : Nat.Prime 323639909 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (974819, 1)]) (.cons p2 (.cons p83 (.cons p974819 .nil))) (by decide +kernel)
private theorem p161820143 : Nat.Prime 161820143 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (67, 1), (311, 1), (353, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p311 (.cons p353 .nil))))) (by decide +kernel)
private theorem p323640287 : Nat.Prime 323640287 :=
  certified_prime (a:=5) (f:=[(2, 1), (161820143, 1)]) (.cons p2 (.cons p161820143 .nil)) (by decide +kernel)
private theorem row4496 : Covered 4496 4497 :=
  one (certified_pair (j:=4496) (d:=189) p323639909 p323640287 (by decide +kernel))
private theorem p34883 : Nat.Prime 34883 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (163, 1)]) (.cons p2 (.cons p107 (.cons p163 .nil))) (by decide +kernel)
private theorem p323784007 : Nat.Prime 323784007 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1), (34883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p34883 .nil)))))) (by decide +kernel)
private theorem p55633 : Nat.Prime 55633 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 .nil)))) (by decide +kernel)
private theorem p323784061 : Nat.Prime 323784061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1), (55633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p55633 .nil))))) (by decide +kernel)
private theorem row4497 : Covered 4497 4498 :=
  one (certified_pair (j:=4497) (d:=27) p323784007 p323784061 (by decide +kernel))
private theorem p8663 : Nat.Prime 8663 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p4262197 : Nat.Prime 4262197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (8663, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p8663 .nil)))) (by decide +kernel)
private theorem p323926973 : Nat.Prime 323926973 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (4262197, 1)]) (.cons p2 (.cons p19 (.cons p4262197 .nil))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p31177 : Nat.Prime 31177 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p323929031 : Nat.Prime 323929031 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (1039, 1), (31177, 1)]) (.cons p2 (.cons p5 (.cons p1039 (.cons p31177 .nil)))) (by decide +kernel)
private theorem row4498 : Covered 4498 4499 :=
  one (certified_pair (j:=4498) (d:=1029) p323926973 p323929031 (by decide +kernel))
private theorem p4050899 : Nat.Prime 4050899 :=
  certified_prime (a:=6) (f:=[(2, 1), (23, 1), (83, 1), (1061, 1)]) (.cons p2 (.cons p23 (.cons p83 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p324071921 : Nat.Prime 324071921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (4050899, 1)]) (.cons p2 (.cons p5 (.cons p4050899 .nil))) (by decide +kernel)
private theorem p94207 : Nat.Prime 94207 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (2243, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2243 .nil)))) (by decide +kernel)
private theorem p162036041 : Nat.Prime 162036041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (94207, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p94207 .nil)))) (by decide +kernel)
private theorem p324072083 : Nat.Prime 324072083 :=
  certified_prime (a:=2) (f:=[(2, 1), (162036041, 1)]) (.cons p2 (.cons p162036041 .nil)) (by decide +kernel)
private theorem row4499 : Covered 4499 4500 :=
  one (certified_pair (j:=4499) (d:=81) p324071921 p324072083 (by decide +kernel))
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p88729 : Nat.Prime 88729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (3697, 1)]) (.cons p2 (.cons p3 (.cons p3697 .nil))) (by decide +kernel)
private theorem p324215767 : Nat.Prime 324215767 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (29, 1), (88729, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p88729 .nil))))) (by decide +kernel)
private theorem p324216301 : Nat.Prime 324216301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (577, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p577 (.cons p1873 .nil))))) (by decide +kernel)
private theorem row4500 : Covered 4500 4501 :=
  one (certified_pair (j:=4500) (d:=267) p324215767 p324216301 (by decide +kernel))
private theorem p20771 : Nat.Prime 20771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p67 .nil)))) (by decide +kernel)
private theorem p10136249 : Nat.Prime 10136249 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (20771, 1)]) (.cons p2 (.cons p61 (.cons p20771 .nil))) (by decide +kernel)
private theorem p324359969 : Nat.Prime 324359969 :=
  certified_prime (a:=3) (f:=[(2, 5), (10136249, 1)]) (.cons p2 (.cons p10136249 .nil)) (by decide +kernel)
private theorem p162180113 : Nat.Prime 162180113 :=
  certified_prime (a:=3) (f:=[(2, 4), (2887, 1), (3511, 1)]) (.cons p2 (.cons p2887 (.cons p3511 .nil))) (by decide +kernel)
private theorem p324360227 : Nat.Prime 324360227 :=
  certified_prime (a:=2) (f:=[(2, 1), (162180113, 1)]) (.cons p2 (.cons p162180113 .nil)) (by decide +kernel)
private theorem row4501 : Covered 4501 4502 :=
  one (certified_pair (j:=4501) (d:=129) p324359969 p324360227 (by decide +kernel))
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p324503111 : Nat.Prime 324503111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (41, 1), (67, 1), (11813, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p67 (.cons p11813 .nil))))) (by decide +kernel)
private theorem p175979 : Nat.Prime 175979 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (421, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p421 .nil)))) (by decide +kernel)
private theorem p324505277 : Nat.Prime 324505277 :=
  certified_prime (a:=2) (f:=[(2, 2), (461, 1), (175979, 1)]) (.cons p2 (.cons p461 (.cons p175979 .nil))) (by decide +kernel)
private theorem row4502 : Covered 4502 4503 :=
  one (certified_pair (j:=4502) (d:=1083) p324503111 p324505277 (by decide +kernel))
private theorem p29927 : Nat.Prime 29927 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1151, 1)]) (.cons p2 (.cons p13 (.cons p1151 .nil))) (by decide +kernel)
private theorem p324648097 : Nat.Prime 324648097 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (113, 1), (29927, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p29927 .nil)))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p8699 : Nat.Prime 8699 :=
  certified_prime (a:=2) (f:=[(2, 1), (4349, 1)]) (.cons p2 (.cons p4349 .nil)) (by decide +kernel)
private theorem p173981 : Nat.Prime 173981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (8699, 1)]) (.cons p2 (.cons p5 (.cons p8699 .nil))) (by decide +kernel)
private theorem p324648547 : Nat.Prime 324648547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1), (173981, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p173981 .nil)))) (by decide +kernel)
private theorem row4503 : Covered 4503 4504 :=
  one (certified_pair (j:=4503) (d:=225) p324648097 p324648547 (by decide +kernel))
private theorem p324792473 : Nat.Prime 324792473 :=
  certified_prime (a:=3) (f:=[(2, 3), (97, 1), (277, 1), (1511, 1)]) (.cons p2 (.cons p97 (.cons p277 (.cons p1511 .nil)))) (by decide +kernel)
private theorem p1476329 : Nat.Prime 1476329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (41, 1), (643, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p643 .nil)))) (by decide +kernel)
private theorem p2952659 : Nat.Prime 2952659 :=
  certified_prime (a:=2) (f:=[(2, 1), (1476329, 1)]) (.cons p2 (.cons p1476329 .nil)) (by decide +kernel)
private theorem p324792491 : Nat.Prime 324792491 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (2952659, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2952659 .nil)))) (by decide +kernel)
private theorem row4504 : Covered 4504 4505 :=
  one (certified_pair (j:=4504) (d:=9) p324792473 p324792491 (by decide +kernel))
private theorem p324936191 : Nat.Prime 324936191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (101, 1), (433, 1), (743, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p433 (.cons p743 .nil))))) (by decide +kernel)
private theorem p564127 : Nat.Prime 564127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (167, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p563 .nil)))) (by decide +kernel)
private theorem p81234289 : Nat.Prime 81234289 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (564127, 1)]) (.cons p2 (.cons p3 (.cons p564127 .nil))) (by decide +kernel)
private theorem p324937157 : Nat.Prime 324937157 :=
  certified_prime (a:=2) (f:=[(2, 2), (81234289, 1)]) (.cons p2 (.cons p81234289 .nil)) (by decide +kernel)
private theorem row4505 : Covered 4505 4506 :=
  one (certified_pair (j:=4505) (d:=483) p324936191 p324937157 (by decide +kernel))
private theorem p62927 : Nat.Prime 62927 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (431, 1)]) (.cons p2 (.cons p73 (.cons p431 .nil))) (by decide +kernel)
private theorem p325080883 : Nat.Prime 325080883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (41, 1), (62927, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p62927 .nil))))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p520963 : Nat.Prime 520963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (6679, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6679 .nil)))) (by decide +kernel)
private theorem p325080913 : Nat.Prime 325080913 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (13, 1), (520963, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p520963 .nil)))) (by decide +kernel)
private theorem row4506 : Covered 4506 4507 :=
  one (certified_pair (j:=4506) (d:=15) p325080883 p325080913 (by decide +kernel))
private theorem p13711 : Nat.Prime 13711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p16261247 : Nat.Prime 16261247 :=
  certified_prime (a:=5) (f:=[(2, 1), (593, 1), (13711, 1)]) (.cons p2 (.cons p593 (.cons p13711 .nil))) (by decide +kernel)
private theorem p325224941 : Nat.Prime 325224941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (16261247, 1)]) (.cons p2 (.cons p5 (.cons p16261247 .nil))) (by decide +kernel)
private theorem p54331 : Nat.Prime 54331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p325225367 : Nat.Prime 325225367 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (73, 1), (54331, 1)]) (.cons p2 (.cons p41 (.cons p73 (.cons p54331 .nil)))) (by decide +kernel)
private theorem row4507 : Covered 4507 4508 :=
  one (certified_pair (j:=4507) (d:=213) p325224941 p325225367 (by decide +kernel))
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p48131 : Nat.Prime 48131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (4813, 1)]) (.cons p2 (.cons p5 (.cons p4813 .nil))) (by decide +kernel)
private theorem p96263 : Nat.Prime 96263 :=
  certified_prime (a:=5) (f:=[(2, 1), (48131, 1)]) (.cons p2 (.cons p48131 .nil)) (by decide +kernel)
private theorem p325368941 : Nat.Prime 325368941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 2), (96263, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p96263 .nil)))) (by decide +kernel)
private theorem p108529 : Nat.Prime 108529 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p325369943 : Nat.Prime 325369943 :=
  certified_prime (a:=5) (f:=[(2, 1), (1499, 1), (108529, 1)]) (.cons p2 (.cons p1499 (.cons p108529 .nil))) (by decide +kernel)
private theorem row4508 : Covered 4508 4509 :=
  one (certified_pair (j:=4508) (d:=501) p325368941 p325369943 (by decide +kernel))
private theorem p23629 : Nat.Prime 23629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 .nil)))) (by decide +kernel)
private theorem p661613 : Nat.Prime 661613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23629, 1)]) (.cons p2 (.cons p7 (.cons p23629 .nil))) (by decide +kernel)
private theorem p325513597 : Nat.Prime 325513597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (661613, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p661613 .nil)))) (by decide +kernel)
private theorem p1063771 : Nat.Prime 1063771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (59, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p601 .nil))))) (by decide +kernel)
private theorem p325513927 : Nat.Prime 325513927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (1063771, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1063771 .nil)))) (by decide +kernel)
private theorem row4509 : Covered 4509 4510 :=
  one (certified_pair (j:=4509) (d:=165) p325513597 p325513927 (by decide +kernel))
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p325657949 : Nat.Prime 325657949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 2), (19, 1), (5059, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p5059 .nil))))) (by decide +kernel)
private theorem p14802649 : Nat.Prime 14802649 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (71, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p71 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p325658279 : Nat.Prime 325658279 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (14802649, 1)]) (.cons p2 (.cons p11 (.cons p14802649 .nil))) (by decide +kernel)
private theorem row4510 : Covered 4510 4511 :=
  one (certified_pair (j:=4510) (d:=165) p325657949 p325658279 (by decide +kernel))
private theorem p3702301 : Nat.Prime 3702301 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p43 .nil)))))) (by decide +kernel)
private theorem p325802489 : Nat.Prime 325802489 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (3702301, 1)]) (.cons p2 (.cons p11 (.cons p3702301 .nil))) (by decide +kernel)
private theorem p22777 : Nat.Prime 22777 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1093297 : Nat.Prime 1093297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (22777, 1)]) (.cons p2 (.cons p3 (.cons p22777 .nil))) (by decide +kernel)
private theorem p325802507 : Nat.Prime 325802507 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (1093297, 1)]) (.cons p2 (.cons p149 (.cons p1093297 .nil))) (by decide +kernel)
private theorem row4511 : Covered 4511 4512 :=
  one (certified_pair (j:=4511) (d:=9) p325802489 p325802507 (by decide +kernel))
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p325946911 : Nat.Prime 325946911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (1871, 1), (5807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1871 (.cons p5807 .nil))))) (by decide +kernel)
private theorem p325946917 : Nat.Prime 325946917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (17, 2), (59, 2)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem row4512 : Covered 4512 4513 :=
  one (certified_pair (j:=4512) (d:=3) p325946911 p325946917 (by decide +kernel))
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p23292239 : Nat.Prime 23292239 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (113, 1), (4481, 1)]) (.cons p2 (.cons p23 (.cons p113 (.cons p4481 .nil)))) (by decide +kernel)
private theorem p326091347 : Nat.Prime 326091347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23292239, 1)]) (.cons p2 (.cons p7 (.cons p23292239 .nil))) (by decide +kernel)
private theorem p326091377 : Nat.Prime 326091377 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (19, 1), (109, 1), (757, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p109 (.cons p757 .nil))))) (by decide +kernel)
private theorem row4513 : Covered 4513 4514 :=
  one (certified_pair (j:=4513) (d:=15) p326091347 p326091377 (by decide +kernel))
private theorem p1080251 : Nat.Prime 1080251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (29, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p149 .nil)))) (by decide +kernel)
private theorem p326235803 : Nat.Prime 326235803 :=
  certified_prime (a:=2) (f:=[(2, 1), (151, 1), (1080251, 1)]) (.cons p2 (.cons p151 (.cons p1080251 .nil))) (by decide +kernel)
private theorem p8155897 : Nat.Prime 8155897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (43, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p1129 .nil))))) (by decide +kernel)
private theorem p326235881 : Nat.Prime 326235881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (8155897, 1)]) (.cons p2 (.cons p5 (.cons p8155897 .nil))) (by decide +kernel)
private theorem row4514 : Covered 4514 4515 :=
  one (certified_pair (j:=4514) (d:=39) p326235803 p326235881 (by decide +kernel))
private theorem p326380321 : Nat.Prime 326380321 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 3), (5, 1), (7, 1), (43, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p251 .nil)))))) (by decide +kernel)
private theorem p80231 : Nat.Prime 80231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (71, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p113 .nil)))) (by decide +kernel)
private theorem p481387 : Nat.Prime 481387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (80231, 1)]) (.cons p2 (.cons p3 (.cons p80231 .nil))) (by decide +kernel)
private theorem p326380387 : Nat.Prime 326380387 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (113, 1), (481387, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p481387 .nil)))) (by decide +kernel)
private theorem row4515 : Covered 4515 4516 :=
  one (certified_pair (j:=4515) (d:=33) p326380321 p326380387 (by decide +kernel))
private theorem p3549179 : Nat.Prime 3549179 :=
  certified_prime (a:=2) (f:=[(2, 1), (919, 1), (1931, 1)]) (.cons p2 (.cons p919 (.cons p1931 .nil))) (by decide +kernel)
private theorem p326524469 : Nat.Prime 326524469 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (3549179, 1)]) (.cons p2 (.cons p23 (.cons p3549179 .nil))) (by decide +kernel)
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5629747 : Nat.Prime 5629747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (233, 1), (4027, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p4027 .nil)))) (by decide +kernel)
private theorem p326525327 : Nat.Prime 326525327 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (5629747, 1)]) (.cons p2 (.cons p29 (.cons p5629747 .nil))) (by decide +kernel)
private theorem row4516 : Covered 4516 4517 :=
  one (certified_pair (j:=4516) (d:=429) p326524469 p326525327 (by decide +kernel))
private theorem p77081 : Nat.Prime 77081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p47 .nil)))) (by decide +kernel)
private theorem p326669279 : Nat.Prime 326669279 :=
  certified_prime (a:=23) (f:=[(2, 1), (13, 1), (163, 1), (77081, 1)]) (.cons p2 (.cons p13 (.cons p163 (.cons p77081 .nil)))) (by decide +kernel)
private theorem p6282109 : Nat.Prime 6282109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (97, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p257 .nil))))) (by decide +kernel)
private theorem p326669669 : Nat.Prime 326669669 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (6282109, 1)]) (.cons p2 (.cons p13 (.cons p6282109 .nil))) (by decide +kernel)
private theorem row4517 : Covered 4517 4518 :=
  one (certified_pair (j:=4517) (d:=195) p326669279 p326669669 (by decide +kernel))
private theorem p60521 : Nat.Prime 60521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p89 .nil)))) (by decide +kernel)
private theorem p9078151 : Nat.Prime 9078151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (60521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p60521 .nil)))) (by decide +kernel)
private theorem p326813437 : Nat.Prime 326813437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (9078151, 1)]) (.cons p2 (.cons p3 (.cons p9078151 .nil))) (by decide +kernel)
private theorem p39499 : Nat.Prime 39499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p227 .nil)))) (by decide +kernel)
private theorem p326814727 : Nat.Prime 326814727 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (7, 1), (197, 1), (39499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 (.cons p39499 .nil))))) (by decide +kernel)
private theorem row4518 : Covered 4518 4519 :=
  one (certified_pair (j:=4518) (d:=645) p326813437 p326814727 (by decide +kernel))
private theorem p60169 : Nat.Prime 60169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (23, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p109 .nil)))) (by decide +kernel)
private theorem p326958347 : Nat.Prime 326958347 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (60169, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p60169 .nil))))) (by decide +kernel)
private theorem p2404111 : Nat.Prime 2404111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (127, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 (.cons p631 .nil))))) (by decide +kernel)
private theorem p326959097 : Nat.Prime 326959097 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (2404111, 1)]) (.cons p2 (.cons p17 (.cons p2404111 .nil))) (by decide +kernel)
private theorem row4519 : Covered 4519 4520 :=
  one (certified_pair (j:=4519) (d:=375) p326958347 p326959097 (by decide +kernel))
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p28643 : Nat.Prime 28643 :=
  certified_prime (a:=2) (f:=[(2, 1), (14321, 1)]) (.cons p2 (.cons p14321 .nil)) (by decide +kernel)
private theorem p327103061 : Nat.Prime 327103061 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (571, 1), (28643, 1)]) (.cons p2 (.cons p5 (.cons p571 (.cons p28643 .nil)))) (by decide +kernel)
private theorem p239461 : Nat.Prime 239461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p307 .nil))))) (by decide +kernel)
private theorem p327103727 : Nat.Prime 327103727 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1), (239461, 1)]) (.cons p2 (.cons p683 (.cons p239461 .nil))) (by decide +kernel)
private theorem row4520 : Covered 4520 4521 :=
  one (certified_pair (j:=4520) (d:=333) p327103061 p327103727 (by decide +kernel))
private theorem p327247993 : Nat.Prime 327247993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (1213, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p1213 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p327248203 : Nat.Prime 327248203 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (1033, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1033 (.cons p1427 .nil))))) (by decide +kernel)
private theorem row4521 : Covered 4521 4522 :=
  one (certified_pair (j:=4521) (d:=105) p327247993 p327248203 (by decide +kernel))
private theorem p327392717 : Nat.Prime 327392717 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (29, 1), (239, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p239 (.cons p241 .nil))))) (by decide +kernel)
private theorem p6547859 : Nat.Prime 6547859 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1), (3121, 1)]) (.cons p2 (.cons p1049 (.cons p3121 .nil))) (by decide +kernel)
private theorem p327392951 : Nat.Prime 327392951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (6547859, 1)]) (.cons p2 (.cons p5 (.cons p6547859 .nil))) (by decide +kernel)
private theorem row4522 : Covered 4522 4523 :=
  one (certified_pair (j:=4522) (d:=117) p327392717 p327392951 (by decide +kernel))
private theorem p7417 : Nat.Prime 7417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p118673 : Nat.Prime 118673 :=
  certified_prime (a:=3) (f:=[(2, 4), (7417, 1)]) (.cons p2 (.cons p7417 .nil)) (by decide +kernel)
private theorem p7120381 : Nat.Prime 7120381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (118673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p118673 .nil)))) (by decide +kernel)
private theorem p327537527 : Nat.Prime 327537527 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (7120381, 1)]) (.cons p2 (.cons p23 (.cons p7120381 .nil))) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p177239 : Nat.Prime 177239 :=
  certified_prime (a:=17) (f:=[(2, 1), (23, 1), (3853, 1)]) (.cons p2 (.cons p23 (.cons p3853 .nil))) (by decide +kernel)
private theorem p81884419 : Nat.Prime 81884419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (177239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p177239 .nil))))) (by decide +kernel)
private theorem p327537677 : Nat.Prime 327537677 :=
  certified_prime (a:=2) (f:=[(2, 2), (81884419, 1)]) (.cons p2 (.cons p81884419 .nil)) (by decide +kernel)
private theorem row4523 : Covered 4523 4524 :=
  one (certified_pair (j:=4523) (d:=75) p327537527 p327537677 (by decide +kernel))
private theorem p23459 : Nat.Prime 23459 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (317, 1)]) (.cons p2 (.cons p37 (.cons p317 .nil))) (by decide +kernel)
private theorem p46919 : Nat.Prime 46919 :=
  certified_prime (a:=11) (f:=[(2, 1), (23459, 1)]) (.cons p2 (.cons p23459 .nil)) (by decide +kernel)
private theorem p327682297 : Nat.Prime 327682297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (97, 1), (46919, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p46919 .nil)))) (by decide +kernel)
private theorem p327682507 : Nat.Prime 327682507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (619, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p619 (.cons p1063 .nil))))) (by decide +kernel)
private theorem row4524 : Covered 4524 4525 :=
  one (certified_pair (j:=4524) (d:=105) p327682297 p327682507 (by decide +kernel))
private theorem p4523 : Nat.Prime 4523 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p20489191 : Nat.Prime 20489191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (151, 1), (4523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p4523 .nil))))) (by decide +kernel)
private theorem p327827057 : Nat.Prime 327827057 :=
  certified_prime (a:=3) (f:=[(2, 4), (20489191, 1)]) (.cons p2 (.cons p20489191 .nil)) (by decide +kernel)
private theorem p22877 : Nat.Prime 22877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p327827411 : Nat.Prime 327827411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1433, 1), (22877, 1)]) (.cons p2 (.cons p5 (.cons p1433 (.cons p22877 .nil)))) (by decide +kernel)
private theorem row4525 : Covered 4525 4526 :=
  one (certified_pair (j:=4525) (d:=177) p327827057 p327827411 (by decide +kernel))
private theorem p327972017 : Nat.Prime 327972017 :=
  certified_prime (a:=3) (f:=[(2, 4), (47, 1), (173, 1), (2521, 1)]) (.cons p2 (.cons p47 (.cons p173 (.cons p2521 .nil)))) (by decide +kernel)
private theorem p35281 : Nat.Prime 35281 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p163986089 : Nat.Prime 163986089 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1), (35281, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p35281 .nil)))) (by decide +kernel)
private theorem p327972179 : Nat.Prime 327972179 :=
  certified_prime (a:=2) (f:=[(2, 1), (163986089, 1)]) (.cons p2 (.cons p163986089 .nil)) (by decide +kernel)
private theorem row4526 : Covered 4526 4527 :=
  one (certified_pair (j:=4526) (d:=81) p327972017 p327972179 (by decide +kernel))
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p21163 : Nat.Prime 21163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p3527 .nil))) (by decide +kernel)
private theorem p84653 : Nat.Prime 84653 :=
  certified_prime (a:=2) (f:=[(2, 2), (21163, 1)]) (.cons p2 (.cons p21163 .nil)) (by decide +kernel)
private theorem p169307 : Nat.Prime 169307 :=
  certified_prime (a:=2) (f:=[(2, 1), (84653, 1)]) (.cons p2 (.cons p84653 .nil)) (by decide +kernel)
private theorem p328116967 : Nat.Prime 328116967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (19, 1), (169307, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p169307 .nil))))) (by decide +kernel)
private theorem p328117021 : Nat.Prime 328117021 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (29, 1), (31, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p31 (.cons p79 .nil)))))))) (by decide +kernel)
private theorem row4527 : Covered 4527 4528 :=
  one (certified_pair (j:=4527) (d:=27) p328116967 p328117021 (by decide +kernel))
private theorem p50101 : Nat.Prime 50101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 .nil)))) (by decide +kernel)
private theorem p82065439 : Nat.Prime 82065439 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (50101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p50101 .nil))))) (by decide +kernel)
private theorem p328261757 : Nat.Prime 328261757 :=
  certified_prime (a:=2) (f:=[(2, 2), (82065439, 1)]) (.cons p2 (.cons p82065439 .nil)) (by decide +kernel)
private theorem p328262087 : Nat.Prime 328262087 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (971, 1), (3931, 1)]) (.cons p2 (.cons p43 (.cons p971 (.cons p3931 .nil)))) (by decide +kernel)
private theorem row4528 : Covered 4528 4529 :=
  one (certified_pair (j:=4528) (d:=165) p328261757 p328262087 (by decide +kernel))
private theorem p20525429 : Nat.Prime 20525429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (103, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p103 (.cons p647 .nil))))) (by decide +kernel)
private theorem p41050859 : Nat.Prime 41050859 :=
  certified_prime (a:=2) (f:=[(2, 1), (20525429, 1)]) (.cons p2 (.cons p20525429 .nil)) (by decide +kernel)
private theorem p328406873 : Nat.Prime 328406873 :=
  certified_prime (a:=3) (f:=[(2, 3), (41050859, 1)]) (.cons p2 (.cons p41050859 .nil)) (by decide +kernel)
private theorem p6869 : Nat.Prime 6869 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (101, 1)]) (.cons p2 (.cons p17 (.cons p101 .nil))) (by decide +kernel)
private theorem p328406891 : Nat.Prime 328406891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (683, 1), (6869, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p683 (.cons p6869 .nil))))) (by decide +kernel)
private theorem row4529 : Covered 4529 4530 :=
  one (certified_pair (j:=4529) (d:=9) p328406873 p328406891 (by decide +kernel))
private theorem p608429 : Nat.Prime 608429 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (4111, 1)]) (.cons p2 (.cons p37 (.cons p4111 .nil))) (by decide +kernel)
private theorem p328551661 : Nat.Prime 328551661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (608429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p608429 .nil)))) (by decide +kernel)
private theorem p1368967 : Nat.Prime 1368967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p1511 .nil)))) (by decide +kernel)
private theorem p54758681 : Nat.Prime 54758681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (1368967, 1)]) (.cons p2 (.cons p5 (.cons p1368967 .nil))) (by decide +kernel)
private theorem p328552087 : Nat.Prime 328552087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (54758681, 1)]) (.cons p2 (.cons p3 (.cons p54758681 .nil))) (by decide +kernel)
private theorem row4530 : Covered 4530 4531 :=
  one (certified_pair (j:=4530) (d:=213) p328551661 p328552087 (by decide +kernel))
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p328696829 : Nat.Prime 328696829 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (233, 1), (2777, 1)]) (.cons p2 (.cons p127 (.cons p233 (.cons p2777 .nil)))) (by decide +kernel)
private theorem p12642191 : Nat.Prime 12642191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (281, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p281 (.cons p409 .nil))))) (by decide +kernel)
private theorem p328696967 : Nat.Prime 328696967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (12642191, 1)]) (.cons p2 (.cons p13 (.cons p12642191 .nil))) (by decide +kernel)
private theorem row4531 : Covered 4531 4532 :=
  one (certified_pair (j:=4531) (d:=69) p328696829 p328696967 (by decide +kernel))
private theorem p9403 : Nat.Prime 9403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1567, 1)]) (.cons p2 (.cons p3 (.cons p1567 .nil))) (by decide +kernel)
private theorem p328841717 : Nat.Prime 328841717 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1249, 1), (9403, 1)]) (.cons p2 (.cons p7 (.cons p1249 (.cons p9403 .nil)))) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p328842191 : Nat.Prime 328842191 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (4001, 1), (8219, 1)]) (.cons p2 (.cons p5 (.cons p4001 (.cons p8219 .nil)))) (by decide +kernel)
private theorem row4532 : Covered 4532 4533 :=
  one (certified_pair (j:=4532) (d:=237) p328841717 p328842191 (by decide +kernel))
private theorem p59341 : Nat.Prime 59341 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p712093 : Nat.Prime 712093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (59341, 1)]) (.cons p2 (.cons p3 (.cons p59341 .nil))) (by decide +kernel)
private theorem p328986967 : Nat.Prime 328986967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (712093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p712093 .nil))))) (by decide +kernel)
private theorem p74297 : Nat.Prime 74297 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (251, 1)]) (.cons p2 (.cons p37 (.cons p251 .nil))) (by decide +kernel)
private theorem p328987117 : Nat.Prime 328987117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (41, 1), (74297, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p74297 .nil)))) (by decide +kernel)
private theorem row4533 : Covered 4533 4534 :=
  one (certified_pair (j:=4533) (d:=75) p328986967 p328987117 (by decide +kernel))
private theorem p329132021 : Nat.Prime 329132021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (29, 1), (37, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p37 (.cons p313 .nil)))))) (by decide +kernel)
private theorem p20443 : Nat.Prime 20443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3407, 1)]) (.cons p2 (.cons p3 (.cons p3407 .nil))) (by decide +kernel)
private theorem p164566151 : Nat.Prime 164566151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (23, 1), (20443, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p20443 .nil))))) (by decide +kernel)
private theorem p329132303 : Nat.Prime 329132303 :=
  certified_prime (a:=5) (f:=[(2, 1), (164566151, 1)]) (.cons p2 (.cons p164566151 .nil)) (by decide +kernel)
private theorem row4534 : Covered 4534 4535 :=
  one (certified_pair (j:=4534) (d:=141) p329132021 p329132303 (by decide +kernel))
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p26959 : Nat.Prime 26959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p4493 .nil))) (by decide +kernel)
private theorem p329277227 : Nat.Prime 329277227 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (197, 1), (26959, 1)]) (.cons p2 (.cons p31 (.cons p197 (.cons p26959 .nil)))) (by decide +kernel)
private theorem p1646387 : Nat.Prime 1646387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (5113, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p5113 .nil)))) (by decide +kernel)
private theorem p329277401 : Nat.Prime 329277401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (1646387, 1)]) (.cons p2 (.cons p5 (.cons p1646387 .nil))) (by decide +kernel)
private theorem row4535 : Covered 4535 4536 :=
  one (certified_pair (j:=4535) (d:=87) p329277227 p329277401 (by decide +kernel))
private theorem p329422417 : Nat.Prime 329422417 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1), (109, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p109 (.cons p797 .nil))))) (by decide +kernel)
private theorem p26993 : Nat.Prime 26993 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p241 .nil))) (by decide +kernel)
private theorem p54903763 : Nat.Prime 54903763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (113, 1), (26993, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p26993 .nil)))) (by decide +kernel)
private theorem p329422579 : Nat.Prime 329422579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (54903763, 1)]) (.cons p2 (.cons p3 (.cons p54903763 .nil))) (by decide +kernel)
private theorem row4536 : Covered 4536 4537 :=
  one (certified_pair (j:=4536) (d:=81) p329422417 p329422579 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p52697 : Nat.Prime 52697 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (941, 1)]) (.cons p2 (.cons p7 (.cons p941 .nil))) (by decide +kernel)
private theorem p329567039 : Nat.Prime 329567039 :=
  certified_prime (a:=7) (f:=[(2, 1), (53, 1), (59, 1), (52697, 1)]) (.cons p2 (.cons p53 (.cons p59 (.cons p52697 .nil)))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p858251 : Nat.Prime 858251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (3433, 1)]) (.cons p2 (.cons p5 (.cons p3433 .nil))) (by decide +kernel)
private theorem p82392097 : Nat.Prime 82392097 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (858251, 1)]) (.cons p2 (.cons p3 (.cons p858251 .nil))) (by decide +kernel)
private theorem p329568389 : Nat.Prime 329568389 :=
  certified_prime (a:=2) (f:=[(2, 2), (82392097, 1)]) (.cons p2 (.cons p82392097 .nil)) (by decide +kernel)
private theorem row4537 : Covered 4537 4538 :=
  one (certified_pair (j:=4537) (d:=675) p329567039 p329568389 (by decide +kernel))
private theorem p2140993 : Nat.Prime 2140993 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 4), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p329712923 : Nat.Prime 329712923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (2140993, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2140993 .nil)))) (by decide +kernel)
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p329713001 : Nat.Prime 329713001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (53, 1), (6221, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p6221 .nil)))) (by decide +kernel)
private theorem row4538 : Covered 4538 4539 :=
  one (certified_pair (j:=4538) (d:=39) p329712923 p329713001 (by decide +kernel))
private theorem p2036161 : Nat.Prime 2036161 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (5, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 .nil))))) (by decide +kernel)
private theorem p329858083 : Nat.Prime 329858083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (2036161, 1)]) (.cons p2 (.cons p3 (.cons p2036161 .nil))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p329858401 : Nat.Prime 329858401 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (167, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p823 .nil))))) (by decide +kernel)
private theorem row4539 : Covered 4539 4540 :=
  one (certified_pair (j:=4539) (d:=159) p329858083 p329858401 (by decide +kernel))
private theorem p33937 : Nat.Prime 33937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p330003389 : Nat.Prime 330003389 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (17, 1), (33937, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p33937 .nil))))) (by decide +kernel)
private theorem p625007 : Nat.Prime 625007 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (61, 1), (109, 1)]) (.cons p2 (.cons p47 (.cons p61 (.cons p109 .nil)))) (by decide +kernel)
private theorem p15000169 : Nat.Prime 15000169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (625007, 1)]) (.cons p2 (.cons p3 (.cons p625007 .nil))) (by decide +kernel)
private theorem p330003719 : Nat.Prime 330003719 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (15000169, 1)]) (.cons p2 (.cons p11 (.cons p15000169 .nil))) (by decide +kernel)
private theorem row4540 : Covered 4540 4541 :=
  one (certified_pair (j:=4540) (d:=165) p330003389 p330003719 (by decide +kernel))
private theorem p793627 : Nat.Prime 793627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (349, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p379 .nil)))) (by decide +kernel)
private theorem p12698033 : Nat.Prime 12698033 :=
  certified_prime (a:=3) (f:=[(2, 4), (793627, 1)]) (.cons p2 (.cons p793627 .nil)) (by decide +kernel)
private theorem p330148859 : Nat.Prime 330148859 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (12698033, 1)]) (.cons p2 (.cons p13 (.cons p12698033 .nil))) (by decide +kernel)
private theorem p330148937 : Nat.Prime 330148937 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 2), (113, 1), (2161, 1)]) (.cons p2 (.cons p13 (.cons p113 (.cons p2161 .nil)))) (by decide +kernel)
private theorem row4541 : Covered 4541 4542 :=
  one (certified_pair (j:=4541) (d:=39) p330148859 p330148937 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p949121 : Nat.Prime 949121 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (1483, 1)]) (.cons p2 (.cons p5 (.cons p1483 .nil))) (by decide +kernel)
private theorem p330294109 : Nat.Prime 330294109 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (29, 1), (949121, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p949121 .nil)))) (by decide +kernel)
private theorem p426737 : Nat.Prime 426737 :=
  certified_prime (a:=3) (f:=[(2, 4), (149, 1), (179, 1)]) (.cons p2 (.cons p149 (.cons p179 .nil))) (by decide +kernel)
private theorem p330294439 : Nat.Prime 330294439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (426737, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p426737 .nil)))) (by decide +kernel)
private theorem row4542 : Covered 4542 4543 :=
  one (certified_pair (j:=4542) (d:=165) p330294109 p330294439 (by decide +kernel))
private theorem p1180141 : Nat.Prime 1180141 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (17, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p330439481 : Nat.Prime 330439481 :=
  certified_prime (a:=19) (f:=[(2, 3), (5, 1), (7, 1), (1180141, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1180141 .nil)))) (by decide +kernel)
private theorem p330439883 : Nat.Prime 330439883 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (1279, 2)]) (.cons p2 (.cons p101 (.cons p1279 .nil))) (by decide +kernel)
private theorem row4543 : Covered 4543 4544 :=
  one (certified_pair (j:=4543) (d:=201) p330439481 p330439883 (by decide +kernel))
private theorem p16301 : Nat.Prime 16301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p2542957 : Nat.Prime 2542957 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (16301, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p16301 .nil)))) (by decide +kernel)
private theorem p330584411 : Nat.Prime 330584411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (2542957, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2542957 .nil)))) (by decide +kernel)
private theorem p279211 : Nat.Prime 279211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p227 .nil))))) (by decide +kernel)
private theorem p41323229 : Nat.Prime 41323229 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (279211, 1)]) (.cons p2 (.cons p37 (.cons p279211 .nil))) (by decide +kernel)
private theorem p330585833 : Nat.Prime 330585833 :=
  certified_prime (a:=3) (f:=[(2, 3), (41323229, 1)]) (.cons p2 (.cons p41323229 .nil)) (by decide +kernel)
private theorem row4544 : Covered 4544 4545 :=
  one (certified_pair (j:=4544) (d:=711) p330584411 p330585833 (by decide +kernel))
private theorem p9349 : Nat.Prime 9349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2505533 : Nat.Prime 2505533 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (9349, 1)]) (.cons p2 (.cons p67 (.cons p9349 .nil))) (by decide +kernel)
private theorem p330730357 : Nat.Prime 330730357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (2505533, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2505533 .nil)))) (by decide +kernel)
private theorem p8221 : Nat.Prime 8221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p330730831 : Nat.Prime 330730831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (149, 1), (8221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p8221 .nil))))) (by decide +kernel)
private theorem row4545 : Covered 4545 4546 :=
  one (certified_pair (j:=4545) (d:=237) p330730357 p330730831 (by decide +kernel))
private theorem p1088407 : Nat.Prime 1088407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (23, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p239 .nil))))) (by decide +kernel)
private theorem p330875729 : Nat.Prime 330875729 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (1088407, 1)]) (.cons p2 (.cons p19 (.cons p1088407 .nil))) (by decide +kernel)
private theorem p214021 : Nat.Prime 214021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p41 .nil))))) (by decide +kernel)
private theorem p330876467 : Nat.Prime 330876467 :=
  certified_prime (a:=2) (f:=[(2, 1), (773, 1), (214021, 1)]) (.cons p2 (.cons p773 (.cons p214021 .nil))) (by decide +kernel)
private theorem row4546 : Covered 4546 4547 :=
  one (certified_pair (j:=4546) (d:=369) p330875729 p330876467 (by decide +kernel))
private theorem p34381 : Nat.Prime 34381 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 .nil)))) (by decide +kernel)
private theorem p331020269 : Nat.Prime 331020269 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (83, 1), (34381, 1)]) (.cons p2 (.cons p29 (.cons p83 (.cons p34381 .nil)))) (by decide +kernel)
private theorem p71899 : Nat.Prime 71899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p521 .nil)))) (by decide +kernel)
private theorem p165511499 : Nat.Prime 165511499 :=
  certified_prime (a:=2) (f:=[(2, 1), (1151, 1), (71899, 1)]) (.cons p2 (.cons p1151 (.cons p71899 .nil))) (by decide +kernel)
private theorem p331022999 : Nat.Prime 331022999 :=
  certified_prime (a:=13) (f:=[(2, 1), (165511499, 1)]) (.cons p2 (.cons p165511499 .nil)) (by decide +kernel)
private theorem row4547 : Covered 4547 4548 :=
  one (certified_pair (j:=4547) (d:=1365) p331020269 p331022999 (by decide +kernel))
private theorem p55194527 : Nat.Prime 55194527 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (193, 1), (6217, 1)]) (.cons p2 (.cons p23 (.cons p193 (.cons p6217 .nil)))) (by decide +kernel)
private theorem p331167163 : Nat.Prime 331167163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (55194527, 1)]) (.cons p2 (.cons p3 (.cons p55194527 .nil))) (by decide +kernel)
private theorem p31721 : Nat.Prime 31721 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p331167241 : Nat.Prime 331167241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (31721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p31721 .nil))))) (by decide +kernel)
private theorem row4548 : Covered 4548 4549 :=
  one (certified_pair (j:=4548) (d:=39) p331167163 p331167241 (by decide +kernel))
private theorem p39367 : Nat.Prime 39367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 9)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p331312673 : Nat.Prime 331312673 :=
  certified_prime (a:=3) (f:=[(2, 5), (263, 1), (39367, 1)]) (.cons p2 (.cons p263 (.cons p39367 .nil))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p110807 : Nat.Prime 110807 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (3259, 1)]) (.cons p2 (.cons p17 (.cons p3259 .nil))) (by decide +kernel)
private theorem p331312931 : Nat.Prime 331312931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (110807, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p110807 .nil))))) (by decide +kernel)
private theorem row4549 : Covered 4549 4550 :=
  one (certified_pair (j:=4549) (d:=129) p331312673 p331312931 (by decide +kernel))
private theorem p106373 : Nat.Prime 106373 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p131 .nil)))) (by decide +kernel)
private theorem p331458269 : Nat.Prime 331458269 :=
  certified_prime (a:=3) (f:=[(2, 2), (19, 1), (41, 1), (106373, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p106373 .nil)))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p165729299 : Nat.Prime 165729299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (179, 1), (1613, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p179 (.cons p1613 .nil))))) (by decide +kernel)
private theorem p331458599 : Nat.Prime 331458599 :=
  certified_prime (a:=17) (f:=[(2, 1), (165729299, 1)]) (.cons p2 (.cons p165729299 .nil)) (by decide +kernel)
private theorem row4550 : Covered 4550 4551 :=
  one (certified_pair (j:=4550) (d:=165) p331458269 p331458599 (by decide +kernel))
private theorem p428429 : Nat.Prime 428429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (13, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p107 .nil))))) (by decide +kernel)
private theorem p331604047 : Nat.Prime 331604047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (43, 1), (428429, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p428429 .nil)))) (by decide +kernel)
private theorem p891409 : Nat.Prime 891409 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 .nil)))) (by decide +kernel)
private theorem p331604149 : Nat.Prime 331604149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (31, 1), (891409, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p891409 .nil)))) (by decide +kernel)
private theorem row4551 : Covered 4551 4552 :=
  one (certified_pair (j:=4551) (d:=51) p331604047 p331604149 (by decide +kernel))
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p15383 : Nat.Prime 15383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7691, 1)]) (.cons p2 (.cons p7691 .nil)) (by decide +kernel)
private theorem p331749779 : Nat.Prime 331749779 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (263, 1), (15383, 1)]) (.cons p2 (.cons p41 (.cons p263 (.cons p15383 .nil)))) (by decide +kernel)
private theorem p1594951 : Nat.Prime 1594951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p331749809 : Nat.Prime 331749809 :=
  certified_prime (a:=6) (f:=[(2, 4), (13, 1), (1594951, 1)]) (.cons p2 (.cons p13 (.cons p1594951 .nil))) (by decide +kernel)
private theorem row4552 : Covered 4552 4553 :=
  one (certified_pair (j:=4552) (d:=15) p331749779 p331749809 (by decide +kernel))
private theorem p9761629 : Nat.Prime 9761629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1), (4259, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p4259 .nil)))) (by decide +kernel)
private theorem p331895387 : Nat.Prime 331895387 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (9761629, 1)]) (.cons p2 (.cons p17 (.cons p9761629 .nil))) (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p331895657 : Nat.Prime 331895657 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (173, 1), (5849, 1)]) (.cons p2 (.cons p41 (.cons p173 (.cons p5849 .nil)))) (by decide +kernel)
private theorem row4553 : Covered 4553 4554 :=
  one (certified_pair (j:=4553) (d:=135) p331895387 p331895657 (by decide +kernel))
private theorem p332040493 : Nat.Prime 332040493 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (293, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p293 (.cons p1499 .nil))))) (by decide +kernel)
private theorem p299137 : Nat.Prime 299137 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p332042071 : Nat.Prime 332042071 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (299137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p299137 .nil))))) (by decide +kernel)
private theorem row4554 : Covered 4554 4555 :=
  one (certified_pair (j:=4554) (d:=789) p332040493 p332042071 (by decide +kernel))
private theorem p20887 : Nat.Prime 20887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 2)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p332186849 : Nat.Prime 332186849 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (71, 1), (20887, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p20887 .nil)))) (by decide +kernel)
private theorem p332187299 : Nat.Prime 332187299 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (23, 1), (43, 1), (8839, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p43 (.cons p8839 .nil))))) (by decide +kernel)
private theorem row4555 : Covered 4555 4556 :=
  one (certified_pair (j:=4555) (d:=225) p332186849 p332187299 (by decide +kernel))
private theorem p60889 : Nat.Prime 60889 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (43, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p332332163 : Nat.Prime 332332163 :=
  certified_prime (a:=2) (f:=[(2, 1), (2729, 1), (60889, 1)]) (.cons p2 (.cons p2729 (.cons p60889 .nil))) (by decide +kernel)
private theorem p12853 : Nat.Prime 12853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p51413 : Nat.Prime 51413 :=
  certified_prime (a:=2) (f:=[(2, 2), (12853, 1)]) (.cons p2 (.cons p12853 .nil)) (by decide +kernel)
private theorem p332333633 : Nat.Prime 332333633 :=
  certified_prime (a:=3) (f:=[(2, 6), (101, 1), (51413, 1)]) (.cons p2 (.cons p101 (.cons p51413 .nil))) (by decide +kernel)
private theorem row4556 : Covered 4556 4557 :=
  one (certified_pair (j:=4556) (d:=735) p332332163 p332333633 (by decide +kernel))
private theorem p346331 : Nat.Prime 346331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (587, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p587 .nil)))) (by decide +kernel)
private theorem p692663 : Nat.Prime 692663 :=
  certified_prime (a:=5) (f:=[(2, 1), (346331, 1)]) (.cons p2 (.cons p346331 .nil)) (by decide +kernel)
private theorem p1385327 : Nat.Prime 1385327 :=
  certified_prime (a:=5) (f:=[(2, 1), (692663, 1)]) (.cons p2 (.cons p692663 .nil)) (by decide +kernel)
private theorem p332478481 : Nat.Prime 332478481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (1385327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1385327 .nil)))) (by decide +kernel)
private theorem p19301 : Nat.Prime 19301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p332479027 : Nat.Prime 332479027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (29, 1), (19301, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p19301 .nil))))) (by decide +kernel)
private theorem row4557 : Covered 4557 4558 :=
  one (certified_pair (j:=4557) (d:=273) p332478481 p332479027 (by decide +kernel))
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p332624297 : Nat.Prime 332624297 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (317, 1), (4231, 1)]) (.cons p2 (.cons p31 (.cons p317 (.cons p4231 .nil)))) (by decide +kernel)
private theorem p3881 : Nat.Prime 3881 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p42853 : Nat.Prime 42853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3571, 1)]) (.cons p2 (.cons p3 (.cons p3571 .nil))) (by decide +kernel)
private theorem p332624987 : Nat.Prime 332624987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3881, 1), (42853, 1)]) (.cons p2 (.cons p3881 (.cons p42853 .nil))) (by decide +kernel)
private theorem row4558 : Covered 4558 4559 :=
  one (certified_pair (j:=4558) (d:=345) p332624297 p332624987 (by decide +kernel))
private theorem p3869417 : Nat.Prime 3869417 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (47, 1), (251, 1)]) (.cons p2 (.cons p41 (.cons p47 (.cons p251 .nil)))) (by decide +kernel)
private theorem p332769863 : Nat.Prime 332769863 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (3869417, 1)]) (.cons p2 (.cons p43 (.cons p3869417 .nil))) (by decide +kernel)
private theorem p332771261 : Nat.Prime 332771261 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (683, 1), (1433, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p683 (.cons p1433 .nil))))) (by decide +kernel)
private theorem row4559 : Covered 4559 4560 :=
  one (certified_pair (j:=4559) (d:=699) p332769863 p332771261 (by decide +kernel))
private theorem p866969 : Nat.Prime 866969 :=
  certified_prime (a:=3) (f:=[(2, 3), (307, 1), (353, 1)]) (.cons p2 (.cons p307 (.cons p353 .nil))) (by decide +kernel)
private theorem p332916097 : Nat.Prime 332916097 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (866969, 1)]) (.cons p2 (.cons p3 (.cons p866969 .nil))) (by decide +kernel)
private theorem p23561 : Nat.Prime 23561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p332916931 : Nat.Prime 332916931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (157, 1), (23561, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p23561 .nil))))) (by decide +kernel)
private theorem row4560 : Covered 4560 4561 :=
  one (certified_pair (j:=4560) (d:=417) p332916097 p332916931 (by decide +kernel))
private theorem p7723 : Nat.Prime 7723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p21563 : Nat.Prime 21563 :=
  certified_prime (a:=2) (f:=[(2, 1), (10781, 1)]) (.cons p2 (.cons p10781 .nil)) (by decide +kernel)
private theorem p333062099 : Nat.Prime 333062099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7723, 1), (21563, 1)]) (.cons p2 (.cons p7723 (.cons p21563 .nil))) (by decide +kernel)
private theorem p310693 : Nat.Prime 310693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p333062897 : Nat.Prime 333062897 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (310693, 1)]) (.cons p2 (.cons p67 (.cons p310693 .nil))) (by decide +kernel)
private theorem row4561 : Covered 4561 4562 :=
  one (certified_pair (j:=4561) (d:=399) p333062099 p333062897 (by decide +kernel))
private theorem p333208331 : Nat.Prime 333208331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (13, 1), (17, 2), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p412387 : Nat.Prime 412387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p311 .nil))))) (by decide +kernel)
private theorem p333208697 : Nat.Prime 333208697 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1), (412387, 1)]) (.cons p2 (.cons p101 (.cons p412387 .nil))) (by decide +kernel)
private theorem row4562 : Covered 4562 4563 :=
  one (certified_pair (j:=4562) (d:=183) p333208331 p333208697 (by decide +kernel))
private theorem p229583 : Nat.Prime 229583 :=
  certified_prime (a:=7) (f:=[(2, 1), (191, 1), (601, 1)]) (.cons p2 (.cons p191 (.cons p601 .nil))) (by decide +kernel)
private theorem p333354517 : Nat.Prime 333354517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (229583, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p229583 .nil)))) (by decide +kernel)
private theorem p8513 : Nat.Prime 8513 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p17027 : Nat.Prime 17027 :=
  certified_prime (a:=2) (f:=[(2, 1), (8513, 1)]) (.cons p2 (.cons p8513 .nil)) (by decide +kernel)
private theorem p333354607 : Nat.Prime 333354607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (251, 1), (17027, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p251 (.cons p17027 .nil))))) (by decide +kernel)
private theorem row4563 : Covered 4563 4564 :=
  one (certified_pair (j:=4563) (d:=45) p333354517 p333354607 (by decide +kernel))
private theorem p333500357 : Nat.Prime 333500357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (31, 1), (97, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p31 (.cons p97 (.cons p233 .nil)))))) (by decide +kernel)
private theorem p1378103 : Nat.Prime 1378103 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (37, 1), (1693, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1693 .nil)))) (by decide +kernel)
private theorem p333500927 : Nat.Prime 333500927 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (1378103, 1)]) (.cons p2 (.cons p11 (.cons p1378103 .nil))) (by decide +kernel)
private theorem row4564 : Covered 4564 4565 :=
  one (certified_pair (j:=4564) (d:=285) p333500357 p333500927 (by decide +kernel))
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p33997 : Nat.Prime 33997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p2833 .nil))) (by decide +kernel)
private theorem p333646559 : Nat.Prime 333646559 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 1), (701, 1), (33997, 1)]) (.cons p2 (.cons p7 (.cons p701 (.cons p33997 .nil)))) (by decide +kernel)
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p33811 : Nat.Prime 33811 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p333646949 : Nat.Prime 333646949 :=
  certified_prime (a:=2) (f:=[(2, 2), (2467, 1), (33811, 1)]) (.cons p2 (.cons p2467 (.cons p33811 .nil))) (by decide +kernel)
private theorem row4565 : Covered 4565 4566 :=
  one (certified_pair (j:=4565) (d:=195) p333646559 p333646949 (by decide +kernel))
private theorem p67679 : Nat.Prime 67679 :=
  certified_prime (a:=19) (f:=[(2, 1), (13, 1), (19, 1), (137, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p137 .nil)))) (by decide +kernel)
private theorem p333792829 : Nat.Prime 333792829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (137, 1), (67679, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p67679 .nil)))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p333792967 : Nat.Prime 333792967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (47, 1), (83, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 (.cons p83 (.cons p1097 .nil)))))) (by decide +kernel)
private theorem row4566 : Covered 4566 4567 :=
  one (certified_pair (j:=4566) (d:=69) p333792829 p333792967 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p6678779 : Nat.Prime 6678779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1213, 1), (2753, 1)]) (.cons p2 (.cons p1213 (.cons p2753 .nil))) (by decide +kernel)
private theorem p333938951 : Nat.Prime 333938951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (6678779, 1)]) (.cons p2 (.cons p5 (.cons p6678779 .nil))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p333939197 : Nat.Prime 333939197 :=
  certified_prime (a:=2) (f:=[(2, 2), (6899, 1), (12101, 1)]) (.cons p2 (.cons p6899 (.cons p12101 .nil))) (by decide +kernel)
private theorem row4567 : Covered 4567 4568 :=
  one (certified_pair (j:=4567) (d:=123) p333938951 p333939197 (by decide +kernel))
private theorem p37253 : Nat.Prime 37253 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (139, 1)]) (.cons p2 (.cons p67 (.cons p139 .nil))) (by decide +kernel)
private theorem p8791709 : Nat.Prime 8791709 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (37253, 1)]) (.cons p2 (.cons p59 (.cons p37253 .nil))) (by decide +kernel)
private theorem p334084943 : Nat.Prime 334084943 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (8791709, 1)]) (.cons p2 (.cons p19 (.cons p8791709 .nil))) (by decide +kernel)
private theorem p1518571 : Nat.Prime 1518571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (47, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p359 .nil))))) (by decide +kernel)
private theorem p334085621 : Nat.Prime 334085621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (1518571, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1518571 .nil)))) (by decide +kernel)
private theorem row4568 : Covered 4568 4569 :=
  one (certified_pair (j:=4568) (d:=339) p334084943 p334085621 (by decide +kernel))
private theorem p11827 : Nat.Prime 11827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p334231021 : Nat.Prime 334231021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (157, 1), (11827, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p11827 .nil))))) (by decide +kernel)
private theorem p311203 : Nat.Prime 311203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (17, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 .nil)))) (by decide +kernel)
private theorem p334232023 : Nat.Prime 334232023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (179, 1), (311203, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p311203 .nil)))) (by decide +kernel)
private theorem row4569 : Covered 4569 4570 :=
  one (certified_pair (j:=4569) (d:=501) p334231021 p334232023 (by decide +kernel))
private theorem p5179 : Nat.Prime 5179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p16141 : Nat.Prime 16141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p334376957 : Nat.Prime 334376957 :=
  certified_prime (a:=2) (f:=[(2, 2), (5179, 1), (16141, 1)]) (.cons p2 (.cons p5179 (.cons p16141 .nil))) (by decide +kernel)
private theorem p50207 : Nat.Prime 50207 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1931, 1)]) (.cons p2 (.cons p13 (.cons p1931 .nil))) (by decide +kernel)
private theorem p33437863 : Nat.Prime 33437863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (37, 1), (50207, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p50207 .nil)))) (by decide +kernel)
private theorem p334378631 : Nat.Prime 334378631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (33437863, 1)]) (.cons p2 (.cons p5 (.cons p33437863 .nil))) (by decide +kernel)
private theorem row4570 : Covered 4570 4571 :=
  one (certified_pair (j:=4570) (d:=837) p334376957 p334378631 (by decide +kernel))
private theorem p108541 : Nat.Prime 108541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p334523363 : Nat.Prime 334523363 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1), (108541, 1)]) (.cons p2 (.cons p23 (.cons p67 (.cons p108541 .nil)))) (by decide +kernel)
private theorem p10453901 : Nat.Prime 10453901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (107, 1), (977, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p977 .nil)))) (by decide +kernel)
private theorem p334524833 : Nat.Prime 334524833 :=
  certified_prime (a:=3) (f:=[(2, 5), (10453901, 1)]) (.cons p2 (.cons p10453901 .nil)) (by decide +kernel)
private theorem row4571 : Covered 4571 4572 :=
  one (certified_pair (j:=4571) (d:=735) p334523363 p334524833 (by decide +kernel))
private theorem p53633 : Nat.Prime 53633 :=
  certified_prime (a:=3) (f:=[(2, 7), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p5577833 : Nat.Prime 5577833 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (53633, 1)]) (.cons p2 (.cons p13 (.cons p53633 .nil))) (by decide +kernel)
private theorem p334669981 : Nat.Prime 334669981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5577833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5577833 .nil)))) (by decide +kernel)
private theorem p563419 : Nat.Prime 563419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (113, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p277 .nil)))) (by decide +kernel)
private theorem p334670887 : Nat.Prime 334670887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (11, 1), (563419, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p563419 .nil)))) (by decide +kernel)
private theorem row4572 : Covered 4572 4573 :=
  one (certified_pair (j:=4572) (d:=453) p334669981 p334670887 (by decide +kernel))
private theorem p334816631 : Nat.Prime 334816631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (157, 1), (167, 1), (1277, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p167 (.cons p1277 .nil))))) (by decide +kernel)
private theorem p9907 : Nat.Prime 9907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 .nil)))) (by decide +kernel)
private theorem p334816973 : Nat.Prime 334816973 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (71, 1), (9907, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p71 (.cons p9907 .nil))))) (by decide +kernel)
private theorem row4573 : Covered 4573 4574 :=
  one (certified_pair (j:=4573) (d:=171) p334816631 p334816973 (by decide +kernel))
private theorem p334962893 : Nat.Prime 334962893 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1), (89, 1), (3719, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p89 (.cons p3719 .nil))))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p334963511 : Nat.Prime 334963511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 5), (1993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1993 .nil)))) (by decide +kernel)
private theorem row4574 : Covered 4574 4575 :=
  one (certified_pair (j:=4574) (d:=309) p334962893 p334963511 (by decide +kernel))
private theorem p43943 : Nat.Prime 43943 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (173, 1)]) (.cons p2 (.cons p127 (.cons p173 .nil))) (by decide +kernel)
private theorem p335109319 : Nat.Prime 335109319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (41, 1), (43943, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p43943 .nil))))) (by decide +kernel)
private theorem p27925829 : Nat.Prime 27925829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (613, 1), (1627, 1)]) (.cons p2 (.cons p7 (.cons p613 (.cons p1627 .nil)))) (by decide +kernel)
private theorem p335109949 : Nat.Prime 335109949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (27925829, 1)]) (.cons p2 (.cons p3 (.cons p27925829 .nil))) (by decide +kernel)
private theorem row4575 : Covered 4575 4576 :=
  one (certified_pair (j:=4575) (d:=315) p335109319 p335109949 (by decide +kernel))
private theorem p511061 : Nat.Prime 511061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (23, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p101 .nil))))) (by decide +kernel)
private theorem p335256017 : Nat.Prime 335256017 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (511061, 1)]) (.cons p2 (.cons p41 (.cons p511061 .nil))) (by decide +kernel)
private theorem p335256179 : Nat.Prime 335256179 :=
  certified_prime (a:=6) (f:=[(2, 1), (19, 1), (71, 1), (313, 1), (397, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p313 (.cons p397 .nil))))) (by decide +kernel)
private theorem row4576 : Covered 4576 4577 :=
  one (certified_pair (j:=4576) (d:=81) p335256017 p335256179 (by decide +kernel))
private theorem p151903 : Nat.Prime 151903 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1822837 : Nat.Prime 1822837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (151903, 1)]) (.cons p2 (.cons p3 (.cons p151903 .nil))) (by decide +kernel)
private theorem p335402009 : Nat.Prime 335402009 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (1822837, 1)]) (.cons p2 (.cons p23 (.cons p1822837 .nil))) (by decide +kernel)
private theorem p2540933 : Nat.Prime 2540933 :=
  certified_prime (a:=2) (f:=[(2, 2), (439, 1), (1447, 1)]) (.cons p2 (.cons p439 (.cons p1447 .nil))) (by decide +kernel)
private theorem p15245599 : Nat.Prime 15245599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2540933, 1)]) (.cons p2 (.cons p3 (.cons p2540933 .nil))) (by decide +kernel)
private theorem p335403179 : Nat.Prime 335403179 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (15245599, 1)]) (.cons p2 (.cons p11 (.cons p15245599 .nil))) (by decide +kernel)
private theorem row4577 : Covered 4577 4578 :=
  one (certified_pair (j:=4577) (d:=585) p335402009 p335403179 (by decide +kernel))
private theorem p101681 : Nat.Prime 101681 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p41 .nil)))) (by decide +kernel)
private theorem p203363 : Nat.Prime 203363 :=
  certified_prime (a:=2) (f:=[(2, 1), (101681, 1)]) (.cons p2 (.cons p101681 .nil)) (by decide +kernel)
private theorem p335548951 : Nat.Prime 335548951 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (203363, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p203363 .nil))))) (by decide +kernel)
private theorem p335549293 : Nat.Prime 335549293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (571, 1), (3767, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p571 (.cons p3767 .nil))))) (by decide +kernel)
private theorem row4578 : Covered 4578 4579 :=
  one (certified_pair (j:=4578) (d:=171) p335548951 p335549293 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p335695517 : Nat.Prime 335695517 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (157, 1), (3163, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p3163 .nil)))) (by decide +kernel)
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p21961 : Nat.Prime 21961 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p335695847 : Nat.Prime 335695847 :=
  certified_prime (a:=5) (f:=[(2, 1), (7643, 1), (21961, 1)]) (.cons p2 (.cons p7643 (.cons p21961 .nil))) (by decide +kernel)
private theorem row4579 : Covered 4579 4580 :=
  one (certified_pair (j:=4579) (d:=165) p335695517 p335695847 (by decide +kernel))
private theorem p122839 : Nat.Prime 122839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p347 .nil)))) (by decide +kernel)
private theorem p335841827 : Nat.Prime 335841827 :=
  certified_prime (a:=2) (f:=[(2, 1), (1367, 1), (122839, 1)]) (.cons p2 (.cons p1367 (.cons p122839 .nil))) (by decide +kernel)
private theorem p29153 : Nat.Prime 29153 :=
  certified_prime (a:=3) (f:=[(2, 5), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p2099017 : Nat.Prime 2099017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (29153, 1)]) (.cons p2 (.cons p3 (.cons p29153 .nil))) (by decide +kernel)
private theorem p335842721 : Nat.Prime 335842721 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (2099017, 1)]) (.cons p2 (.cons p5 (.cons p2099017 .nil))) (by decide +kernel)
private theorem row4580 : Covered 4580 4581 :=
  one (certified_pair (j:=4580) (d:=447) p335841827 p335842721 (by decide +kernel))
private theorem p37357 : Nat.Prime 37357 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p335988859 : Nat.Prime 335988859 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1499, 1), (37357, 1)]) (.cons p2 (.cons p3 (.cons p1499 (.cons p37357 .nil)))) (by decide +kernel)
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p335988937 : Nat.Prime 335988937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (1229, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p1229 (.cons p3797 .nil)))) (by decide +kernel)
private theorem row4581 : Covered 4581 4582 :=
  one (certified_pair (j:=4581) (d:=39) p335988859 p335988937 (by decide +kernel))
private theorem p336135461 : Nat.Prime 336135461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (293, 1), (3019, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p293 (.cons p3019 .nil))))) (by decide +kernel)
private theorem p41183 : Nat.Prime 41183 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (349, 1)]) (.cons p2 (.cons p59 (.cons p349 .nil))) (by decide +kernel)
private theorem p336135647 : Nat.Prime 336135647 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (53, 1), (41183, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p53 (.cons p41183 .nil))))) (by decide +kernel)
private theorem row4582 : Covered 4582 4583 :=
  one (certified_pair (j:=4582) (d:=93) p336135461 p336135647 (by decide +kernel))
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p168141023 : Nat.Prime 168141023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (2417, 1), (4969, 1)]) (.cons p2 (.cons p7 (.cons p2417 (.cons p4969 .nil)))) (by decide +kernel)
private theorem p336282047 : Nat.Prime 336282047 :=
  certified_prime (a:=5) (f:=[(2, 1), (168141023, 1)]) (.cons p2 (.cons p168141023 .nil)) (by decide +kernel)
private theorem p79537 : Nat.Prime 79537 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p1657 .nil))) (by decide +kernel)
private theorem p336282437 : Nat.Prime 336282437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1), (79537, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p79537 .nil)))) (by decide +kernel)
private theorem row4583 : Covered 4583 4584 :=
  one (certified_pair (j:=4583) (d:=195) p336282047 p336282437 (by decide +kernel))
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p8010203 : Nat.Prime 8010203 :=
  certified_prime (a:=2) (f:=[(2, 1), (587, 1), (6823, 1)]) (.cons p2 (.cons p587 (.cons p6823 .nil))) (by decide +kernel)
private theorem p336428527 : Nat.Prime 336428527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (8010203, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8010203 .nil)))) (by decide +kernel)
private theorem p336429397 : Nat.Prime 336429397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (61, 1), (223, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p223 (.cons p229 .nil))))) (by decide +kernel)
private theorem row4584 : Covered 4584 4585 :=
  one (certified_pair (j:=4584) (d:=435) p336428527 p336429397 (by decide +kernel))
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p70003 : Nat.Prime 70003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3889, 1)]) (.cons p2 (.cons p3 (.cons p3889 .nil))) (by decide +kernel)
private theorem p280013 : Nat.Prime 280013 :=
  certified_prime (a:=2) (f:=[(2, 2), (70003, 1)]) (.cons p2 (.cons p70003 .nil)) (by decide +kernel)
private theorem p336575627 : Nat.Prime 336575627 :=
  certified_prime (a:=2) (f:=[(2, 1), (601, 1), (280013, 1)]) (.cons p2 (.cons p601 (.cons p280013 .nil))) (by decide +kernel)
private theorem p152989 : Nat.Prime 152989 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p61 .nil))))) (by decide +kernel)
private theorem p336575801 : Nat.Prime 336575801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (11, 1), (152989, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p152989 .nil)))) (by decide +kernel)
private theorem row4585 : Covered 4585 4586 :=
  one (certified_pair (j:=4585) (d:=87) p336575627 p336575801 (by decide +kernel))
private theorem p268091 : Nat.Prime 268091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (19, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p83 .nil))))) (by decide +kernel)
private theorem p336722297 : Nat.Prime 336722297 :=
  certified_prime (a:=3) (f:=[(2, 3), (157, 1), (268091, 1)]) (.cons p2 (.cons p157 (.cons p268091 .nil))) (by decide +kernel)
private theorem p336722699 : Nat.Prime 336722699 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (461, 1), (2161, 1)]) (.cons p2 (.cons p13 (.cons p461 (.cons p2161 .nil)))) (by decide +kernel)
private theorem row4586 : Covered 4586 4587 :=
  one (certified_pair (j:=4586) (d:=201) p336722297 p336722699 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p336869149 : Nat.Prime 336869149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (193, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p193 (.cons p1889 .nil)))))) (by decide +kernel)
private theorem p1701361 : Nat.Prime 1701361 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (17, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p139 .nil))))) (by decide +kernel)
private theorem p336869479 : Nat.Prime 336869479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (1701361, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1701361 .nil)))) (by decide +kernel)
private theorem row4587 : Covered 4587 4588 :=
  one (certified_pair (j:=4587) (d:=165) p336869149 p336869479 (by decide +kernel))
private theorem p77191 : Nat.Prime 77191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p83 .nil))))) (by decide +kernel)
private theorem p337015907 : Nat.Prime 337015907 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (59, 1), (77191, 1)]) (.cons p2 (.cons p37 (.cons p59 (.cons p77191 .nil)))) (by decide +kernel)
private theorem p957433 : Nat.Prime 957433 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p139 .nil))))) (by decide +kernel)
private theorem p337016417 : Nat.Prime 337016417 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (957433, 1)]) (.cons p2 (.cons p11 (.cons p957433 .nil))) (by decide +kernel)
private theorem row4588 : Covered 4588 4589 :=
  one (certified_pair (j:=4588) (d:=255) p337015907 p337016417 (by decide +kernel))
private theorem p14563 : Nat.Prime 14563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (809, 1)]) (.cons p2 (.cons p3 (.cons p809 .nil))) (by decide +kernel)
private theorem p337162577 : Nat.Prime 337162577 :=
  certified_prime (a:=3) (f:=[(2, 4), (1447, 1), (14563, 1)]) (.cons p2 (.cons p1447 (.cons p14563 .nil))) (by decide +kernel)
private theorem p10949 : Nat.Prime 10949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p337163507 : Nat.Prime 337163507 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (173, 1), (10949, 1)]) (.cons p2 (.cons p89 (.cons p173 (.cons p10949 .nil)))) (by decide +kernel)
private theorem row4589 : Covered 4589 4590 :=
  one (certified_pair (j:=4589) (d:=465) p337162577 p337163507 (by decide +kernel))
private theorem p201499 : Nat.Prime 201499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p71 .nil))))) (by decide +kernel)
private theorem p337309327 : Nat.Prime 337309327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (31, 1), (201499, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p201499 .nil)))) (by decide +kernel)
private theorem p54581 : Nat.Prime 54581 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (2729, 1)]) (.cons p2 (.cons p5 (.cons p2729 .nil))) (by decide +kernel)
private theorem p337310581 : Nat.Prime 337310581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (103, 1), (54581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p54581 .nil))))) (by decide +kernel)
private theorem row4590 : Covered 4590 4591 :=
  one (certified_pair (j:=4590) (d:=627) p337309327 p337310581 (by decide +kernel))
private theorem p32573 : Nat.Prime 32573 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (479, 1)]) (.cons p2 (.cons p17 (.cons p479 .nil))) (by decide +kernel)
private theorem p651461 : Nat.Prime 651461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (32573, 1)]) (.cons p2 (.cons p5 (.cons p32573 .nil))) (by decide +kernel)
private theorem p337456799 : Nat.Prime 337456799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (37, 1), (651461, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p651461 .nil)))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p84364249 : Nat.Prime 84364249 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (29, 1), (47, 1), (2579, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 (.cons p2579 .nil))))) (by decide +kernel)
private theorem p337456997 : Nat.Prime 337456997 :=
  certified_prime (a:=2) (f:=[(2, 2), (84364249, 1)]) (.cons p2 (.cons p84364249 .nil)) (by decide +kernel)
private theorem row4591 : Covered 4591 4592 :=
  one (certified_pair (j:=4591) (d:=99) p337456799 p337456997 (by decide +kernel))
private theorem p733921 : Nat.Prime 733921 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (5, 1), (11, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p139 .nil))))) (by decide +kernel)
private theorem p337603661 : Nat.Prime 337603661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (733921, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p733921 .nil)))) (by decide +kernel)
private theorem p76243 : Nat.Prime 76243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p131 .nil)))) (by decide +kernel)
private theorem p4117123 : Nat.Prime 4117123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (76243, 1)]) (.cons p2 (.cons p3 (.cons p76243 .nil))) (by decide +kernel)
private theorem p337604087 : Nat.Prime 337604087 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (4117123, 1)]) (.cons p2 (.cons p41 (.cons p4117123 .nil))) (by decide +kernel)
private theorem row4592 : Covered 4592 4593 :=
  one (certified_pair (j:=4592) (d:=213) p337603661 p337604087 (by decide +kernel))
private theorem p17183 : Nat.Prime 17183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p206197 : Nat.Prime 206197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17183, 1)]) (.cons p2 (.cons p3 (.cons p17183 .nil))) (by decide +kernel)
private theorem p337750687 : Nat.Prime 337750687 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (206197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p206197 .nil))))) (by decide +kernel)
private theorem p337751077 : Nat.Prime 337751077 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (13, 1), (31, 1), (211, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p211 (.cons p331 .nil)))))) (by decide +kernel)
private theorem row4593 : Covered 4593 4594 :=
  one (certified_pair (j:=4593) (d:=195) p337750687 p337751077 (by decide +kernel))
private theorem p150847 : Nat.Prime 150847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p811 .nil)))) (by decide +kernel)
private theorem p603389 : Nat.Prime 603389 :=
  certified_prime (a:=2) (f:=[(2, 2), (150847, 1)]) (.cons p2 (.cons p150847 .nil)) (by decide +kernel)
private theorem p337897841 : Nat.Prime 337897841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (603389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p603389 .nil)))) (by decide +kernel)
private theorem p245209 : Nat.Prime 245209 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (17, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p601 .nil)))) (by decide +kernel)
private theorem p337898003 : Nat.Prime 337898003 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (53, 1), (245209, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p245209 .nil)))) (by decide +kernel)
private theorem row4594 : Covered 4594 4595 :=
  one (certified_pair (j:=4594) (d:=81) p337897841 p337898003 (by decide +kernel))
private theorem p30449 : Nat.Prime 30449 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (173, 1)]) (.cons p2 (.cons p11 (.cons p173 .nil))) (by decide +kernel)
private theorem p338044799 : Nat.Prime 338044799 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (61, 1), (30449, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p61 (.cons p30449 .nil))))) (by decide +kernel)
private theorem p338045189 : Nat.Prime 338045189 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (43, 1), (73, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p43 (.cons p73 (.cons p109 .nil)))))) (by decide +kernel)
private theorem row4595 : Covered 4595 4596 :=
  one (certified_pair (j:=4595) (d:=195) p338044799 p338045189 (by decide +kernel))
private theorem p2879 : Nat.Prime 2879 :=
  certified_prime (a:=7) (f:=[(2, 1), (1439, 1)]) (.cons p2 (.cons p1439 .nil)) (by decide +kernel)
private theorem p224563 : Nat.Prime 224563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (2879, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2879 .nil)))) (by decide +kernel)
private theorem p338191879 : Nat.Prime 338191879 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (251, 1), (224563, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p224563 .nil)))) (by decide +kernel)
private theorem p338192317 : Nat.Prime 338192317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (11, 1), (29, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p601 .nil)))))) (by decide +kernel)
private theorem row4596 : Covered 4596 4597 :=
  one (certified_pair (j:=4596) (d:=219) p338191879 p338192317 (by decide +kernel))
private theorem p2317391 : Nat.Prime 2317391 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (29, 1), (61, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p61 (.cons p131 .nil))))) (by decide +kernel)
private theorem p338339087 : Nat.Prime 338339087 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (2317391, 1)]) (.cons p2 (.cons p73 (.cons p2317391 .nil))) (by decide +kernel)
private theorem p412609 : Nat.Prime 412609 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (7, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p307 .nil)))) (by decide +kernel)
private theorem p338339381 : Nat.Prime 338339381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (412609, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p412609 .nil)))) (by decide +kernel)
private theorem row4597 : Covered 4597 4598 :=
  one (certified_pair (j:=4597) (d:=147) p338339087 p338339381 (by decide +kernel))
private theorem p230891 : Nat.Prime 230891 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (2099, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p338486207 : Nat.Prime 338486207 :=
  certified_prime (a:=5) (f:=[(2, 1), (733, 1), (230891, 1)]) (.cons p2 (.cons p733 (.cons p230891 .nil))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p33487 : Nat.Prime 33487 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5581, 1)]) (.cons p2 (.cons p3 (.cons p5581 .nil))) (by decide +kernel)
private theorem p338486597 : Nat.Prime 338486597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 2), (33487, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p33487 .nil)))) (by decide +kernel)
private theorem row4598 : Covered 4598 4599 :=
  one (certified_pair (j:=4598) (d:=195) p338486207 p338486597 (by decide +kernel))
private theorem p11927 : Nat.Prime 11927 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (89, 1)]) (.cons p2 (.cons p67 (.cons p89 .nil))) (by decide +kernel)
private theorem p166979 : Nat.Prime 166979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11927, 1)]) (.cons p2 (.cons p7 (.cons p11927 .nil))) (by decide +kernel)
private theorem p338633413 : Nat.Prime 338633413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (166979, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p166979 .nil)))) (by decide +kernel)
private theorem p338633791 : Nat.Prime 338633791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (71, 1), (97, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p71 (.cons p97 (.cons p149 .nil))))))) (by decide +kernel)
private theorem row4599 : Covered 4599 4600 :=
  one (certified_pair (j:=4599) (d:=189) p338633413 p338633791 (by decide +kernel))
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p338780801 : Nat.Prime 338780801 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 2), (23, 1), (4603, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p4603 .nil)))) (by decide +kernel)
private theorem p1677133 : Nat.Prime 1677133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (53, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p293 .nil)))) (by decide +kernel)
private theorem p338780867 : Nat.Prime 338780867 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (1677133, 1)]) (.cons p2 (.cons p101 (.cons p1677133 .nil))) (by decide +kernel)
private theorem row4600 : Covered 4600 4601 :=
  one (certified_pair (j:=4600) (d:=33) p338780801 p338780867 (by decide +kernel))
private theorem p338927873 : Nat.Prime 338927873 :=
  certified_prime (a:=3) (f:=[(2, 8), (29, 1), (71, 1), (643, 1)]) (.cons p2 (.cons p29 (.cons p71 (.cons p643 .nil)))) (by decide +kernel)
private theorem p338928323 : Nat.Prime 338928323 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (43, 1), (53, 2), (61, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p53 (.cons p61 .nil))))) (by decide +kernel)
private theorem row4601 : Covered 4601 4602 :=
  one (certified_pair (j:=4601) (d:=225) p338927873 p338928323 (by decide +kernel))
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p339075127 : Nat.Prime 339075127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 1), (71, 1), (6803, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 (.cons p6803 .nil))))) (by decide +kernel)
private theorem p339075661 : Nat.Prime 339075661 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (23, 1), (3191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p3191 .nil))))))) (by decide +kernel)
private theorem row4602 : Covered 4602 4603 :=
  one (certified_pair (j:=4602) (d:=267) p339075127 p339075661 (by decide +kernel))
private theorem p34127 : Nat.Prime 34127 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (151, 1)]) (.cons p2 (.cons p113 (.cons p151 .nil))) (by decide +kernel)
private theorem p169611191 : Nat.Prime 169611191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (71, 1), (34127, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p34127 .nil))))) (by decide +kernel)
private theorem p339222383 : Nat.Prime 339222383 :=
  certified_prime (a:=5) (f:=[(2, 1), (169611191, 1)]) (.cons p2 (.cons p169611191 .nil)) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p1541923 : Nat.Prime 1541923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (79, 1), (3253, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p3253 .nil)))) (by decide +kernel)
private theorem p339223061 : Nat.Prime 339223061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (1541923, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1541923 .nil)))) (by decide +kernel)
private theorem row4603 : Covered 4603 4604 :=
  one (certified_pair (j:=4603) (d:=339) p339222383 p339223061 (by decide +kernel))
private theorem p182261 : Nat.Prime 182261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p701 .nil)))) (by decide +kernel)
private theorem p339369983 : Nat.Prime 339369983 :=
  certified_prime (a:=10) (f:=[(2, 1), (7, 2), (19, 1), (182261, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p182261 .nil)))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p339370181 : Nat.Prime 339370181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (293, 1), (1997, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p293 (.cons p1997 .nil))))) (by decide +kernel)
private theorem row4604 : Covered 4604 4605 :=
  one (certified_pair (j:=4604) (d:=99) p339369983 p339370181 (by decide +kernel))
private theorem p252617 : Nat.Prime 252617 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (13, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p347 .nil)))) (by decide +kernel)
private theorem p339517249 : Nat.Prime 339517249 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (7, 1), (252617, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p252617 .nil)))) (by decide +kernel)
private theorem p117643 : Nat.Prime 117643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2801, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2801 .nil)))) (by decide +kernel)
private theorem p339517699 : Nat.Prime 339517699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (37, 1), (117643, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p117643 .nil))))) (by decide +kernel)
private theorem row4605 : Covered 4605 4606 :=
  one (certified_pair (j:=4605) (d:=225) p339517249 p339517699 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p339664187 : Nat.Prime 339664187 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (307, 1), (2437, 1)]) (.cons p2 (.cons p227 (.cons p307 (.cons p2437 .nil)))) (by decide +kernel)
private theorem p48413 : Nat.Prime 48413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p339665609 : Nat.Prime 339665609 :=
  certified_prime (a:=3) (f:=[(2, 3), (877, 1), (48413, 1)]) (.cons p2 (.cons p877 (.cons p48413 .nil))) (by decide +kernel)
private theorem row4606 : Covered 4606 4607 :=
  one (certified_pair (j:=4606) (d:=711) p339664187 p339665609 (by decide +kernel))
private theorem p102107 : Nat.Prime 102107 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2687, 1)]) (.cons p2 (.cons p19 (.cons p2687 .nil))) (by decide +kernel)
private theorem p10619129 : Nat.Prime 10619129 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (102107, 1)]) (.cons p2 (.cons p13 (.cons p102107 .nil))) (by decide +kernel)
private theorem p339812129 : Nat.Prime 339812129 :=
  certified_prime (a:=3) (f:=[(2, 5), (10619129, 1)]) (.cons p2 (.cons p10619129 .nil)) (by decide +kernel)
private theorem p198953 : Nat.Prime 198953 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (1913, 1)]) (.cons p2 (.cons p13 (.cons p1913 .nil))) (by decide +kernel)
private theorem p397907 : Nat.Prime 397907 :=
  certified_prime (a:=2) (f:=[(2, 1), (198953, 1)]) (.cons p2 (.cons p198953 .nil)) (by decide +kernel)
private theorem p339812579 : Nat.Prime 339812579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (61, 1), (397907, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p397907 .nil)))) (by decide +kernel)
private theorem row4607 : Covered 4607 4608 :=
  one (certified_pair (j:=4607) (d:=225) p339812129 p339812579 (by decide +kernel))

theorem block4096 : Covered 4096 4608 :=
  (join (join (join (join (join (join (join (join (join row4096 row4097) (join row4098 row4099)) (join (join row4100 row4101) (join row4102 row4103))) (join (join (join row4104 row4105) (join row4106 row4107)) (join (join row4108 row4109) (join row4110 row4111)))) (join (join (join (join row4112 row4113) (join row4114 row4115)) (join (join row4116 row4117) (join row4118 row4119))) (join (join (join row4120 row4121) (join row4122 row4123)) (join (join row4124 row4125) (join row4126 row4127))))) (join (join (join (join (join row4128 row4129) (join row4130 row4131)) (join (join row4132 row4133) (join row4134 row4135))) (join (join (join row4136 row4137) (join row4138 row4139)) (join (join row4140 row4141) (join row4142 row4143)))) (join (join (join (join row4144 row4145) (join row4146 row4147)) (join (join row4148 row4149) (join row4150 row4151))) (join (join (join row4152 row4153) (join row4154 row4155)) (join (join row4156 row4157) (join row4158 row4159)))))) (join (join (join (join (join (join row4160 row4161) (join row4162 row4163)) (join (join row4164 row4165) (join row4166 row4167))) (join (join (join row4168 row4169) (join row4170 row4171)) (join (join row4172 row4173) (join row4174 row4175)))) (join (join (join (join row4176 row4177) (join row4178 row4179)) (join (join row4180 row4181) (join row4182 row4183))) (join (join (join row4184 row4185) (join row4186 row4187)) (join (join row4188 row4189) (join row4190 row4191))))) (join (join (join (join (join row4192 row4193) (join row4194 row4195)) (join (join row4196 row4197) (join row4198 row4199))) (join (join (join row4200 row4201) (join row4202 row4203)) (join (join row4204 row4205) (join row4206 row4207)))) (join (join (join (join row4208 row4209) (join row4210 row4211)) (join (join row4212 row4213) (join row4214 row4215))) (join (join (join row4216 row4217) (join row4218 row4219)) (join (join row4220 row4221) (join row4222 row4223))))))) (join (join (join (join (join (join (join row4224 row4225) (join row4226 row4227)) (join (join row4228 row4229) (join row4230 row4231))) (join (join (join row4232 row4233) (join row4234 row4235)) (join (join row4236 row4237) (join row4238 row4239)))) (join (join (join (join row4240 row4241) (join row4242 row4243)) (join (join row4244 row4245) (join row4246 row4247))) (join (join (join row4248 row4249) (join row4250 row4251)) (join (join row4252 row4253) (join row4254 row4255))))) (join (join (join (join (join row4256 row4257) (join row4258 row4259)) (join (join row4260 row4261) (join row4262 row4263))) (join (join (join row4264 row4265) (join row4266 row4267)) (join (join row4268 row4269) (join row4270 row4271)))) (join (join (join (join row4272 row4273) (join row4274 row4275)) (join (join row4276 row4277) (join row4278 row4279))) (join (join (join row4280 row4281) (join row4282 row4283)) (join (join row4284 row4285) (join row4286 row4287)))))) (join (join (join (join (join (join row4288 row4289) (join row4290 row4291)) (join (join row4292 row4293) (join row4294 row4295))) (join (join (join row4296 row4297) (join row4298 row4299)) (join (join row4300 row4301) (join row4302 row4303)))) (join (join (join (join row4304 row4305) (join row4306 row4307)) (join (join row4308 row4309) (join row4310 row4311))) (join (join (join row4312 row4313) (join row4314 row4315)) (join (join row4316 row4317) (join row4318 row4319))))) (join (join (join (join (join row4320 row4321) (join row4322 row4323)) (join (join row4324 row4325) (join row4326 row4327))) (join (join (join row4328 row4329) (join row4330 row4331)) (join (join row4332 row4333) (join row4334 row4335)))) (join (join (join (join row4336 row4337) (join row4338 row4339)) (join (join row4340 row4341) (join row4342 row4343))) (join (join (join row4344 row4345) (join row4346 row4347)) (join (join row4348 row4349) (join row4350 row4351)))))))) (join (join (join (join (join (join (join (join row4352 row4353) (join row4354 row4355)) (join (join row4356 row4357) (join row4358 row4359))) (join (join (join row4360 row4361) (join row4362 row4363)) (join (join row4364 row4365) (join row4366 row4367)))) (join (join (join (join row4368 row4369) (join row4370 row4371)) (join (join row4372 row4373) (join row4374 row4375))) (join (join (join row4376 row4377) (join row4378 row4379)) (join (join row4380 row4381) (join row4382 row4383))))) (join (join (join (join (join row4384 row4385) (join row4386 row4387)) (join (join row4388 row4389) (join row4390 row4391))) (join (join (join row4392 row4393) (join row4394 row4395)) (join (join row4396 row4397) (join row4398 row4399)))) (join (join (join (join row4400 row4401) (join row4402 row4403)) (join (join row4404 row4405) (join row4406 row4407))) (join (join (join row4408 row4409) (join row4410 row4411)) (join (join row4412 row4413) (join row4414 row4415)))))) (join (join (join (join (join (join row4416 row4417) (join row4418 row4419)) (join (join row4420 row4421) (join row4422 row4423))) (join (join (join row4424 row4425) (join row4426 row4427)) (join (join row4428 row4429) (join row4430 row4431)))) (join (join (join (join row4432 row4433) (join row4434 row4435)) (join (join row4436 row4437) (join row4438 row4439))) (join (join (join row4440 row4441) (join row4442 row4443)) (join (join row4444 row4445) (join row4446 row4447))))) (join (join (join (join (join row4448 row4449) (join row4450 row4451)) (join (join row4452 row4453) (join row4454 row4455))) (join (join (join row4456 row4457) (join row4458 row4459)) (join (join row4460 row4461) (join row4462 row4463)))) (join (join (join (join row4464 row4465) (join row4466 row4467)) (join (join row4468 row4469) (join row4470 row4471))) (join (join (join row4472 row4473) (join row4474 row4475)) (join (join row4476 row4477) (join row4478 row4479))))))) (join (join (join (join (join (join (join row4480 row4481) (join row4482 row4483)) (join (join row4484 row4485) (join row4486 row4487))) (join (join (join row4488 row4489) (join row4490 row4491)) (join (join row4492 row4493) (join row4494 row4495)))) (join (join (join (join row4496 row4497) (join row4498 row4499)) (join (join row4500 row4501) (join row4502 row4503))) (join (join (join row4504 row4505) (join row4506 row4507)) (join (join row4508 row4509) (join row4510 row4511))))) (join (join (join (join (join row4512 row4513) (join row4514 row4515)) (join (join row4516 row4517) (join row4518 row4519))) (join (join (join row4520 row4521) (join row4522 row4523)) (join (join row4524 row4525) (join row4526 row4527)))) (join (join (join (join row4528 row4529) (join row4530 row4531)) (join (join row4532 row4533) (join row4534 row4535))) (join (join (join row4536 row4537) (join row4538 row4539)) (join (join row4540 row4541) (join row4542 row4543)))))) (join (join (join (join (join (join row4544 row4545) (join row4546 row4547)) (join (join row4548 row4549) (join row4550 row4551))) (join (join (join row4552 row4553) (join row4554 row4555)) (join (join row4556 row4557) (join row4558 row4559)))) (join (join (join (join row4560 row4561) (join row4562 row4563)) (join (join row4564 row4565) (join row4566 row4567))) (join (join (join row4568 row4569) (join row4570 row4571)) (join (join row4572 row4573) (join row4574 row4575))))) (join (join (join (join (join row4576 row4577) (join row4578 row4579)) (join (join row4580 row4581) (join row4582 row4583))) (join (join (join row4584 row4585) (join row4586 row4587)) (join (join row4588 row4589) (join row4590 row4591)))) (join (join (join (join row4592 row4593) (join row4594 row4595)) (join (join row4596 row4597) (join row4598 row4599))) (join (join (join row4600 row4601) (join row4602 row4603)) (join (join row4604 row4605) (join row4606 row4607)))))))))

end Erdos470PrimePairs.Finite
