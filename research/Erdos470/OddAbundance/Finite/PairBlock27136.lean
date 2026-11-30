module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p4782103 : Nat.Prime 4782103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (37, 1), (1657, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p1657 .nil))))) (by decide +kernel)
private theorem p11783101793 : Nat.Prime 11783101793 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (4782103, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p4782103 .nil)))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p7727 : Nat.Prime 7727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3863, 1)]) (.cons p2 (.cons p3863 .nil)) (by decide +kernel)
private theorem p11783103203 : Nat.Prime 11783103203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (89, 1), (659, 1), (7727, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p659 (.cons p7727 .nil))))) (by decide +kernel)
private theorem row27136 : Covered 27136 27137 :=
  one (certified_pair (j:=27136) (d:=705) p11783101793 p11783103203 (by decide +kernel))
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p247781 : Nat.Prime 247781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p953 .nil)))) (by decide +kernel)
private theorem p11783968799 : Nat.Prime 11783968799 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (43, 1), (79, 1), (247781, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p79 (.cons p247781 .nil))))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p255973 : Nat.Prime 255973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (83, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p257 .nil)))) (by decide +kernel)
private theorem p11783973029 : Nat.Prime 11783973029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (677, 1), (255973, 1)]) (.cons p2 (.cons p17 (.cons p677 (.cons p255973 .nil)))) (by decide +kernel)
private theorem row27137 : Covered 27137 27138 :=
  one (certified_pair (j:=27137) (d:=2115) p11783968799 p11783973029 (by decide +kernel))
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p392827969 : Nat.Prime 392827969 :=
  certified_prime (a:=22) (f:=[(2, 6), (3, 5), (13, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p67 .nil))))) (by decide +kernel)
private theorem p11784839071 : Nat.Prime 11784839071 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (392827969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p392827969 .nil)))) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p17383 : Nat.Prime 17383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (2897, 1)]) (.cons p2 (.cons p3 (.cons p2897 .nil))) (by decide +kernel)
private theorem p327356657 : Nat.Prime 327356657 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (107, 1), (17383, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p17383 .nil)))) (by decide +kernel)
private theorem p11784839653 : Nat.Prime 11784839653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (327356657, 1)]) (.cons p2 (.cons p3 (.cons p327356657 .nil))) (by decide +kernel)
private theorem row27138 : Covered 27138 27139 :=
  one (certified_pair (j:=27138) (d:=291) p11784839071 p11784839653 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12113 : Nat.Prime 12113 :=
  certified_prime (a:=3) (f:=[(2, 4), (757, 1)]) (.cons p2 (.cons p757 .nil)) (by decide +kernel)
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p48649 : Nat.Prime 48649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p2027 .nil))) (by decide +kernel)
private theorem p11785706741 : Nat.Prime 11785706741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (12113, 1), (48649, 1)]) (.cons p2 (.cons p5 (.cons p12113 (.cons p48649 .nil)))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p24091 : Nat.Prime 24091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 .nil))))) (by decide +kernel)
private theorem p1879099 : Nat.Prime 1879099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (24091, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p24091 .nil)))) (by decide +kernel)
private theorem p841836353 : Nat.Prime 841836353 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (1879099, 1)]) (.cons p2 (.cons p7 (.cons p1879099 .nil))) (by decide +kernel)
private theorem p11785708943 : Nat.Prime 11785708943 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (841836353, 1)]) (.cons p2 (.cons p7 (.cons p841836353 .nil))) (by decide +kernel)
private theorem row27139 : Covered 27139 27140 :=
  one (certified_pair (j:=27139) (d:=1101) p11785706741 p11785708943 (by decide +kernel))
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p10771 : Nat.Prime 10771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 .nil)))) (by decide +kernel)
private theorem p1473322007 : Nat.Prime 1473322007 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (5261, 1), (10771, 1)]) (.cons p2 (.cons p13 (.cons p5261 (.cons p10771 .nil)))) (by decide +kernel)
private theorem p11786576057 : Nat.Prime 11786576057 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1473322007, 1)]) (.cons p2 (.cons p1473322007 .nil)) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p53551 : Nat.Prime 53551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p7604243 : Nat.Prime 7604243 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (53551, 1)]) (.cons p2 (.cons p71 (.cons p53551 .nil))) (by decide +kernel)
private theorem p11786576651 : Nat.Prime 11786576651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (31, 1), (7604243, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p7604243 .nil)))) (by decide +kernel)
private theorem row27140 : Covered 27140 27141 :=
  one (certified_pair (j:=27140) (d:=297) p11786576057 p11786576651 (by decide +kernel))
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4188857 : Nat.Prime 4188857 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (131, 1), (571, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p571 .nil)))) (by decide +kernel)
private theorem p11787443599 : Nat.Prime 11787443599 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (4188857, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p4188857 .nil))))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p11787446197 : Nat.Prime 11787446197 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 2), (17, 1), (3049, 1), (6317, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p3049 (.cons p6317 .nil))))) (by decide +kernel)
private theorem row27141 : Covered 27141 27142 :=
  one (certified_pair (j:=27141) (d:=1299) p11787443599 p11787446197 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p923849 : Nat.Prime 923849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (6793, 1)]) (.cons p2 (.cons p17 (.cons p6793 .nil))) (by decide +kernel)
private theorem p101623391 : Nat.Prime 101623391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (923849, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p923849 .nil)))) (by decide +kernel)
private theorem p11788313357 : Nat.Prime 11788313357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29, 1), (101623391, 1)]) (.cons p2 (.cons p29 (.cons p101623391 .nil))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p10859 : Nat.Prime 10859 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p61 (.cons p89 .nil))) (by decide +kernel)
private theorem p31860307 : Nat.Prime 31860307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (163, 1), (10859, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p10859 .nil)))) (by decide +kernel)
private theorem p11788313591 : Nat.Prime 11788313591 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (31860307, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p31860307 .nil)))) (by decide +kernel)
private theorem row27142 : Covered 27142 27143 :=
  one (certified_pair (j:=27142) (d:=117) p11788313357 p11788313591 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p11789182037 : Nat.Prime 11789182037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (23, 1), (131, 1), (347, 1), (2819, 1)]) (.cons p2 (.cons p23 (.cons p131 (.cons p347 (.cons p2819 .nil))))) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p11941 : Nat.Prime 11941 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p493643 : Nat.Prime 493643 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (4657, 1)]) (.cons p2 (.cons p53 (.cons p4657 .nil))) (by decide +kernel)
private theorem p11789182127 : Nat.Prime 11789182127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11941, 1), (493643, 1)]) (.cons p2 (.cons p11941 (.cons p493643 .nil))) (by decide +kernel)
private theorem row27143 : Covered 27143 27144 :=
  one (certified_pair (j:=27143) (d:=45) p11789182037 p11789182127 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p619681 : Nat.Prime 619681 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p11790050707 : Nat.Prime 11790050707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (151, 1), (619681, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 (.cons p619681 .nil))))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p11790050737 : Nat.Prime 11790050737 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (103, 1), (1051, 1), (2269, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p1051 (.cons p2269 .nil))))) (by decide +kernel)
private theorem row27144 : Covered 27144 27145 :=
  one (certified_pair (j:=27144) (d:=15) p11790050707 p11790050737 (by decide +kernel))
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p11790919229 : Nat.Prime 11790919229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (3643, 1), (4327, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p3643 (.cons p4327 .nil))))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p109579 : Nat.Prime 109579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2609, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2609 .nil)))) (by decide +kernel)
private theorem p11790919559 : Nat.Prime 11790919559 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (67, 1), (73, 1), (109579, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p73 (.cons p109579 .nil))))) (by decide +kernel)
private theorem row27145 : Covered 27145 27146 :=
  one (certified_pair (j:=27145) (d:=165) p11790919229 p11790919559 (by decide +kernel))
private theorem p5264191 : Nat.Prime 5264191 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 4), (5, 1), (67, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p97 .nil))))) (by decide +kernel)
private theorem p210567641 : Nat.Prime 210567641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (5264191, 1)]) (.cons p2 (.cons p5 (.cons p5264191 .nil))) (by decide +kernel)
private theorem p11791787897 : Nat.Prime 11791787897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (210567641, 1)]) (.cons p2 (.cons p7 (.cons p210567641 .nil))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p109583 : Nat.Prime 109583 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (293, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p293 .nil)))) (by decide +kernel)
private theorem p11791788299 : Nat.Prime 11791788299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (173, 1), (311, 1), (109583, 1)]) (.cons p2 (.cons p173 (.cons p311 (.cons p109583 .nil)))) (by decide +kernel)
private theorem row27146 : Covered 27146 27147 :=
  one (certified_pair (j:=27146) (d:=201) p11791787897 p11791788299 (by decide +kernel))
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p218382529 : Nat.Prime 218382529 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (7, 1), (13, 1), (29, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 (.cons p431 .nil)))))) (by decide +kernel)
private theorem p11792656567 : Nat.Prime 11792656567 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (218382529, 1)]) (.cons p2 (.cons p3 (.cons p218382529 .nil))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p12479 : Nat.Prime 12479 :=
  certified_prime (a:=23) (f:=[(2, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p17 (.cons p367 .nil))) (by decide +kernel)
private theorem p5615551 : Nat.Prime 5615551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (12479, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12479 .nil)))) (by decide +kernel)
private theorem p11792657101 : Nat.Prime 11792657101 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (5615551, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5615551 .nil))))) (by decide +kernel)
private theorem row27147 : Covered 27147 27148 :=
  one (certified_pair (j:=27147) (d:=267) p11792656567 p11792657101 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1530037 : Nat.Prime 1530037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (31, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p457 .nil)))) (by decide +kernel)
private theorem p11793525197 : Nat.Prime 11793525197 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (47, 1), (1530037, 1)]) (.cons p2 (.cons p41 (.cons p47 (.cons p1530037 .nil)))) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p670849 : Nat.Prime 670849 :=
  certified_prime (a:=29) (f:=[(2, 7), (3, 1), (1747, 1)]) (.cons p2 (.cons p3 (.cons p1747 .nil))) (by decide +kernel)
private theorem p20125471 : Nat.Prime 20125471 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (670849, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p670849 .nil)))) (by decide +kernel)
private theorem p11793526007 : Nat.Prime 11793526007 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (293, 1), (20125471, 1)]) (.cons p2 (.cons p293 (.cons p20125471 .nil))) (by decide +kernel)
private theorem row27148 : Covered 27148 27149 :=
  one (certified_pair (j:=27148) (d:=405) p11793525197 p11793526007 (by decide +kernel))
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p451201 : Nat.Prime 451201 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p11794394141 : Nat.Prime 11794394141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (1307, 1), (451201, 1)]) (.cons p2 (.cons p5 (.cons p1307 (.cons p451201 .nil)))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p28817 : Nat.Prime 28817 :=
  certified_prime (a:=3) (f:=[(2, 4), (1801, 1)]) (.cons p2 (.cons p1801 .nil)) (by decide +kernel)
private theorem p11794394663 : Nat.Prime 11794394663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (113, 1), (1811, 1), (28817, 1)]) (.cons p2 (.cons p113 (.cons p1811 (.cons p28817 .nil)))) (by decide +kernel)
private theorem row27149 : Covered 27149 27150 :=
  one (certified_pair (j:=27149) (d:=261) p11794394141 p11794394663 (by decide +kernel))
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p379147 : Nat.Prime 379147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p11795263171 : Nat.Prime 11795263171 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (61, 1), (379147, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p61 (.cons p379147 .nil)))))) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p61433663 : Nat.Prime 61433663 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (197, 1), (3803, 1)]) (.cons p2 (.cons p41 (.cons p197 (.cons p3803 .nil)))) (by decide +kernel)
private theorem p11795263297 : Nat.Prime 11795263297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (61433663, 1)]) (.cons p2 (.cons p3 (.cons p61433663 .nil))) (by decide +kernel)
private theorem row27150 : Covered 27150 27151 :=
  one (certified_pair (j:=27150) (d:=63) p11795263171 p11795263297 (by decide +kernel))
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p12157 : Nat.Prime 12157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p80795423 : Nat.Prime 80795423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3323, 1), (12157, 1)]) (.cons p2 (.cons p3323 (.cons p12157 .nil))) (by decide +kernel)
private theorem p11796131759 : Nat.Prime 11796131759 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (73, 1), (80795423, 1)]) (.cons p2 (.cons p73 (.cons p80795423 .nil))) (by decide +kernel)
private theorem p8693 : Nat.Prime 8693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1)]) (.cons p2 (.cons p41 (.cons p53 .nil))) (by decide +kernel)
private theorem p173861 : Nat.Prime 173861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (8693, 1)]) (.cons p2 (.cons p5 (.cons p8693 .nil))) (by decide +kernel)
private theorem p1043167 : Nat.Prime 1043167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (173861, 1)]) (.cons p2 (.cons p3 (.cons p173861 .nil))) (by decide +kernel)
private theorem p11796132437 : Nat.Prime 11796132437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (257, 1), (1043167, 1)]) (.cons p2 (.cons p11 (.cons p257 (.cons p1043167 .nil)))) (by decide +kernel)
private theorem row27151 : Covered 27151 27152 :=
  one (certified_pair (j:=27151) (d:=339) p11796131759 p11796132437 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p346970599 : Nat.Prime 346970599 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (13, 1), (743, 1), (5987, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p743 (.cons p5987 .nil))))) (by decide +kernel)
private theorem p11797000367 : Nat.Prime 11797000367 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (17, 1), (346970599, 1)]) (.cons p2 (.cons p17 (.cons p346970599 .nil))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p112331 : Nat.Prime 112331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p239 .nil)))) (by decide +kernel)
private theorem p11797001621 : Nat.Prime 11797001621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (89, 1), (112331, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p89 (.cons p112331 .nil))))) (by decide +kernel)
private theorem row27152 : Covered 27152 27153 :=
  one (certified_pair (j:=27152) (d:=627) p11797000367 p11797001621 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p49157791 : Nat.Prime 49157791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (181, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p181 (.cons p823 .nil)))))) (by decide +kernel)
private theorem p11797869841 : Nat.Prime 11797869841 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (49157791, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p49157791 .nil)))) (by decide +kernel)
private theorem p39883 : Nat.Prime 39883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1966311667 : Nat.Prime 1966311667 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (11, 1), (83, 1), (39883, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p39883 .nil))))) (by decide +kernel)
private theorem p11797870003 : Nat.Prime 11797870003 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1966311667, 1)]) (.cons p2 (.cons p3 (.cons p1966311667 .nil))) (by decide +kernel)
private theorem row27153 : Covered 27153 27154 :=
  one (certified_pair (j:=27153) (d:=81) p11797869841 p11797870003 (by decide +kernel))
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p162293 : Nat.Prime 162293 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (3121, 1)]) (.cons p2 (.cons p13 (.cons p3121 .nil))) (by decide +kernel)
private theorem p324587 : Nat.Prime 324587 :=
  certified_prime (a:=2) (f:=[(2, 1), (162293, 1)]) (.cons p2 (.cons p162293 .nil)) (by decide +kernel)
private theorem p11798737451 : Nat.Prime 11798737451 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (727, 1), (324587, 1)]) (.cons p2 (.cons p5 (.cons p727 (.cons p324587 .nil)))) (by decide +kernel)
private theorem p9677 : Nat.Prime 9677 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (59, 1)]) (.cons p2 (.cons p41 (.cons p59 .nil))) (by decide +kernel)
private theorem p8467 : Nat.Prime 8467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p152407 : Nat.Prime 152407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (8467, 1)]) (.cons p2 (.cons p3 (.cons p8467 .nil))) (by decide +kernel)
private theorem p11798740313 : Nat.Prime 11798740313 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (9677, 1), (152407, 1)]) (.cons p2 (.cons p9677 (.cons p152407 .nil))) (by decide +kernel)
private theorem row27154 : Covered 27154 27155 :=
  one (certified_pair (j:=27154) (d:=1431) p11798737451 p11798740313 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p469879 : Nat.Prime 469879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1103 .nil)))) (by decide +kernel)
private theorem p1879517 : Nat.Prime 1879517 :=
  certified_prime (a:=2) (f:=[(2, 2), (469879, 1)]) (.cons p2 (.cons p469879 .nil)) (by decide +kernel)
private theorem p11799607727 : Nat.Prime 11799607727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (43, 1), (73, 1), (1879517, 1)]) (.cons p2 (.cons p43 (.cons p73 (.cons p1879517 .nil)))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p522569 : Nat.Prime 522569 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (787, 1)]) (.cons p2 (.cons p83 (.cons p787 .nil))) (by decide +kernel)
private theorem p11799608021 : Nat.Prime 11799608021 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (1129, 1), (522569, 1)]) (.cons p2 (.cons p5 (.cons p1129 (.cons p522569 .nil)))) (by decide +kernel)
private theorem row27155 : Covered 27155 27156 :=
  one (certified_pair (j:=27155) (d:=147) p11799607727 p11799608021 (by decide +kernel))
private theorem p755569 : Nat.Prime 755569 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p11800476643 : Nat.Prime 11800476643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (137, 1), (755569, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 (.cons p755569 .nil))))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p8443 : Nat.Prime 8443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p11800477153 : Nat.Prime 11800477153 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 5), (3, 2), (23, 1), (211, 1), (8443, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p211 (.cons p8443 .nil))))) (by decide +kernel)
private theorem row27156 : Covered 27156 27157 :=
  one (certified_pair (j:=27156) (d:=255) p11800476643 p11800477153 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p119689 : Nat.Prime 119689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (4987, 1)]) (.cons p2 (.cons p3 (.cons p4987 .nil))) (by decide +kernel)
private theorem p1196891 : Nat.Prime 1196891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (119689, 1)]) (.cons p2 (.cons p5 (.cons p119689 .nil))) (by decide +kernel)
private theorem p11801345261 : Nat.Prime 11801345261 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (29, 1), (1196891, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 (.cons p1196891 .nil))))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p137224961 : Nat.Prime 137224961 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (47, 1), (2281, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p2281 .nil)))) (by decide +kernel)
private theorem p11801346647 : Nat.Prime 11801346647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (43, 1), (137224961, 1)]) (.cons p2 (.cons p43 (.cons p137224961 .nil))) (by decide +kernel)
private theorem row27157 : Covered 27157 27158 :=
  one (certified_pair (j:=27157) (d:=693) p11801345261 p11801346647 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1021483 : Nat.Prime 1021483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p67 .nil))))) (by decide +kernel)
private theorem p11802214583 : Nat.Prime 11802214583 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (53, 1), (109, 1), (1021483, 1)]) (.cons p2 (.cons p53 (.cons p109 (.cons p1021483 .nil)))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p158419 : Nat.Prime 158419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p677 .nil)))) (by decide +kernel)
private theorem p11802215501 : Nat.Prime 11802215501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 3), (149, 1), (158419, 1)]) (.cons p2 (.cons p5 (.cons p149 (.cons p158419 .nil)))) (by decide +kernel)
private theorem row27158 : Covered 27158 27159 :=
  one (certified_pair (j:=27158) (d:=459) p11802214583 p11802215501 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p11803083931 : Nat.Prime 11803083931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (59, 1), (397, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p59 (.cons p397 (.cons p509 .nil))))))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p19447 : Nat.Prime 19447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p11803084393 : Nat.Prime 11803084393 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 3), (19, 1), (19447, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p19447 .nil))))) (by decide +kernel)
private theorem row27159 : Covered 27159 27160 :=
  one (certified_pair (j:=27159) (d:=231) p11803083931 p11803084393 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p185131 : Nat.Prime 185131 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p11803952561 : Nat.Prime 11803952561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (797, 1), (185131, 1)]) (.cons p2 (.cons p5 (.cons p797 (.cons p185131 .nil)))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p26729 : Nat.Prime 26729 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (257, 1)]) (.cons p2 (.cons p13 (.cons p257 .nil))) (by decide +kernel)
private theorem p5901977033 : Nat.Prime 5901977033 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (7, 1), (3943, 1), (26729, 1)]) (.cons p2 (.cons p7 (.cons p3943 (.cons p26729 .nil)))) (by decide +kernel)
private theorem p11803954067 : Nat.Prime 11803954067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5901977033, 1)]) (.cons p2 (.cons p5901977033 .nil)) (by decide +kernel)
private theorem row27160 : Covered 27160 27161 :=
  one (certified_pair (j:=27160) (d:=753) p11803952561 p11803954067 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p1017131 : Nat.Prime 1017131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (2749, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p2749 .nil)))) (by decide +kernel)
private theorem p11804822387 : Nat.Prime 11804822387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (829, 1), (1017131, 1)]) (.cons p2 (.cons p7 (.cons p829 (.cons p1017131 .nil)))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2120119 : Nat.Prime 2120119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p353 .nil)))))) (by decide +kernel)
private theorem p737801413 : Nat.Prime 737801413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (2120119, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2120119 .nil)))) (by decide +kernel)
private theorem p11804822609 : Nat.Prime 11804822609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (737801413, 1)]) (.cons p2 (.cons p737801413 .nil)) (by decide +kernel)
private theorem row27161 : Covered 27161 27162 :=
  one (certified_pair (j:=27161) (d:=111) p11804822387 p11804822609 (by decide +kernel))
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11805691129 : Nat.Prime 11805691129 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 1), (7, 2), (11, 1), (563, 1), (1621, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p563 (.cons p1621 .nil)))))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3943117 : Nat.Prime 3943117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p379 .nil)))) (by decide +kernel)
private theorem p11805692299 : Nat.Prime 11805692299 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (499, 1), (3943117, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p3943117 .nil)))) (by decide +kernel)
private theorem row27162 : Covered 27162 27163 :=
  one (certified_pair (j:=27162) (d:=585) p11805691129 p11805692299 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p3373303 : Nat.Prime 3373303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (157, 1), (3581, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p3581 .nil)))) (by decide +kernel)
private theorem p33733031 : Nat.Prime 33733031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (3373303, 1)]) (.cons p2 (.cons p5 (.cons p3373303 .nil))) (by decide +kernel)
private theorem p11806560851 : Nat.Prime 11806560851 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (33733031, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p33733031 .nil)))) (by decide +kernel)
private theorem p8779 : Nat.Prime 8779 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p737910067 : Nat.Prime 737910067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8779, 1), (14009, 1)]) (.cons p2 (.cons p3 (.cons p8779 (.cons p14009 .nil)))) (by decide +kernel)
private theorem p11806561073 : Nat.Prime 11806561073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (737910067, 1)]) (.cons p2 (.cons p737910067 .nil)) (by decide +kernel)
private theorem row27163 : Covered 27163 27164 :=
  one (certified_pair (j:=27163) (d:=111) p11806560851 p11806561073 (by decide +kernel))
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p17539 : Nat.Prime 17539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p79 .nil)))) (by decide +kernel)
private theorem p11807430191 : Nat.Prime 11807430191 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (2927, 1), (17539, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p2927 (.cons p17539 .nil))))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p21163 : Nat.Prime 21163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p3527 .nil))) (by decide +kernel)
private theorem p421693939 : Nat.Prime 421693939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (41, 1), (21163, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p21163 .nil)))) (by decide +kernel)
private theorem p11807430293 : Nat.Prime 11807430293 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (421693939, 1)]) (.cons p2 (.cons p7 (.cons p421693939 .nil))) (by decide +kernel)
private theorem row27164 : Covered 27164 27165 :=
  one (certified_pair (j:=27164) (d:=51) p11807430191 p11807430293 (by decide +kernel))
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p14011 : Nat.Prime 14011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 .nil)))) (by decide +kernel)
private theorem p224177 : Nat.Prime 224177 :=
  certified_prime (a:=3) (f:=[(2, 4), (14011, 1)]) (.cons p2 (.cons p14011 .nil)) (by decide +kernel)
private theorem p11808299299 : Nat.Prime 11808299299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (8779, 1), (224177, 1)]) (.cons p2 (.cons p3 (.cons p8779 (.cons p224177 .nil)))) (by decide +kernel)
private theorem p1413829 : Nat.Prime 1413829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (13, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p53 .nil))))) (by decide +kernel)
private theorem p11808299809 : Nat.Prime 11808299809 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 5), (3, 2), (29, 1), (1413829, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1413829 .nil)))) (by decide +kernel)
private theorem row27165 : Covered 27165 27166 :=
  one (certified_pair (j:=27165) (d:=255) p11808299299 p11808299809 (by decide +kernel))
private theorem p37889 : Nat.Prime 37889 :=
  certified_prime (a:=3) (f:=[(2, 10), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p11809167743 : Nat.Prime 11809167743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (89, 1), (103, 1), (37889, 1)]) (.cons p2 (.cons p17 (.cons p89 (.cons p103 (.cons p37889 .nil))))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2952292513 : Nat.Prime 2952292513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (23, 1), (163, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p163 (.cons p631 .nil)))))) (by decide +kernel)
private theorem p11809170053 : Nat.Prime 11809170053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2952292513, 1)]) (.cons p2 (.cons p2952292513 .nil)) (by decide +kernel)
private theorem row27166 : Covered 27166 27167 :=
  one (certified_pair (j:=27166) (d:=1155) p11809167743 p11809170053 (by decide +kernel))
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p10716913 : Nat.Prime 10716913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (19, 1), (3917, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3917 .nil)))) (by decide +kernel)
private theorem p11810038127 : Nat.Prime 11810038127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (29, 1), (10716913, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p10716913 .nil)))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p8273 : Nat.Prime 8273 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p11810038421 : Nat.Prime 11810038421 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (137, 1), (521, 1), (8273, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p521 (.cons p8273 .nil))))) (by decide +kernel)
private theorem row27167 : Covered 27167 27168 :=
  one (certified_pair (j:=27167) (d:=147) p11810038127 p11810038421 (by decide +kernel))
private theorem p127163 : Nat.Prime 127163 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p293 .nil)))) (by decide +kernel)
private theorem p1525957 : Nat.Prime 1525957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (127163, 1)]) (.cons p2 (.cons p3 (.cons p127163 .nil))) (by decide +kernel)
private theorem p11810907181 : Nat.Prime 11810907181 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 2), (5, 1), (43, 1), (1525957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p1525957 .nil))))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p20297 : Nat.Prime 20297 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (59, 1)]) (.cons p2 (.cons p43 (.cons p59 .nil))) (by decide +kernel)
private theorem p4384153 : Nat.Prime 4384153 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (20297, 1)]) (.cons p2 (.cons p3 (.cons p20297 .nil))) (by decide +kernel)
private theorem p11810908183 : Nat.Prime 11810908183 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (449, 1), (4384153, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p4384153 .nil)))) (by decide +kernel)
private theorem row27168 : Covered 27168 27169 :=
  one (certified_pair (j:=27168) (d:=501) p11810907181 p11810908183 (by decide +kernel))
private theorem p5339863 : Nat.Prime 5339863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (149, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p149 (.cons p181 .nil))))) (by decide +kernel)
private theorem p11811776957 : Nat.Prime 11811776957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (5339863, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p5339863 .nil)))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9491 : Nat.Prime 9491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p5905888643 : Nat.Prime 5905888643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (241, 1), (1291, 1), (9491, 1)]) (.cons p2 (.cons p241 (.cons p1291 (.cons p9491 .nil)))) (by decide +kernel)
private theorem p11811777287 : Nat.Prime 11811777287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5905888643, 1)]) (.cons p2 (.cons p5905888643 .nil)) (by decide +kernel)
private theorem row27169 : Covered 27169 27170 :=
  one (certified_pair (j:=27169) (d:=165) p11811776957 p11811777287 (by decide +kernel))
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p328129 : Nat.Prime 328129 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p1709 .nil))) (by decide +kernel)
private theorem p5906323 : Nat.Prime 5906323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (328129, 1)]) (.cons p2 (.cons p3 (.cons p328129 .nil))) (by decide +kernel)
private theorem p23625293 : Nat.Prime 23625293 :=
  certified_prime (a:=2) (f:=[(2, 2), (5906323, 1)]) (.cons p2 (.cons p5906323 .nil)) (by decide +kernel)
private theorem p11812646501 : Nat.Prime 11812646501 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 3), (23625293, 1)]) (.cons p2 (.cons p5 (.cons p23625293 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p8724259 : Nat.Prime 8724259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p1931 .nil)))) (by decide +kernel)
private theorem p11812646687 : Nat.Prime 11812646687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (677, 1), (8724259, 1)]) (.cons p2 (.cons p677 (.cons p8724259 .nil))) (by decide +kernel)
private theorem row27170 : Covered 27170 27171 :=
  one (certified_pair (j:=27170) (d:=93) p11812646501 p11812646687 (by decide +kernel))
private theorem p8807 : Nat.Prime 8807 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p74521 : Nat.Prime 74521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 4), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11813516047 : Nat.Prime 11813516047 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (8807, 1), (74521, 1)]) (.cons p2 (.cons p3 (.cons p8807 (.cons p74521 .nil)))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p140637097 : Nat.Prime 140637097 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (647, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p647 (.cons p3019 .nil)))) (by decide +kernel)
private theorem p11813516149 : Nat.Prime 11813516149 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (140637097, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p140637097 .nil)))) (by decide +kernel)
private theorem row27171 : Covered 27171 27172 :=
  one (certified_pair (j:=27171) (d:=51) p11813516047 p11813516149 (by decide +kernel))
private theorem p27091 : Nat.Prime 27091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p236287703 : Nat.Prime 236287703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (89, 1), (27091, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p27091 .nil)))) (by decide +kernel)
private theorem p11814385151 : Nat.Prime 11814385151 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (236287703, 1)]) (.cons p2 (.cons p5 (.cons p236287703 .nil))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p34613 : Nat.Prime 34613 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (509, 1)]) (.cons p2 (.cons p17 (.cons p509 .nil))) (by decide +kernel)
private theorem p227199733 : Nat.Prime 227199733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (547, 1), (34613, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p34613 .nil)))) (by decide +kernel)
private theorem p11814386117 : Nat.Prime 11814386117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (227199733, 1)]) (.cons p2 (.cons p13 (.cons p227199733 .nil))) (by decide +kernel)
private theorem row27172 : Covered 27172 27173 :=
  one (certified_pair (j:=27172) (d:=483) p11814385151 p11814386117 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p9787 : Nat.Prime 9787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p233 .nil)))) (by decide +kernel)
private theorem p156593 : Nat.Prime 156593 :=
  certified_prime (a:=3) (f:=[(2, 4), (9787, 1)]) (.cons p2 (.cons p9787 .nil)) (by decide +kernel)
private theorem p11815255037 : Nat.Prime 11815255037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (1451, 1), (156593, 1)]) (.cons p2 (.cons p13 (.cons p1451 (.cons p156593 .nil)))) (by decide +kernel)
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p52279891 : Nat.Prime 52279891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1), (3623, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p3623 .nil)))))) (by decide +kernel)
private theorem p11815255367 : Nat.Prime 11815255367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (113, 1), (52279891, 1)]) (.cons p2 (.cons p113 (.cons p52279891 .nil))) (by decide +kernel)
private theorem row27173 : Covered 27173 27174 :=
  one (certified_pair (j:=27173) (d:=165) p11815255037 p11815255367 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p27647 : Nat.Prime 27647 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (601, 1)]) (.cons p2 (.cons p23 (.cons p601 .nil))) (by decide +kernel)
private theorem p663529 : Nat.Prime 663529 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (27647, 1)]) (.cons p2 (.cons p3 (.cons p27647 .nil))) (by decide +kernel)
private theorem p11816124433 : Nat.Prime 11816124433 :=
  certified_prime_with_fuel (fuel:=34) (a:=37) (f:=[(2, 4), (3, 1), (7, 1), (53, 1), (663529, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p663529 .nil))))) (by decide +kernel)
private theorem p461207 : Nat.Prime 461207 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (53, 1), (229, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p229 .nil)))) (by decide +kernel)
private theorem p6456899 : Nat.Prime 6456899 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (461207, 1)]) (.cons p2 (.cons p7 (.cons p461207 .nil))) (by decide +kernel)
private theorem p11816125171 : Nat.Prime 11816125171 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (6456899, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p6456899 .nil))))) (by decide +kernel)
private theorem row27174 : Covered 27174 27175 :=
  one (certified_pair (j:=27174) (d:=369) p11816124433 p11816125171 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p11816994347 : Nat.Prime 11816994347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31, 1), (43, 1), (1123, 1), (3947, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p1123 (.cons p3947 .nil))))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p12119 : Nat.Prime 12119 :=
  certified_prime (a:=7) (f:=[(2, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p11816994521 : Nat.Prime 11816994521 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (1283, 1), (12119, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1283 (.cons p12119 .nil))))) (by decide +kernel)
private theorem row27175 : Covered 27175 27176 :=
  one (certified_pair (j:=27175) (d:=87) p11816994347 p11816994521 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2313599 : Nat.Prime 2313599 :=
  certified_prime (a:=13) (f:=[(2, 1), (7, 1), (17, 1), (9721, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p9721 .nil)))) (by decide +kernel)
private theorem p11817863693 : Nat.Prime 11817863693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1277, 1), (2313599, 1)]) (.cons p2 (.cons p1277 (.cons p2313599 .nil))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p29387 : Nat.Prime 29387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2099, 1)]) (.cons p2 (.cons p7 (.cons p2099 .nil))) (by decide +kernel)
private theorem p201073 : Nat.Prime 201073 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (59, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p71 .nil)))) (by decide +kernel)
private theorem p11817864503 : Nat.Prime 11817864503 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29387, 1), (201073, 1)]) (.cons p2 (.cons p29387 (.cons p201073 .nil))) (by decide +kernel)
private theorem row27176 : Covered 27176 27177 :=
  one (certified_pair (j:=27176) (d:=405) p11817863693 p11817864503 (by decide +kernel))
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p7457 : Nat.Prime 7457 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p11818733527 : Nat.Prime 11818733527 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (191, 1), (461, 1), (7457, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p461 (.cons p7457 .nil))))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p28139843 : Nat.Prime 28139843 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (149, 1), (1061, 1)]) (.cons p2 (.cons p89 (.cons p149 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p11818734061 : Nat.Prime 11818734061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (28139843, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p28139843 .nil))))) (by decide +kernel)
private theorem row27177 : Covered 27177 27178 :=
  one (certified_pair (j:=27177) (d:=267) p11818733527 p11818734061 (by decide +kernel))
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p3798073 : Nat.Prime 3798073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p107 .nil))))) (by decide +kernel)
private theorem p11819603177 : Nat.Prime 11819603177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (389, 1), (3798073, 1)]) (.cons p2 (.cons p389 (.cons p3798073 .nil))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p663203 : Nat.Prime 663203 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (1487, 1)]) (.cons p2 (.cons p223 (.cons p1487 .nil))) (by decide +kernel)
private theorem p11819603867 : Nat.Prime 11819603867 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (67, 1), (663203, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p67 (.cons p663203 .nil))))) (by decide +kernel)
private theorem row27178 : Covered 27178 27179 :=
  one (certified_pair (j:=27178) (d:=345) p11819603177 p11819603867 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p51393359 : Nat.Prime 51393359 :=
  certified_prime (a:=31) (f:=[(2, 1), (53, 1), (137, 1), (3539, 1)]) (.cons p2 (.cons p53 (.cons p137 (.cons p3539 .nil)))) (by decide +kernel)
private theorem p11820472571 : Nat.Prime 11820472571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (51393359, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p51393359 .nil)))) (by decide +kernel)
private theorem p93629 : Nat.Prime 93629 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (263, 1)]) (.cons p2 (.cons p89 (.cons p263 .nil))) (by decide +kernel)
private theorem p11820473993 : Nat.Prime 11820473993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (43, 1), (367, 1), (93629, 1)]) (.cons p2 (.cons p43 (.cons p367 (.cons p93629 .nil)))) (by decide +kernel)
private theorem row27179 : Covered 27179 27180 :=
  one (certified_pair (j:=27179) (d:=711) p11820472571 p11820473993 (by decide +kernel))
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p18119 : Nat.Prime 18119 :=
  certified_prime (a:=17) (f:=[(2, 1), (9059, 1)]) (.cons p2 (.cons p9059 .nil)) (by decide +kernel)
private theorem p93820183 : Nat.Prime 93820183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (863, 1), (18119, 1)]) (.cons p2 (.cons p3 (.cons p863 (.cons p18119 .nil)))) (by decide +kernel)
private theorem p11821343059 : Nat.Prime 11821343059 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (93820183, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p93820183 .nil)))) (by decide +kernel)
private theorem p418129 : Nat.Prime 418129 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (31, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p281 .nil)))) (by decide +kernel)
private theorem p11821343089 : Nat.Prime 11821343089 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 1), (19, 1), (31, 1), (418129, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p418129 .nil))))) (by decide +kernel)
private theorem row27180 : Covered 27180 27181 :=
  one (certified_pair (j:=27180) (d:=15) p11821343059 p11821343089 (by decide +kernel))
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p58525801 : Nat.Prime 58525801 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (23, 1), (4241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p4241 .nil))))) (by decide +kernel)
private theorem p11822211803 : Nat.Prime 11822211803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (101, 1), (58525801, 1)]) (.cons p2 (.cons p101 (.cons p58525801 .nil))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p244301 : Nat.Prime 244301 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (7, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p349 .nil)))) (by decide +kernel)
private theorem p11822213993 : Nat.Prime 11822213993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (263, 1), (244301, 1)]) (.cons p2 (.cons p23 (.cons p263 (.cons p244301 .nil)))) (by decide +kernel)
private theorem row27181 : Covered 27181 27182 :=
  one (certified_pair (j:=27181) (d:=1095) p11822211803 p11822213993 (by decide +kernel))
private theorem p2426741 : Nat.Prime 2426741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (67, 1), (1811, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1811 .nil)))) (by decide +kernel)
private theorem p29120893 : Nat.Prime 29120893 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2426741, 1)]) (.cons p2 (.cons p3 (.cons p2426741 .nil))) (by decide +kernel)
private theorem p11823082559 : Nat.Prime 11823082559 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (29120893, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p29120893 .nil)))) (by decide +kernel)
private theorem p39023 : Nat.Prime 39023 :=
  certified_prime (a:=5) (f:=[(2, 1), (109, 1), (179, 1)]) (.cons p2 (.cons p109 (.cons p179 .nil))) (by decide +kernel)
private theorem p234139 : Nat.Prime 234139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (39023, 1)]) (.cons p2 (.cons p3 (.cons p39023 .nil))) (by decide +kernel)
private theorem p2955770737 : Nat.Prime 2955770737 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (263, 1), (234139, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p234139 .nil)))) (by decide +kernel)
private theorem p11823082949 : Nat.Prime 11823082949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2955770737, 1)]) (.cons p2 (.cons p2955770737 .nil)) (by decide +kernel)
private theorem row27182 : Covered 27182 27183 :=
  one (certified_pair (j:=27182) (d:=195) p11823082559 p11823082949 (by decide +kernel))
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p13259 : Nat.Prime 13259 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (947, 1)]) (.cons p2 (.cons p7 (.cons p947 .nil))) (by decide +kernel)
private theorem p11823951913 : Nat.Prime 11823951913 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (73, 1), (509, 1), (13259, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p509 (.cons p13259 .nil))))) (by decide +kernel)
private theorem p18121 : Nat.Prime 18121 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 .nil)))) (by decide +kernel)
private theorem p13590751 : Nat.Prime 13590751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (18121, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18121 .nil)))) (by decide +kernel)
private theorem p11823953371 : Nat.Prime 11823953371 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (13590751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p13590751 .nil))))) (by decide +kernel)
private theorem row27183 : Covered 27183 27184 :=
  one (certified_pair (j:=27183) (d:=729) p11823951913 p11823953371 (by decide +kernel))
private theorem p12589 : Nat.Prime 12589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p1049 .nil))) (by decide +kernel)
private theorem p469649 : Nat.Prime 469649 :=
  certified_prime (a:=3) (f:=[(2, 4), (149, 1), (197, 1)]) (.cons p2 (.cons p149 (.cons p197 .nil))) (by decide +kernel)
private theorem p11824822523 : Nat.Prime 11824822523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (12589, 1), (469649, 1)]) (.cons p2 (.cons p12589 (.cons p469649 .nil))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p93997 : Nat.Prime 93997 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (7, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p11824822601 : Nat.Prime 11824822601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (17, 1), (37, 1), (93997, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p37 (.cons p93997 .nil))))) (by decide +kernel)
private theorem row27184 : Covered 27184 27185 :=
  one (certified_pair (j:=27184) (d:=39) p11824822523 p11824822601 (by decide +kernel))
private theorem p1076237 : Nat.Prime 1076237 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (17, 2), (19, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11825692157 : Nat.Prime 11825692157 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (67, 1), (1076237, 1)]) (.cons p2 (.cons p41 (.cons p67 (.cons p1076237 .nil)))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p69653 : Nat.Prime 69653 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1583, 1)]) (.cons p2 (.cons p11 (.cons p1583 .nil))) (by decide +kernel)
private theorem p1810979 : Nat.Prime 1810979 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (69653, 1)]) (.cons p2 (.cons p13 (.cons p69653 .nil))) (by decide +kernel)
private theorem p11825692871 : Nat.Prime 11825692871 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (653, 1), (1810979, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p1810979 .nil)))) (by decide +kernel)
private theorem row27185 : Covered 27185 27186 :=
  one (certified_pair (j:=27185) (d:=357) p11825692157 p11825692871 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p23819 : Nat.Prime 23819 :=
  certified_prime (a:=2) (f:=[(2, 1), (11909, 1)]) (.cons p2 (.cons p11909 .nil)) (by decide +kernel)
private theorem p11826562243 : Nat.Prime 11826562243 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (7523, 1), (23819, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7523 (.cons p23819 .nil))))) (by decide +kernel)
private theorem p20532227 : Nat.Prime 20532227 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (17, 1), (41, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p41 (.cons p103 .nil)))))) (by decide +kernel)
private theorem p11826562753 : Nat.Prime 11826562753 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 2), (20532227, 1)]) (.cons p2 (.cons p3 (.cons p20532227 .nil))) (by decide +kernel)
private theorem row27186 : Covered 27186 27187 :=
  one (certified_pair (j:=27186) (d:=255) p11826562243 p11826562753 (by decide +kernel))
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p69431 : Nat.Prime 69431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (53, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p131 .nil)))) (by decide +kernel)
private theorem p11827431989 : Nat.Prime 11827431989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (1151, 1), (69431, 1)]) (.cons p2 (.cons p37 (.cons p1151 (.cons p69431 .nil)))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p11827433039 : Nat.Prime 11827433039 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (31, 1), (127, 1), (313, 1), (4799, 1)]) (.cons p2 (.cons p31 (.cons p127 (.cons p313 (.cons p4799 .nil))))) (by decide +kernel)
private theorem row27187 : Covered 27187 27188 :=
  one (certified_pair (j:=27187) (d:=525) p11827431989 p11827433039 (by decide +kernel))
private theorem p9857 : Nat.Prime 9857 :=
  certified_prime (a:=5) (f:=[(2, 7), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p10909 : Nat.Prime 10909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p11828301431 : Nat.Prime 11828301431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (9857, 1), (10909, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p9857 (.cons p10909 .nil))))) (by decide +kernel)
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p1534549 : Nat.Prime 1534549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (3119, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3119 .nil)))) (by decide +kernel)
private theorem p11828303693 : Nat.Prime 11828303693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 1), (47, 1), (1534549, 1)]) (.cons p2 (.cons p41 (.cons p47 (.cons p1534549 .nil)))) (by decide +kernel)
private theorem row27188 : Covered 27188 27189 :=
  one (certified_pair (j:=27188) (d:=1131) p11828301431 p11828303693 (by decide +kernel))
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p118681 : Nat.Prime 118681 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p11829172633 : Nat.Prime 11829172633 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (4153, 1), (118681, 1)]) (.cons p2 (.cons p3 (.cons p4153 (.cons p118681 .nil)))) (by decide +kernel)
private theorem p408607 : Nat.Prime 408607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (41, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 (.cons p151 .nil))))) (by decide +kernel)
private theorem p11829172651 : Nat.Prime 11829172651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (193, 1), (408607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p408607 .nil))))) (by decide +kernel)
private theorem row27189 : Covered 27189 27190 :=
  one (certified_pair (j:=27189) (d:=9) p11829172633 p11829172651 (by decide +kernel))
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p19080713 : Nat.Prime 19080713 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (19, 1), (79, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p79 (.cons p227 .nil))))) (by decide +kernel)
private theorem p11830042061 : Nat.Prime 11830042061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (19080713, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p19080713 .nil)))) (by decide +kernel)
private theorem p709831 : Nat.Prime 709831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p239 .nil))))) (by decide +kernel)
private theorem p11830043447 : Nat.Prime 11830043447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (641, 1), (709831, 1)]) (.cons p2 (.cons p13 (.cons p641 (.cons p709831 .nil)))) (by decide +kernel)
private theorem row27190 : Covered 27190 27191 :=
  one (certified_pair (j:=27190) (d:=693) p11830042061 p11830043447 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p92233 : Nat.Prime 92233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (7, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p11830911377 : Nat.Prime 11830911377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (8017, 1), (92233, 1)]) (.cons p2 (.cons p8017 (.cons p92233 .nil))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p2575297 : Nat.Prime 2575297 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (17, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p263 .nil)))) (by decide +kernel)
private theorem p11830914419 : Nat.Prime 11830914419 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2297, 1), (2575297, 1)]) (.cons p2 (.cons p2297 (.cons p2575297 .nil))) (by decide +kernel)
private theorem row27191 : Covered 27191 27192 :=
  one (certified_pair (j:=27191) (d:=1521) p11830911377 p11830914419 (by decide +kernel))
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p492990937 : Nat.Prime 492990937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (89, 1), (149, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p149 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p11831782489 : Nat.Prime 11831782489 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (492990937, 1)]) (.cons p2 (.cons p3 (.cons p492990937 .nil))) (by decide +kernel)
private theorem p4673 : Nat.Prime 4673 :=
  certified_prime (a:=3) (f:=[(2, 6), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p11831783659 : Nat.Prime 11831783659 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (103, 1), (241, 1), (4673, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p103 (.cons p241 (.cons p4673 .nil)))))) (by decide +kernel)
private theorem row27192 : Covered 27192 27193 :=
  one (certified_pair (j:=27192) (d:=585) p11831782489 p11831783659 (by decide +kernel))
private theorem p29581633 : Nat.Prime 29581633 :=
  certified_prime (a:=20) (f:=[(2, 6), (3, 3), (17, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p53 .nil))))) (by decide +kernel)
private theorem p11832653201 : Nat.Prime 11832653201 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 2), (29581633, 1)]) (.cons p2 (.cons p5 (.cons p29581633 .nil))) (by decide +kernel)
private theorem p57709 : Nat.Prime 57709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p5916326681 : Nat.Prime 5916326681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (233, 1), (57709, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p233 (.cons p57709 .nil))))) (by decide +kernel)
private theorem p11832653363 : Nat.Prime 11832653363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5916326681, 1)]) (.cons p2 (.cons p5916326681 .nil)) (by decide +kernel)
private theorem row27193 : Covered 27193 27194 :=
  one (certified_pair (j:=27193) (d:=81) p11832653201 p11832653363 (by decide +kernel))
private theorem p11801 : Nat.Prime 11801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p377633 : Nat.Prime 377633 :=
  certified_prime (a:=3) (f:=[(2, 5), (11801, 1)]) (.cons p2 (.cons p11801 .nil)) (by decide +kernel)
private theorem p755267 : Nat.Prime 755267 :=
  certified_prime (a:=2) (f:=[(2, 1), (377633, 1)]) (.cons p2 (.cons p377633 .nil)) (by decide +kernel)
private theorem p11833523357 : Nat.Prime 11833523357 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3917, 1), (755267, 1)]) (.cons p2 (.cons p3917 (.cons p755267 .nil))) (by decide +kernel)
private theorem p5521 : Nat.Prime 5521 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p1071683 : Nat.Prime 1071683 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (3413, 1)]) (.cons p2 (.cons p157 (.cons p3413 .nil))) (by decide +kernel)
private theorem p11833523687 : Nat.Prime 11833523687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5521, 1), (1071683, 1)]) (.cons p2 (.cons p5521 (.cons p1071683 .nil))) (by decide +kernel)
private theorem row27194 : Covered 27194 27195 :=
  one (certified_pair (j:=27194) (d:=165) p11833523357 p11833523687 (by decide +kernel))
private theorem p3593 : Nat.Prime 3593 :=
  certified_prime (a:=3) (f:=[(2, 3), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p137239 : Nat.Prime 137239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p257 .nil)))) (by decide +kernel)
private theorem p11834393449 : Nat.Prime 11834393449 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (3593, 1), (137239, 1)]) (.cons p2 (.cons p3 (.cons p3593 (.cons p137239 .nil)))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p31307921 : Nat.Prime 31307921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (37, 1), (1511, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p1511 .nil))))) (by decide +kernel)
private theorem p11834394139 : Nat.Prime 11834394139 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (31307921, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31307921 .nil)))) (by decide +kernel)
private theorem row27195 : Covered 27195 27196 :=
  one (certified_pair (j:=27195) (d:=345) p11834393449 p11834394139 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p10651 : Nat.Prime 10651 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p348095983 : Nat.Prime 348095983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (419, 1), (10651, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p419 (.cons p10651 .nil))))) (by decide +kernel)
private theorem p11835263423 : Nat.Prime 11835263423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (348095983, 1)]) (.cons p2 (.cons p17 (.cons p348095983 .nil))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p25074713 : Nat.Prime 25074713 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (461, 1), (523, 1)]) (.cons p2 (.cons p13 (.cons p461 (.cons p523 .nil)))) (by decide +kernel)
private theorem p50149427 : Nat.Prime 50149427 :=
  certified_prime (a:=2) (f:=[(2, 1), (25074713, 1)]) (.cons p2 (.cons p25074713 .nil)) (by decide +kernel)
private theorem p11835264773 : Nat.Prime 11835264773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (59, 1), (50149427, 1)]) (.cons p2 (.cons p59 (.cons p50149427 .nil))) (by decide +kernel)
private theorem row27196 : Covered 27196 27197 :=
  one (certified_pair (j:=27196) (d:=675) p11835263423 p11835264773 (by decide +kernel))
private theorem p45631 : Nat.Prime 45631 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p311477207 : Nat.Prime 311477207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3413, 1), (45631, 1)]) (.cons p2 (.cons p3413 (.cons p45631 .nil))) (by decide +kernel)
private theorem p11836133867 : Nat.Prime 11836133867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (311477207, 1)]) (.cons p2 (.cons p19 (.cons p311477207 .nil))) (by decide +kernel)
private theorem p11836135001 : Nat.Prime 11836135001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 4), (61, 1), (151, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p151 (.cons p257 .nil))))) (by decide +kernel)
private theorem row27197 : Covered 27197 27198 :=
  one (certified_pair (j:=27197) (d:=567) p11836133867 p11836135001 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p197283409 : Nat.Prime 197283409 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (7, 2), (37, 1), (2267, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p2267 .nil))))) (by decide +kernel)
private theorem p1972834091 : Nat.Prime 1972834091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (197283409, 1)]) (.cons p2 (.cons p5 (.cons p197283409 .nil))) (by decide +kernel)
private theorem p11837004547 : Nat.Prime 11837004547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (1972834091, 1)]) (.cons p2 (.cons p3 (.cons p1972834091 .nil))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p3469 : Nat.Prime 3469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p11837005057 : Nat.Prime 11837005057 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 8), (3, 2), (1481, 1), (3469, 1)]) (.cons p2 (.cons p3 (.cons p1481 (.cons p3469 .nil)))) (by decide +kernel)
private theorem row27198 : Covered 27198 27199 :=
  one (certified_pair (j:=27198) (d:=255) p11837004547 p11837005057 (by decide +kernel))
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p315643 : Nat.Prime 315643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (31, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1697 .nil)))) (by decide +kernel)
private theorem p11837875073 : Nat.Prime 11837875073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (293, 1), (315643, 1)]) (.cons p2 (.cons p293 (.cons p315643 .nil))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p170231 : Nat.Prime 170231 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (29, 1), (587, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p587 .nil)))) (by decide +kernel)
private theorem p1021387 : Nat.Prime 1021387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (170231, 1)]) (.cons p2 (.cons p3 (.cons p170231 .nil))) (by decide +kernel)
private theorem p11837875331 : Nat.Prime 11837875331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (61, 1), (1021387, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p61 (.cons p1021387 .nil))))) (by decide +kernel)
private theorem row27199 : Covered 27199 27200 :=
  one (certified_pair (j:=27199) (d:=129) p11837875073 p11837875331 (by decide +kernel))
private theorem p57041 : Nat.Prime 57041 :=
  certified_prime (a:=11) (f:=[(2, 4), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11838745469 : Nat.Prime 11838745469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (53, 1), (89, 1), (57041, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p89 (.cons p57041 .nil))))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p120737 : Nat.Prime 120737 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 3), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p11838745799 : Nat.Prime 11838745799 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (11, 1), (4457, 1), (120737, 1)]) (.cons p2 (.cons p11 (.cons p4457 (.cons p120737 .nil)))) (by decide +kernel)
private theorem row27200 : Covered 27200 27201 :=
  one (certified_pair (j:=27200) (d:=165) p11838745469 p11838745799 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p23491301 : Nat.Prime 23491301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (37, 1), (907, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p907 .nil))))) (by decide +kernel)
private theorem p986634643 : Nat.Prime 986634643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (23491301, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23491301 .nil)))) (by decide +kernel)
private theorem p11839615717 : Nat.Prime 11839615717 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (986634643, 1)]) (.cons p2 (.cons p3 (.cons p986634643 .nil))) (by decide +kernel)
private theorem p957433 : Nat.Prime 957433 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 1), (41, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p139 .nil))))) (by decide +kernel)
private theorem p11839616479 : Nat.Prime 11839616479 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 3), (229, 1), (957433, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p957433 .nil)))) (by decide +kernel)
private theorem row27201 : Covered 27201 27202 :=
  one (certified_pair (j:=27201) (d:=381) p11839615717 p11839616479 (by decide +kernel))
private theorem p18191 : Nat.Prime 18191 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p107 .nil)))) (by decide +kernel)
private theorem p36383 : Nat.Prime 36383 :=
  certified_prime (a:=5) (f:=[(2, 1), (18191, 1)]) (.cons p2 (.cons p18191 .nil)) (by decide +kernel)
private theorem p4365961 : Nat.Prime 4365961 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (36383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p36383 .nil)))) (by decide +kernel)
private theorem p52391533 : Nat.Prime 52391533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4365961, 1)]) (.cons p2 (.cons p3 (.cons p4365961 .nil))) (by decide +kernel)
private theorem p11840486459 : Nat.Prime 11840486459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (113, 1), (52391533, 1)]) (.cons p2 (.cons p113 (.cons p52391533 .nil))) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p231839 : Nat.Prime 231839 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (6101, 1)]) (.cons p2 (.cons p19 (.cons p6101 .nil))) (by decide +kernel)
private theorem p2782069 : Nat.Prime 2782069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (231839, 1)]) (.cons p2 (.cons p3 (.cons p231839 .nil))) (by decide +kernel)
private theorem p11128277 : Nat.Prime 11128277 :=
  certified_prime (a:=2) (f:=[(2, 2), (2782069, 1)]) (.cons p2 (.cons p2782069 .nil)) (by decide +kernel)
private theorem p11840486729 : Nat.Prime 11840486729 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (7, 1), (19, 1), (11128277, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p11128277 .nil)))) (by decide +kernel)
private theorem row27202 : Covered 27202 27203 :=
  one (certified_pair (j:=27202) (d:=135) p11840486459 p11840486729 (by decide +kernel))
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p9067 : Nat.Prime 9067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p54403 : Nat.Prime 54403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9067, 1)]) (.cons p2 (.cons p3 (.cons p9067 .nil))) (by decide +kernel)
private theorem p11841356981 : Nat.Prime 11841356981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (10883, 1), (54403, 1)]) (.cons p2 (.cons p5 (.cons p10883 (.cons p54403 .nil)))) (by decide +kernel)
private theorem p6947 : Nat.Prime 6947 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (151, 1)]) (.cons p2 (.cons p23 (.cons p151 .nil))) (by decide +kernel)
private theorem p9503497 : Nat.Prime 9503497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (19, 1), (6947, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6947 .nil)))) (by decide +kernel)
private theorem p11841357263 : Nat.Prime 11841357263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (89, 1), (9503497, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p9503497 .nil)))) (by decide +kernel)
private theorem row27203 : Covered 27203 27204 :=
  one (certified_pair (j:=27203) (d:=141) p11841356981 p11841357263 (by decide +kernel))
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p11842227667 : Nat.Prime 11842227667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (137, 1), (719, 1), (6679, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p719 (.cons p6679 .nil))))) (by decide +kernel)
private theorem p42743 : Nat.Prime 42743 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p71 .nil)))) (by decide +kernel)
private theorem p512917 : Nat.Prime 512917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (42743, 1)]) (.cons p2 (.cons p3 (.cons p42743 .nil))) (by decide +kernel)
private theorem p11842227697 : Nat.Prime 11842227697 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (13, 1), (37, 1), (512917, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 (.cons p512917 .nil))))) (by decide +kernel)
private theorem row27204 : Covered 27204 27205 :=
  one (certified_pair (j:=27204) (d:=15) p11842227667 p11842227697 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4158391 : Nat.Prime 4158391 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (97, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p1429 .nil))))) (by decide +kernel)
private theorem p11843097569 : Nat.Prime 11843097569 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (89, 1), (4158391, 1)]) (.cons p2 (.cons p89 (.cons p4158391 .nil))) (by decide +kernel)
private theorem p108089 : Nat.Prime 108089 :=
  certified_prime (a:=6) (f:=[(2, 3), (59, 1), (229, 1)]) (.cons p2 (.cons p59 (.cons p229 .nil))) (by decide +kernel)
private theorem p3458849 : Nat.Prime 3458849 :=
  certified_prime (a:=3) (f:=[(2, 5), (108089, 1)]) (.cons p2 (.cons p108089 .nil)) (by decide +kernel)
private theorem p5921549489 : Nat.Prime 5921549489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (107, 1), (3458849, 1)]) (.cons p2 (.cons p107 (.cons p3458849 .nil))) (by decide +kernel)
private theorem p11843098979 : Nat.Prime 11843098979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5921549489, 1)]) (.cons p2 (.cons p5921549489 .nil)) (by decide +kernel)
private theorem row27205 : Covered 27205 27206 :=
  one (certified_pair (j:=27205) (d:=705) p11843097569 p11843098979 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p127103 : Nat.Prime 127103 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (617, 1)]) (.cons p2 (.cons p103 (.cons p617 .nil))) (by decide +kernel)
private theorem p7117769 : Nat.Prime 7117769 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (127103, 1)]) (.cons p2 (.cons p7 (.cons p127103 .nil))) (by decide +kernel)
private theorem p14235539 : Nat.Prime 14235539 :=
  certified_prime (a:=2) (f:=[(2, 1), (7117769, 1)]) (.cons p2 (.cons p7117769 .nil)) (by decide +kernel)
private theorem p1480496057 : Nat.Prime 1480496057 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (14235539, 1)]) (.cons p2 (.cons p13 (.cons p14235539 .nil))) (by decide +kernel)
private theorem p11843968457 : Nat.Prime 11843968457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1480496057, 1)]) (.cons p2 (.cons p1480496057 .nil)) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p41124893 : Nat.Prime 41124893 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (179, 1), (3023, 1)]) (.cons p2 (.cons p19 (.cons p179 (.cons p3023 .nil)))) (by decide +kernel)
private theorem p82249787 : Nat.Prime 82249787 :=
  certified_prime (a:=2) (f:=[(2, 1), (41124893, 1)]) (.cons p2 (.cons p41124893 .nil)) (by decide +kernel)
private theorem p1480496167 : Nat.Prime 1480496167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (82249787, 1)]) (.cons p2 (.cons p3 (.cons p82249787 .nil))) (by decide +kernel)
private theorem p5921984669 : Nat.Prime 5921984669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1480496167, 1)]) (.cons p2 (.cons p1480496167 .nil)) (by decide +kernel)
private theorem p11843969339 : Nat.Prime 11843969339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5921984669, 1)]) (.cons p2 (.cons p5921984669 .nil)) (by decide +kernel)
private theorem row27206 : Covered 27206 27207 :=
  one (certified_pair (j:=27206) (d:=441) p11843968457 p11843969339 (by decide +kernel))
private theorem p23981 : Nat.Prime 23981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p11844839407 : Nat.Prime 11844839407 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (191, 1), (431, 1), (23981, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p431 (.cons p23981 .nil))))) (by decide +kernel)
private theorem p215753 : Nat.Prime 215753 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1), (181, 1)]) (.cons p2 (.cons p149 (.cons p181 .nil))) (by decide +kernel)
private theorem p11844839701 : Nat.Prime 11844839701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (61, 1), (215753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p215753 .nil))))) (by decide +kernel)
private theorem row27207 : Covered 27207 27208 :=
  one (certified_pair (j:=27207) (d:=147) p11844839407 p11844839701 (by decide +kernel))
private theorem p10093 : Nat.Prime 10093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p13337 : Nat.Prime 13337 :=
  certified_prime (a:=3) (f:=[(2, 3), (1667, 1)]) (.cons p2 (.cons p1667 .nil)) (by decide +kernel)
private theorem p269220683 : Nat.Prime 269220683 :=
  certified_prime (a:=2) (f:=[(2, 1), (10093, 1), (13337, 1)]) (.cons p2 (.cons p10093 (.cons p13337 .nil))) (by decide +kernel)
private theorem p11845710053 : Nat.Prime 11845710053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (269220683, 1)]) (.cons p2 (.cons p11 (.cons p269220683 .nil))) (by decide +kernel)
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p6299 : Nat.Prime 6299 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p47 (.cons p67 .nil))) (by decide +kernel)
private theorem p11845710431 : Nat.Prime 11845710431 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (89, 1), (2113, 1), (6299, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p2113 (.cons p6299 .nil))))) (by decide +kernel)
private theorem row27208 : Covered 27208 27209 :=
  one (certified_pair (j:=27208) (d:=189) p11845710053 p11845710431 (by decide +kernel))
private theorem p18149 : Nat.Prime 18149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (349, 1)]) (.cons p2 (.cons p13 (.cons p349 .nil))) (by decide +kernel)
private theorem p4682443 : Nat.Prime 4682443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (18149, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p18149 .nil)))) (by decide +kernel)
private theorem p11846580791 : Nat.Prime 11846580791 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (23, 1), (4682443, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p4682443 .nil))))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p7219 : Nat.Prime 7219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p410257 : Nat.Prime 410257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p11846581133 : Nat.Prime 11846581133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7219, 1), (410257, 1)]) (.cons p2 (.cons p7219 (.cons p410257 .nil))) (by decide +kernel)
private theorem row27209 : Covered 27209 27210 :=
  one (certified_pair (j:=27209) (d:=171) p11846580791 p11846581133 (by decide +kernel))
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p13723 : Nat.Prime 13723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p2287 .nil))) (by decide +kernel)
private theorem p21462773 : Nat.Prime 21462773 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (23, 1), (13723, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p13723 .nil)))) (by decide +kernel)
private theorem p11847450697 : Nat.Prime 11847450697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (21462773, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p21462773 .nil)))) (by decide +kernel)
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p39491509 : Nat.Prime 39491509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (229, 1), (2053, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 (.cons p2053 .nil))))) (by decide +kernel)
private theorem p394915091 : Nat.Prime 394915091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (39491509, 1)]) (.cons p2 (.cons p5 (.cons p39491509 .nil))) (by decide +kernel)
private theorem p11847452731 : Nat.Prime 11847452731 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (394915091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p394915091 .nil)))) (by decide +kernel)
private theorem row27210 : Covered 27210 27211 :=
  one (certified_pair (j:=27210) (d:=1017) p11847450697 p11847452731 (by decide +kernel))
private theorem p11848321937 : Nat.Prime 11848321937 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 2), (23, 3), (503, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p503 .nil)))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p180907 : Nat.Prime 180907 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (11, 1), (2741, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2741 .nil)))) (by decide +kernel)
private theorem p11848323059 : Nat.Prime 11848323059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (229, 1), (180907, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p229 (.cons p180907 .nil))))) (by decide +kernel)
private theorem row27211 : Covered 27211 27212 :=
  one (certified_pair (j:=27211) (d:=561) p11848321937 p11848323059 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p64679 : Nat.Prime 64679 :=
  certified_prime (a:=17) (f:=[(2, 1), (73, 1), (443, 1)]) (.cons p2 (.cons p73 (.cons p443 .nil))) (by decide +kernel)
private theorem p11849192801 : Nat.Prime 11849192801 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 2), (229, 1), (64679, 1)]) (.cons p2 (.cons p5 (.cons p229 (.cons p64679 .nil)))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4159 : Nat.Prime 4159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3709829 : Nat.Prime 3709829 :=
  certified_prime (a:=2) (f:=[(2, 2), (223, 1), (4159, 1)]) (.cons p2 (.cons p223 (.cons p4159 .nil))) (by decide +kernel)
private theorem p11849193827 : Nat.Prime 11849193827 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1597, 1), (3709829, 1)]) (.cons p2 (.cons p1597 (.cons p3709829 .nil))) (by decide +kernel)
private theorem row27212 : Covered 27212 27213 :=
  one (certified_pair (j:=27212) (d:=513) p11849192801 p11849193827 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p7079 : Nat.Prime 7079 :=
  certified_prime (a:=7) (f:=[(2, 1), (3539, 1)]) (.cons p2 (.cons p3539 .nil)) (by decide +kernel)
private theorem p14159 : Nat.Prime 14159 :=
  certified_prime (a:=13) (f:=[(2, 1), (7079, 1)]) (.cons p2 (.cons p7079 .nil)) (by decide +kernel)
private theorem p11850063553 : Nat.Prime 11850063553 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 2), (1453, 1), (14159, 1)]) (.cons p2 (.cons p3 (.cons p1453 (.cons p14159 .nil)))) (by decide +kernel)
private theorem p10271 : Nat.Prime 10271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p9634199 : Nat.Prime 9634199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (67, 1), (10271, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p10271 .nil)))) (by decide +kernel)
private theorem p11850064771 : Nat.Prime 11850064771 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (9634199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p9634199 .nil))))) (by decide +kernel)
private theorem row27213 : Covered 27213 27214 :=
  one (certified_pair (j:=27213) (d:=609) p11850063553 p11850064771 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p360167 : Nat.Prime 360167 :=
  certified_prime (a:=5) (f:=[(2, 1), (101, 1), (1783, 1)]) (.cons p2 (.cons p101 (.cons p1783 .nil))) (by decide +kernel)
private theorem p2962733743 : Nat.Prime 2962733743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (457, 1), (360167, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p360167 .nil)))) (by decide +kernel)
private theorem p11850934973 : Nat.Prime 11850934973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2962733743, 1)]) (.cons p2 (.cons p2962733743 .nil)) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p8563 : Nat.Prime 8563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p1427 .nil))) (by decide +kernel)
private theorem p11850935111 : Nat.Prime 11850935111 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (1163, 1), (8563, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p1163 (.cons p8563 .nil)))))) (by decide +kernel)
private theorem row27214 : Covered 27214 27215 :=
  one (certified_pair (j:=27214) (d:=69) p11850934973 p11850935111 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p7949 : Nat.Prime 7949 :=
  certified_prime (a:=2) (f:=[(2, 2), (1987, 1)]) (.cons p2 (.cons p1987 .nil)) (by decide +kernel)
private theorem p2019047 : Nat.Prime 2019047 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (7949, 1)]) (.cons p2 (.cons p127 (.cons p7949 .nil))) (by decide +kernel)
private theorem p11851805891 : Nat.Prime 11851805891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (587, 1), (2019047, 1)]) (.cons p2 (.cons p5 (.cons p587 (.cons p2019047 .nil)))) (by decide +kernel)
private theorem p9746551 : Nat.Prime 9746551 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 2), (11, 2), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p179 .nil))))) (by decide +kernel)
private theorem p11851806017 : Nat.Prime 11851806017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (19, 1), (9746551, 1)]) (.cons p2 (.cons p19 (.cons p9746551 .nil))) (by decide +kernel)
private theorem row27215 : Covered 27215 27216 :=
  one (certified_pair (j:=27215) (d:=63) p11851805891 p11851806017 (by decide +kernel))
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p2575549 : Nat.Prime 2575549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (2467, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2467 .nil)))) (by decide +kernel)
private theorem p11852676499 : Nat.Prime 11852676499 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (13, 1), (59, 1), (2575549, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p2575549 .nil))))) (by decide +kernel)
private theorem p27436753 : Nat.Prime 27436753 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (7, 1), (43, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p211 .nil))))) (by decide +kernel)
private theorem p11852677297 : Nat.Prime 11852677297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 3), (27436753, 1)]) (.cons p2 (.cons p3 (.cons p27436753 .nil))) (by decide +kernel)
private theorem row27216 : Covered 27216 27217 :=
  one (certified_pair (j:=27216) (d:=399) p11852676499 p11852677297 (by decide +kernel))
private theorem p44777 : Nat.Prime 44777 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (193, 1)]) (.cons p2 (.cons p29 (.cons p193 .nil))) (by decide +kernel)
private theorem p20507867 : Nat.Prime 20507867 :=
  certified_prime (a:=2) (f:=[(2, 1), (229, 1), (44777, 1)]) (.cons p2 (.cons p229 (.cons p44777 .nil))) (by decide +kernel)
private theorem p11853547127 : Nat.Prime 11853547127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 2), (20507867, 1)]) (.cons p2 (.cons p17 (.cons p20507867 .nil))) (by decide +kernel)
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p10639 : Nat.Prime 10639 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p31193549 : Nat.Prime 31193549 :=
  certified_prime (a:=2) (f:=[(2, 2), (733, 1), (10639, 1)]) (.cons p2 (.cons p733 (.cons p10639 .nil))) (by decide +kernel)
private theorem p11853548621 : Nat.Prime 11853548621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (31193549, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31193549 .nil)))) (by decide +kernel)
private theorem row27217 : Covered 27217 27218 :=
  one (certified_pair (j:=27217) (d:=747) p11853547127 p11853548621 (by decide +kernel))
private theorem p20959 : Nat.Prime 20959 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p499 .nil)))) (by decide +kernel)
private theorem p1467131 : Nat.Prime 1467131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (20959, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p20959 .nil)))) (by decide +kernel)
private theorem p5927209241 : Nat.Prime 5927209241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (101, 1), (1467131, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p1467131 .nil)))) (by decide +kernel)
private theorem p11854418483 : Nat.Prime 11854418483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5927209241, 1)]) (.cons p2 (.cons p5927209241 .nil)) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p13470931 : Nat.Prime 13470931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 2), (1237, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1237 .nil))))) (by decide +kernel)
private theorem p11854419281 : Nat.Prime 11854419281 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (5, 1), (11, 1), (13470931, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13470931 .nil)))) (by decide +kernel)
private theorem row27218 : Covered 27218 27219 :=
  one (certified_pair (j:=27218) (d:=399) p11854418483 p11854419281 (by decide +kernel))
private theorem p987940801 : Nat.Prime 987940801 :=
  certified_prime (a:=23) (f:=[(2, 6), (3, 6), (5, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p11855289613 : Nat.Prime 11855289613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (987940801, 1)]) (.cons p2 (.cons p3 (.cons p987940801 .nil))) (by decide +kernel)
private theorem p18817921 : Nat.Prime 18817921 :=
  certified_prime (a:=14) (f:=[(2, 7), (3, 5), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11855290231 : Nat.Prime 11855290231 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (18817921, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p18817921 .nil))))) (by decide +kernel)
private theorem row27219 : Covered 27219 27220 :=
  one (certified_pair (j:=27219) (d:=309) p11855289613 p11855290231 (by decide +kernel))
private theorem p5477 : Nat.Prime 5477 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 2)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p26399 : Nat.Prime 26399 :=
  certified_prime (a:=7) (f:=[(2, 1), (67, 1), (197, 1)]) (.cons p2 (.cons p67 (.cons p197 .nil))) (by decide +kernel)
private theorem p11856160487 : Nat.Prime 11856160487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (41, 1), (5477, 1), (26399, 1)]) (.cons p2 (.cons p41 (.cons p5477 (.cons p26399 .nil)))) (by decide +kernel)
private theorem p1248017 : Nat.Prime 1248017 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (11, 1), (1013, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p11856161501 : Nat.Prime 11856161501 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 3), (19, 1), (1248017, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1248017 .nil)))) (by decide +kernel)
private theorem row27220 : Covered 27220 27221 :=
  one (certified_pair (j:=27220) (d:=507) p11856160487 p11856161501 (by decide +kernel))
private theorem p16901 : Nat.Prime 16901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p11857031759 : Nat.Prime 11857031759 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 2), (13, 1), (223, 1), (16901, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p223 (.cons p16901 .nil))))) (by decide +kernel)
private theorem p18701 : Nat.Prime 18701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2964258109 : Nat.Prime 2964258109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (17, 1), (37, 1), (18701, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p37 (.cons p18701 .nil)))))) (by decide +kernel)
private theorem p11857032437 : Nat.Prime 11857032437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2964258109, 1)]) (.cons p2 (.cons p2964258109 .nil)) (by decide +kernel)
private theorem row27221 : Covered 27221 27222 :=
  one (certified_pair (j:=27221) (d:=339) p11857031759 p11857032437 (by decide +kernel))
private theorem p30319 : Nat.Prime 30319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p163 .nil)))) (by decide +kernel)
private theorem p848933 : Nat.Prime 848933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (30319, 1)]) (.cons p2 (.cons p7 (.cons p30319 .nil))) (by decide +kernel)
private theorem p1697867 : Nat.Prime 1697867 :=
  certified_prime (a:=2) (f:=[(2, 1), (848933, 1)]) (.cons p2 (.cons p848933 .nil)) (by decide +kernel)
private theorem p11857903129 : Nat.Prime 11857903129 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 3), (3, 2), (97, 1), (1697867, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1697867 .nil)))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11857903339 : Nat.Prime 11857903339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (61, 1), (389, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p61 (.cons p389 (.cons p2251 .nil)))))) (by decide +kernel)
private theorem row27222 : Covered 27222 27223 :=
  one (certified_pair (j:=27222) (d:=105) p11857903129 p11857903339 (by decide +kernel))
private theorem p298049 : Nat.Prime 298049 :=
  certified_prime (a:=3) (f:=[(2, 6), (4657, 1)]) (.cons p2 (.cons p4657 .nil)) (by decide +kernel)
private theorem p11858773613 : Nat.Prime 11858773613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 3), (29, 1), (298049, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p298049 .nil)))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p2055247 : Nat.Prime 2055247 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (83, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p4127 .nil)))) (by decide +kernel)
private theorem p11858775191 : Nat.Prime 11858775191 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (577, 1), (2055247, 1)]) (.cons p2 (.cons p5 (.cons p577 (.cons p2055247 .nil)))) (by decide +kernel)
private theorem row27223 : Covered 27223 27224 :=
  one (certified_pair (j:=27223) (d:=789) p11858773613 p11858775191 (by decide +kernel))
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p3901199 : Nat.Prime 3901199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (59, 1), (4723, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p4723 .nil)))) (by decide +kernel)
private theorem p148245563 : Nat.Prime 148245563 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (3901199, 1)]) (.cons p2 (.cons p19 (.cons p3901199 .nil))) (by decide +kernel)
private theorem p11859645041 : Nat.Prime 11859645041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (148245563, 1)]) (.cons p2 (.cons p5 (.cons p148245563 .nil))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20249 : Nat.Prime 20249 :=
  certified_prime (a:=3) (f:=[(2, 3), (2531, 1)]) (.cons p2 (.cons p2531 .nil)) (by decide +kernel)
private theorem p40499 : Nat.Prime 40499 :=
  certified_prime (a:=2) (f:=[(2, 1), (20249, 1)]) (.cons p2 (.cons p20249 .nil)) (by decide +kernel)
private theorem p11859646163 : Nat.Prime 11859646163 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (1609, 1), (40499, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1609 (.cons p40499 .nil))))) (by decide +kernel)
private theorem row27224 : Covered 27224 27225 :=
  one (certified_pair (j:=27224) (d:=561) p11859645041 p11859646163 (by decide +kernel))
private theorem p437819 : Nat.Prime 437819 :=
  certified_prime (a:=6) (f:=[(2, 1), (17, 1), (79, 1), (163, 1)]) (.cons p2 (.cons p17 (.cons p79 (.cons p163 .nil)))) (by decide +kernel)
private theorem p11860516711 : Nat.Prime 11860516711 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (43, 1), (437819, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p437819 .nil)))))) (by decide +kernel)
private theorem p11783 : Nat.Prime 11783 :=
  certified_prime (a:=5) (f:=[(2, 1), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p23567 : Nat.Prime 23567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11783, 1)]) (.cons p2 (.cons p11783 .nil)) (by decide +kernel)
private theorem p11860516957 : Nat.Prime 11860516957 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (2467, 1), (23567, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2467 (.cons p23567 .nil))))) (by decide +kernel)
private theorem row27225 : Covered 27225 27226 :=
  one (certified_pair (j:=27225) (d:=123) p11860516711 p11860516957 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p487481 : Nat.Prime 487481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (1741, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p11861387693 : Nat.Prime 11861387693 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (79, 1), (487481, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p79 (.cons p487481 .nil))))) (by decide +kernel)
private theorem p745343 : Nat.Prime 745343 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (109, 1), (263, 1)]) (.cons p2 (.cons p13 (.cons p109 (.cons p263 .nil)))) (by decide +kernel)
private theorem p11861388503 : Nat.Prime 11861388503 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (73, 1), (109, 1), (745343, 1)]) (.cons p2 (.cons p73 (.cons p109 (.cons p745343 .nil)))) (by decide +kernel)
private theorem row27226 : Covered 27226 27227 :=
  one (certified_pair (j:=27226) (d:=405) p11861387693 p11861388503 (by decide +kernel))
private theorem p741391201 : Nat.Prime 741391201 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (5, 2), (11, 2), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p11862259217 : Nat.Prime 11862259217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (741391201, 1)]) (.cons p2 (.cons p741391201 .nil)) (by decide +kernel)
private theorem p7883 : Nat.Prime 7883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p563 .nil))) (by decide +kernel)
private theorem p11862259571 : Nat.Prime 11862259571 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (37, 1), (83, 1), (7883, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p83 (.cons p7883 .nil)))))) (by decide +kernel)
private theorem row27227 : Covered 27227 27228 :=
  one (certified_pair (j:=27227) (d:=177) p11862259217 p11862259571 (by decide +kernel))
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p661267 : Nat.Prime 661267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2161 .nil)))) (by decide +kernel)
private theorem p395437667 : Nat.Prime 395437667 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (661267, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p661267 .nil)))) (by decide +kernel)
private theorem p11863130011 : Nat.Prime 11863130011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (395437667, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p395437667 .nil)))) (by decide +kernel)
private theorem p4374311 : Nat.Prime 4374311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (61, 1), (71, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p71 (.cons p101 .nil))))) (by decide +kernel)
private theorem p11863131433 : Nat.Prime 11863131433 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (113, 1), (4374311, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p4374311 .nil)))) (by decide +kernel)
private theorem row27228 : Covered 27228 27229 :=
  one (certified_pair (j:=27228) (d:=711) p11863130011 p11863131433 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p7559 : Nat.Prime 7559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p51582617 : Nat.Prime 51582617 :=
  certified_prime (a:=3) (f:=[(2, 3), (853, 1), (7559, 1)]) (.cons p2 (.cons p853 (.cons p7559 .nil))) (by decide +kernel)
private theorem p11864001911 : Nat.Prime 11864001911 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (23, 1), (51582617, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p51582617 .nil)))) (by decide +kernel)
private theorem p2966000563 : Nat.Prime 2966000563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (2749, 1), (8563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2749 (.cons p8563 .nil))))) (by decide +kernel)
private theorem p11864002253 : Nat.Prime 11864002253 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2966000563, 1)]) (.cons p2 (.cons p2966000563 .nil)) (by decide +kernel)
private theorem row27229 : Covered 27229 27230 :=
  one (certified_pair (j:=27229) (d:=171) p11864001911 p11864002253 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p197893 : Nat.Prime 197893 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p239 .nil)))) (by decide +kernel)
private theorem p11864872709 : Nat.Prime 11864872709 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (13, 1), (1153, 1), (197893, 1)]) (.cons p2 (.cons p13 (.cons p1153 (.cons p197893 .nil)))) (by decide +kernel)
private theorem p19483 : Nat.Prime 19483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p191 .nil)))) (by decide +kernel)
private theorem p43499 : Nat.Prime 43499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p239 .nil)))) (by decide +kernel)
private theorem p11864874239 : Nat.Prime 11864874239 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (19483, 1), (43499, 1)]) (.cons p2 (.cons p7 (.cons p19483 (.cons p43499 .nil)))) (by decide +kernel)
private theorem row27230 : Covered 27230 27231 :=
  one (certified_pair (j:=27230) (d:=765) p11864872709 p11864874239 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p14683 : Nat.Prime 14683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p2447 .nil))) (by decide +kernel)
private theorem p8105017 : Nat.Prime 8105017 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (14683, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p14683 .nil)))) (by decide +kernel)
private theorem p11865744889 : Nat.Prime 11865744889 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (61, 1), (8105017, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p8105017 .nil)))) (by decide +kernel)
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p14423 : Nat.Prime 14423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7211, 1)]) (.cons p2 (.cons p7211 .nil)) (by decide +kernel)
private theorem p23826797 : Nat.Prime 23826797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (59, 1), (14423, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p14423 .nil)))) (by decide +kernel)
private theorem p11865744907 : Nat.Prime 11865744907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (23826797, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p23826797 .nil)))) (by decide +kernel)
private theorem row27231 : Covered 27231 27232 :=
  one (certified_pair (j:=27231) (d:=9) p11865744889 p11865744907 (by decide +kernel))
private theorem p4229 : Nat.Prime 4229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p151 .nil))) (by decide +kernel)
private theorem p11866616291 : Nat.Prime 11866616291 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (277, 1), (1013, 1), (4229, 1)]) (.cons p2 (.cons p5 (.cons p277 (.cons p1013 (.cons p4229 .nil))))) (by decide +kernel)
private theorem p8731 : Nat.Prime 8731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5309 : Nat.Prime 5309 :=
  certified_prime (a:=2) (f:=[(2, 2), (1327, 1)]) (.cons p2 (.cons p1327 .nil)) (by decide +kernel)
private theorem p42473 : Nat.Prime 42473 :=
  certified_prime (a:=3) (f:=[(2, 3), (5309, 1)]) (.cons p2 (.cons p5309 .nil)) (by decide +kernel)
private theorem p11866616417 : Nat.Prime 11866616417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (8731, 1), (42473, 1)]) (.cons p2 (.cons p8731 (.cons p42473 .nil))) (by decide +kernel)
private theorem row27232 : Covered 27232 27233 :=
  one (certified_pair (j:=27232) (d:=63) p11866616291 p11866616417 (by decide +kernel))
private theorem p1399 : Nat.Prime 1399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p425297 : Nat.Prime 425297 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (1399, 1)]) (.cons p2 (.cons p19 (.cons p1399 .nil))) (by decide +kernel)
private theorem p92714747 : Nat.Prime 92714747 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (425297, 1)]) (.cons p2 (.cons p109 (.cons p425297 .nil))) (by decide +kernel)
private theorem p11867487617 : Nat.Prime 11867487617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (92714747, 1)]) (.cons p2 (.cons p92714747 .nil)) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p9643 : Nat.Prime 9643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p5265079 : Nat.Prime 5265079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (9643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p9643 .nil))))) (by decide +kernel)
private theorem p11867488067 : Nat.Prime 11867488067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (23, 1), (5265079, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p5265079 .nil)))) (by decide +kernel)
private theorem row27233 : Covered 27233 27234 :=
  one (certified_pair (j:=27233) (d:=225) p11867487617 p11867488067 (by decide +kernel))
private theorem p12211 : Nat.Prime 12211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p11868359341 : Nat.Prime 11868359341 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (97, 1), (167, 1), (12211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p167 (.cons p12211 .nil)))))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p19980403 : Nat.Prime 19980403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (127, 1), (2017, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 (.cons p2017 .nil))))) (by decide +kernel)
private theorem p11868359383 : Nat.Prime 11868359383 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (19980403, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19980403 .nil)))) (by decide +kernel)
private theorem row27234 : Covered 27234 27235 :=
  one (certified_pair (j:=27234) (d:=21) p11868359341 p11868359383 (by decide +kernel))
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1012733 : Nat.Prime 1012733 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (5167, 1)]) (.cons p2 (.cons p7 (.cons p5167 .nil))) (by decide +kernel)
private theorem p11869230761 : Nat.Prime 11869230761 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (293, 1), (1012733, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p1012733 .nil)))) (by decide +kernel)
private theorem p5237 : Nat.Prime 5237 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p14717 : Nat.Prime 14717 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (283, 1)]) (.cons p2 (.cons p13 (.cons p283 .nil))) (by decide +kernel)
private theorem p11869231067 : Nat.Prime 11869231067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (5237, 1), (14717, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p5237 (.cons p14717 .nil))))) (by decide +kernel)
private theorem row27235 : Covered 27235 27236 :=
  one (certified_pair (j:=27235) (d:=153) p11869230761 p11869231067 (by decide +kernel))
private theorem p70141 : Nat.Prime 70141 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p167 .nil))))) (by decide +kernel)
private theorem p211966103 : Nat.Prime 211966103 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1), (70141, 1)]) (.cons p2 (.cons p1511 (.cons p70141 .nil))) (by decide +kernel)
private theorem p11870101769 : Nat.Prime 11870101769 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (211966103, 1)]) (.cons p2 (.cons p7 (.cons p211966103 .nil))) (by decide +kernel)
private theorem p7043 : Nat.Prime 7043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p503 .nil))) (by decide +kernel)
private theorem p211966129 : Nat.Prime 211966129 :=
  certified_prime (a:=26) (f:=[(2, 4), (3, 2), (11, 1), (19, 1), (7043, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p7043 .nil))))) (by decide +kernel)
private theorem p5935051613 : Nat.Prime 5935051613 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (7, 1), (211966129, 1)]) (.cons p2 (.cons p7 (.cons p211966129 .nil))) (by decide +kernel)
private theorem p11870103227 : Nat.Prime 11870103227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5935051613, 1)]) (.cons p2 (.cons p5935051613 .nil)) (by decide +kernel)
private theorem row27236 : Covered 27236 27237 :=
  one (certified_pair (j:=27236) (d:=729) p11870101769 p11870103227 (by decide +kernel))
private theorem p18757 : Nat.Prime 18757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (521, 1)]) (.cons p2 (.cons p3 (.cons p521 .nil))) (by decide +kernel)
private theorem p337627 : Nat.Prime 337627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (18757, 1)]) (.cons p2 (.cons p3 (.cons p18757 .nil))) (by decide +kernel)
private theorem p1350509 : Nat.Prime 1350509 :=
  certified_prime (a:=2) (f:=[(2, 2), (337627, 1)]) (.cons p2 (.cons p337627 .nil)) (by decide +kernel)
private theorem p11870974111 : Nat.Prime 11870974111 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (293, 1), (1350509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 (.cons p1350509 .nil))))) (by decide +kernel)
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p11870974117 : Nat.Prime 11870974117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 4), (6053, 2)]) (.cons p2 (.cons p3 (.cons p6053 .nil))) (by decide +kernel)
private theorem row27237 : Covered 27237 27238 :=
  one (certified_pair (j:=27237) (d:=3) p11870974111 p11870974117 (by decide +kernel))
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p5573 : Nat.Prime 5573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (199, 1)]) (.cons p2 (.cons p7 (.cons p199 .nil))) (by decide +kernel)
private theorem p668761 : Nat.Prime 668761 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (5573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5573 .nil)))) (by decide +kernel)
private theorem p11871845273 : Nat.Prime 11871845273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (317, 1), (668761, 1)]) (.cons p2 (.cons p7 (.cons p317 (.cons p668761 .nil)))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p11871846251 : Nat.Prime 11871846251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 4), (11, 1), (443, 1), (1949, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p443 (.cons p1949 .nil))))) (by decide +kernel)
private theorem row27238 : Covered 27238 27239 :=
  one (certified_pair (j:=27238) (d:=489) p11871845273 p11871846251 (by decide +kernel))
private theorem p30091 : Nat.Prime 30091 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p59 .nil))))) (by decide +kernel)
private theorem p1203641 : Nat.Prime 1203641 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (30091, 1)]) (.cons p2 (.cons p5 (.cons p30091 .nil))) (by decide +kernel)
private theorem p7221847 : Nat.Prime 7221847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1203641, 1)]) (.cons p2 (.cons p3 (.cons p1203641 .nil))) (by decide +kernel)
private theorem p43331083 : Nat.Prime 43331083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7221847, 1)]) (.cons p2 (.cons p3 (.cons p7221847 .nil))) (by decide +kernel)
private theorem p11872716743 : Nat.Prime 11872716743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (137, 1), (43331083, 1)]) (.cons p2 (.cons p137 (.cons p43331083 .nil))) (by decide +kernel)
private theorem p24109 : Nat.Prime 24109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p24623 : Nat.Prime 24623 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (947, 1)]) (.cons p2 (.cons p13 (.cons p947 .nil))) (by decide +kernel)
private theorem p11872718141 : Nat.Prime 11872718141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (24109, 1), (24623, 1)]) (.cons p2 (.cons p5 (.cons p24109 (.cons p24623 .nil)))) (by decide +kernel)
private theorem row27239 : Covered 27239 27240 :=
  one (certified_pair (j:=27239) (d:=699) p11872716743 p11872718141 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p128377 : Nat.Prime 128377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1783, 1)]) (.cons p2 (.cons p3 (.cons p1783 .nil))) (by decide +kernel)
private theorem p11873588731 : Nat.Prime 11873588731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (3083, 1), (128377, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3083 (.cons p128377 .nil))))) (by decide +kernel)
private theorem p11873589577 : Nat.Prime 11873589577 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (71, 1), (73, 1), (1801, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p71 (.cons p73 (.cons p1801 .nil)))))) (by decide +kernel)
private theorem row27240 : Covered 27240 27241 :=
  one (certified_pair (j:=27240) (d:=423) p11873588731 p11873589577 (by decide +kernel))
private theorem p1621751 : Nat.Prime 1621751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (13, 1), (499, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p499 .nil)))) (by decide +kernel)
private theorem p11874460823 : Nat.Prime 11874460823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (523, 1), (1621751, 1)]) (.cons p2 (.cons p7 (.cons p523 (.cons p1621751 .nil)))) (by decide +kernel)
private theorem p53377 : Nat.Prime 53377 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p269874113 : Nat.Prime 269874113 :=
  certified_prime (a:=3) (f:=[(2, 6), (79, 1), (53377, 1)]) (.cons p2 (.cons p79 (.cons p53377 .nil))) (by decide +kernel)
private theorem p11874460973 : Nat.Prime 11874460973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (269874113, 1)]) (.cons p2 (.cons p11 (.cons p269874113 .nil))) (by decide +kernel)
private theorem row27241 : Covered 27241 27242 :=
  one (certified_pair (j:=27241) (d:=75) p11874460823 p11874460973 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p19278137 : Nat.Prime 19278137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (229, 1), (619, 1)]) (.cons p2 (.cons p17 (.cons p229 (.cons p619 .nil)))) (by decide +kernel)
private theorem p848238029 : Nat.Prime 848238029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19278137, 1)]) (.cons p2 (.cons p11 (.cons p19278137 .nil))) (by decide +kernel)
private theorem p11875332407 : Nat.Prime 11875332407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (848238029, 1)]) (.cons p2 (.cons p7 (.cons p848238029 .nil))) (by decide +kernel)
private theorem p30829 : Nat.Prime 30829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 .nil)))) (by decide +kernel)
private theorem p5549221 : Nat.Prime 5549221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (30829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p30829 .nil)))) (by decide +kernel)
private theorem p11875332941 : Nat.Prime 11875332941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (107, 1), (5549221, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p5549221 .nil)))) (by decide +kernel)
private theorem row27242 : Covered 27242 27243 :=
  one (certified_pair (j:=27242) (d:=267) p11875332407 p11875332941 (by decide +kernel))
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17672923 : Nat.Prime 17672923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (757, 1), (1297, 1)]) (.cons p2 (.cons p3 (.cons p757 (.cons p1297 .nil)))) (by decide +kernel)
private theorem p11876204257 : Nat.Prime 11876204257 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (17672923, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17672923 .nil)))) (by decide +kernel)
private theorem p4691 : Nat.Prime 4691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1979367451 : Nat.Prime 1979367451 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (29, 1), (97, 1), (4691, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p97 (.cons p4691 .nil)))))) (by decide +kernel)
private theorem p11876204707 : Nat.Prime 11876204707 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1979367451, 1)]) (.cons p2 (.cons p3 (.cons p1979367451 .nil))) (by decide +kernel)
private theorem row27243 : Covered 27243 27244 :=
  one (certified_pair (j:=27243) (d:=225) p11876204257 p11876204707 (by decide +kernel))
private theorem p148463449 : Nat.Prime 148463449 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (17, 1), (227, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p227 (.cons p229 .nil)))))) (by decide +kernel)
private theorem p5938537961 : Nat.Prime 5938537961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (148463449, 1)]) (.cons p2 (.cons p5 (.cons p148463449 .nil))) (by decide +kernel)
private theorem p11877075923 : Nat.Prime 11877075923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5938537961, 1)]) (.cons p2 (.cons p5938537961 .nil)) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p17167 : Nat.Prime 17167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p2861 .nil))) (by decide +kernel)
private theorem p68669 : Nat.Prime 68669 :=
  certified_prime (a:=2) (f:=[(2, 2), (17167, 1)]) (.cons p2 (.cons p17167 .nil)) (by decide +kernel)
private theorem p137339 : Nat.Prime 137339 :=
  certified_prime (a:=2) (f:=[(2, 1), (68669, 1)]) (.cons p2 (.cons p68669 .nil)) (by decide +kernel)
private theorem p11877076721 : Nat.Prime 11877076721 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (23, 1), (47, 1), (137339, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p47 (.cons p137339 .nil))))) (by decide +kernel)
private theorem row27244 : Covered 27244 27245 :=
  one (certified_pair (j:=27244) (d:=399) p11877075923 p11877076721 (by decide +kernel))
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p21529 : Nat.Prime 21529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p86117 : Nat.Prime 86117 :=
  certified_prime (a:=2) (f:=[(2, 2), (21529, 1)]) (.cons p2 (.cons p21529 .nil)) (by decide +kernel)
private theorem p7233829 : Nat.Prime 7233829 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (86117, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p86117 .nil)))) (by decide +kernel)
private theorem p11877947219 : Nat.Prime 11877947219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (821, 1), (7233829, 1)]) (.cons p2 (.cons p821 (.cons p7233829 .nil))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p17264461 : Nat.Prime 17264461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (167, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p167 (.cons p1723 .nil))))) (by decide +kernel)
private theorem p11877949169 : Nat.Prime 11877949169 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (43, 1), (17264461, 1)]) (.cons p2 (.cons p43 (.cons p17264461 .nil))) (by decide +kernel)
private theorem row27245 : Covered 27245 27246 :=
  one (certified_pair (j:=27245) (d:=975) p11877947219 p11877949169 (by decide +kernel))
private theorem p7527769 : Nat.Prime 7527769 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (83, 1), (3779, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p3779 .nil)))) (by decide +kernel)
private theorem p11878819483 : Nat.Prime 11878819483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (263, 1), (7527769, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p7527769 .nil)))) (by decide +kernel)
private theorem p12743 : Nat.Prime 12743 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p277 .nil))) (by decide +kernel)
private theorem p11878820713 : Nat.Prime 11878820713 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (11, 2), (107, 1), (12743, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 (.cons p12743 .nil))))) (by decide +kernel)
private theorem row27246 : Covered 27246 27247 :=
  one (certified_pair (j:=27246) (d:=615) p11878819483 p11878820713 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p339071 : Nat.Prime 339071 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (41, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p827 .nil)))) (by decide +kernel)
private theorem p11879691557 : Nat.Prime 11879691557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (461, 1), (339071, 1)]) (.cons p2 (.cons p19 (.cons p461 (.cons p339071 .nil)))) (by decide +kernel)
private theorem p67079 : Nat.Prime 67079 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (3049, 1)]) (.cons p2 (.cons p11 (.cons p3049 .nil))) (by decide +kernel)
private theorem p7378691 : Nat.Prime 7378691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (67079, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67079 .nil)))) (by decide +kernel)
private theorem p11879692511 : Nat.Prime 11879692511 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (23, 1), (7378691, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p7378691 .nil))))) (by decide +kernel)
private theorem row27247 : Covered 27247 27248 :=
  one (certified_pair (j:=27247) (d:=477) p11879691557 p11879692511 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p11880563993 : Nat.Prime 11880563993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (419, 2), (769, 1)]) (.cons p2 (.cons p11 (.cons p419 (.cons p769 .nil)))) (by decide +kernel)
private theorem p24246049 : Nat.Prime 24246049 :=
  certified_prime (a:=29) (f:=[(2, 5), (3, 1), (23, 1), (79, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 (.cons p139 .nil))))) (by decide +kernel)
private theorem p11880564011 : Nat.Prime 11880564011 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (24246049, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p24246049 .nil)))) (by decide +kernel)
private theorem row27248 : Covered 27248 27249 :=
  one (certified_pair (j:=27248) (d:=9) p11880563993 p11880564011 (by decide +kernel))
private theorem p15619 : Nat.Prime 15619 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 .nil)))) (by decide +kernel)
private theorem p123764957 : Nat.Prime 123764957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (283, 1), (15619, 1)]) (.cons p2 (.cons p7 (.cons p283 (.cons p15619 .nil)))) (by decide +kernel)
private theorem p11881435873 : Nat.Prime 11881435873 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (123764957, 1)]) (.cons p2 (.cons p3 (.cons p123764957 .nil))) (by decide +kernel)
private theorem p18169 : Nat.Prime 18169 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p44005319 : Nat.Prime 44005319 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (173, 1), (18169, 1)]) (.cons p2 (.cons p7 (.cons p173 (.cons p18169 .nil)))) (by decide +kernel)
private theorem p11881436131 : Nat.Prime 11881436131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (44005319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p44005319 .nil)))) (by decide +kernel)
private theorem row27249 : Covered 27249 27250 :=
  one (certified_pair (j:=27249) (d:=129) p11881435873 p11881436131 (by decide +kernel))
private theorem p4027 : Nat.Prime 4027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p11882307821 : Nat.Prime 11882307821 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (5, 1), (43, 1), (47, 1), (73, 1), (4027, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p47 (.cons p73 (.cons p4027 .nil)))))) (by decide +kernel)
private theorem p13627 : Nat.Prime 13627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (757, 1)]) (.cons p2 (.cons p3 (.cons p757 .nil))) (by decide +kernel)
private theorem p47912533 : Nat.Prime 47912533 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (293, 1), (13627, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p13627 .nil)))) (by decide +kernel)
private theorem p191650133 : Nat.Prime 191650133 :=
  certified_prime (a:=2) (f:=[(2, 2), (47912533, 1)]) (.cons p2 (.cons p47912533 .nil)) (by decide +kernel)
private theorem p11882308247 : Nat.Prime 11882308247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (31, 1), (191650133, 1)]) (.cons p2 (.cons p31 (.cons p191650133 .nil))) (by decide +kernel)
private theorem row27250 : Covered 27250 27251 :=
  one (certified_pair (j:=27250) (d:=213) p11882307821 p11882308247 (by decide +kernel))
private theorem p536923 : Nat.Prime 536923 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (61, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p163 .nil)))) (by decide +kernel)
private theorem p11883179837 : Nat.Prime 11883179837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (503, 1), (536923, 1)]) (.cons p2 (.cons p11 (.cons p503 (.cons p536923 .nil)))) (by decide +kernel)
private theorem p8750501 : Nat.Prime 8750501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 (.cons p43 .nil))))) (by decide +kernel)
private theorem p11883180359 : Nat.Prime 11883180359 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (97, 1), (8750501, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p8750501 .nil)))) (by decide +kernel)
private theorem row27251 : Covered 27251 27252 :=
  one (certified_pair (j:=27251) (d:=261) p11883179837 p11883180359 (by decide +kernel))
private theorem p110609 : Nat.Prime 110609 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (223, 1)]) (.cons p2 (.cons p31 (.cons p223 .nil))) (by decide +kernel)
private theorem p11884052179 : Nat.Prime 11884052179 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (127, 1), (110609, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p127 (.cons p110609 .nil))))) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p30517 : Nat.Prime 30517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p2543 .nil))) (by decide +kernel)
private theorem p11884052209 : Nat.Prime 11884052209 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (61, 1), (30517, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p61 (.cons p30517 .nil)))))) (by decide +kernel)
private theorem row27252 : Covered 27252 27253 :=
  one (certified_pair (j:=27252) (d:=15) p11884052179 p11884052209 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p594246173 : Nat.Prime 594246173 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (2687, 1), (4253, 1)]) (.cons p2 (.cons p13 (.cons p2687 (.cons p4253 .nil)))) (by decide +kernel)
private theorem p11884923461 : Nat.Prime 11884923461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (594246173, 1)]) (.cons p2 (.cons p5 (.cons p594246173 .nil))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p11884925183 : Nat.Prime 11884925183 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (17, 1), (19, 1), (269, 1), (5261, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p19 (.cons p269 (.cons p5261 .nil)))))) (by decide +kernel)
private theorem row27253 : Covered 27253 27254 :=
  one (certified_pair (j:=27253) (d:=861) p11884923461 p11884925183 (by decide +kernel))
private theorem p1500353 : Nat.Prime 1500353 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (17, 1), (197, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p197 .nil)))) (by decide +kernel)
private theorem p11885796467 : Nat.Prime 11885796467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (233, 1), (1500353, 1)]) (.cons p2 (.cons p17 (.cons p233 (.cons p1500353 .nil)))) (by decide +kernel)
private theorem p13711 : Nat.Prime 13711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p457 .nil)))) (by decide +kernel)
private theorem p2467981 : Nat.Prime 2467981 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13711, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13711 .nil)))) (by decide +kernel)
private theorem p11885796497 : Nat.Prime 11885796497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (43, 1), (2467981, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p2467981 .nil)))) (by decide +kernel)
private theorem row27254 : Covered 27254 27255 :=
  one (certified_pair (j:=27254) (d:=15) p11885796467 p11885796497 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p114967 : Nat.Prime 114967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (2129, 1)]) (.cons p2 (.cons p3 (.cons p2129 .nil))) (by decide +kernel)
private theorem p990555673 : Nat.Prime 990555673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (359, 1), (114967, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p114967 .nil)))) (by decide +kernel)
private theorem p11886668077 : Nat.Prime 11886668077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (990555673, 1)]) (.cons p2 (.cons p3 (.cons p990555673 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p16421 : Nat.Prime 16421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p821 .nil))) (by decide +kernel)
private theorem p11886669271 : Nat.Prime 11886669271 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (383, 1), (16421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p383 (.cons p16421 .nil)))))) (by decide +kernel)
private theorem row27255 : Covered 27255 27256 :=
  one (certified_pair (j:=27255) (d:=597) p11886668077 p11886669271 (by decide +kernel))
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p114303271 : Nat.Prime 114303271 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (941, 1), (4049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p941 (.cons p4049 .nil))))) (by decide +kernel)
private theorem p5943770093 : Nat.Prime 5943770093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (114303271, 1)]) (.cons p2 (.cons p13 (.cons p114303271 .nil))) (by decide +kernel)
private theorem p11887540187 : Nat.Prime 11887540187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5943770093, 1)]) (.cons p2 (.cons p5943770093 .nil)) (by decide +kernel)
private theorem p595807 : Nat.Prime 595807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (199, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p499 .nil)))) (by decide +kernel)
private theorem p34556807 : Nat.Prime 34556807 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (595807, 1)]) (.cons p2 (.cons p29 (.cons p595807 .nil))) (by decide +kernel)
private theorem p11887541609 : Nat.Prime 11887541609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (43, 1), (34556807, 1)]) (.cons p2 (.cons p43 (.cons p34556807 .nil))) (by decide +kernel)
private theorem row27256 : Covered 27256 27257 :=
  one (certified_pair (j:=27256) (d:=711) p11887540187 p11887541609 (by decide +kernel))
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p540382399 : Nat.Prime 540382399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4957, 1), (18169, 1)]) (.cons p2 (.cons p3 (.cons p4957 (.cons p18169 .nil)))) (by decide +kernel)
private theorem p11888412779 : Nat.Prime 11888412779 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (540382399, 1)]) (.cons p2 (.cons p11 (.cons p540382399 .nil))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p11149 : Nat.Prime 11149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p929 .nil))) (by decide +kernel)
private theorem p1003411 : Nat.Prime 1003411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11149 .nil)))) (by decide +kernel)
private theorem p11888413529 : Nat.Prime 11888413529 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1481, 1), (1003411, 1)]) (.cons p2 (.cons p1481 (.cons p1003411 .nil))) (by decide +kernel)
private theorem row27257 : Covered 27257 27258 :=
  one (certified_pair (j:=27257) (d:=375) p11888412779 p11888413529 (by decide +kernel))
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p79657 : Nat.Prime 79657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3319, 1)]) (.cons p2 (.cons p3 (.cons p3319 .nil))) (by decide +kernel)
private theorem p11889285193 : Nat.Prime 11889285193 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 3), (691, 1), (79657, 1)]) (.cons p2 (.cons p3 (.cons p691 (.cons p79657 .nil)))) (by decide +kernel)
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p53927 : Nat.Prime 53927 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (457, 1)]) (.cons p2 (.cons p59 (.cons p457 .nil))) (by decide +kernel)
private theorem p11889285691 : Nat.Prime 11889285691 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7349, 1), (53927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7349 (.cons p53927 .nil))))) (by decide +kernel)
private theorem row27258 : Covered 27258 27259 :=
  one (certified_pair (j:=27258) (d:=249) p11889285193 p11889285691 (by decide +kernel))
private theorem p9851 : Nat.Prime 9851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (197, 1)]) (.cons p2 (.cons p5 (.cons p197 .nil))) (by decide +kernel)
private theorem p16746701 : Nat.Prime 16746701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (9851, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p9851 .nil)))) (by decide +kernel)
private theorem p11890157711 : Nat.Prime 11890157711 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (71, 1), (16746701, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p16746701 .nil)))) (by decide +kernel)
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p50599 : Nat.Prime 50599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p11890157813 : Nat.Prime 11890157813 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (4519, 1), (50599, 1)]) (.cons p2 (.cons p13 (.cons p4519 (.cons p50599 .nil)))) (by decide +kernel)
private theorem row27259 : Covered 27259 27260 :=
  one (certified_pair (j:=27259) (d:=51) p11890157711 p11890157813 (by decide +kernel))
private theorem p10394257 : Nat.Prime 10394257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (83, 1), (2609, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p2609 .nil)))) (by decide +kernel)
private theorem p11891030009 : Nat.Prime 11891030009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (10394257, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p10394257 .nil)))) (by decide +kernel)
private theorem p8677 : Nat.Prime 8677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p13177 : Nat.Prime 13177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p5945515109 : Nat.Prime 5945515109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (8677, 1), (13177, 1)]) (.cons p2 (.cons p13 (.cons p8677 (.cons p13177 .nil)))) (by decide +kernel)
private theorem p11891030219 : Nat.Prime 11891030219 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5945515109, 1)]) (.cons p2 (.cons p5945515109 .nil)) (by decide +kernel)
private theorem row27260 : Covered 27260 27261 :=
  one (certified_pair (j:=27260) (d:=105) p11891030009 p11891030219 (by decide +kernel))
private theorem p15361 : Nat.Prime 15361 :=
  certified_prime (a:=7) (f:=[(2, 10), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11891902483 : Nat.Prime 11891902483 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (41, 1), (1049, 1), (15361, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1049 (.cons p15361 .nil))))) (by decide +kernel)
private theorem p18253 : Nat.Prime 18253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11891902513 : Nat.Prime 11891902513 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (7, 2), (277, 1), (18253, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p277 (.cons p18253 .nil))))) (by decide +kernel)
private theorem row27261 : Covered 27261 27262 :=
  one (certified_pair (j:=27261) (d:=15) p11891902483 p11891902513 (by decide +kernel))
private theorem p28513 : Nat.Prime 28513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p11892772301 : Nat.Prime 11892772301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (43, 1), (97, 1), (28513, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p97 (.cons p28513 .nil))))) (by decide +kernel)
private theorem p38791 : Nat.Prime 38791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p431 .nil)))) (by decide +kernel)
private theorem p11892777527 : Nat.Prime 11892777527 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (61, 1), (359, 1), (38791, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p359 (.cons p38791 .nil))))) (by decide +kernel)
private theorem row27262 : Covered 27262 27263 :=
  one (certified_pair (j:=27262) (d:=2613) p11892772301 p11892777527 (by decide +kernel))
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p7583 : Nat.Prime 7583 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (223, 1)]) (.cons p2 (.cons p17 (.cons p223 .nil))) (by decide +kernel)
private theorem p11893647347 : Nat.Prime 11893647347 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (4871, 1), (7583, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p4871 (.cons p7583 .nil))))) (by decide +kernel)
private theorem p10357 : Nat.Prime 10357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p11893647377 : Nat.Prime 11893647377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 1), (5521, 1), (10357, 1)]) (.cons p2 (.cons p13 (.cons p5521 (.cons p10357 .nil)))) (by decide +kernel)
private theorem row27263 : Covered 27263 27264 :=
  one (certified_pair (j:=27263) (d:=15) p11893647347 p11893647377 (by decide +kernel))
private theorem p396483991 : Nat.Prime 396483991 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (5, 1), (7, 3), (53, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p727 .nil)))))) (by decide +kernel)
private theorem p11894519731 : Nat.Prime 11894519731 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (396483991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p396483991 .nil)))) (by decide +kernel)
private theorem p4093 : Nat.Prime 4093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11894519953 : Nat.Prime 11894519953 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 4), (3, 3), (7, 1), (31, 2), (4093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p4093 .nil))))) (by decide +kernel)
private theorem row27264 : Covered 27264 27265 :=
  one (certified_pair (j:=27264) (d:=111) p11894519731 p11894519953 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p11895391577 : Nat.Prime 11895391577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (113, 1), (1601, 1), (8219, 1)]) (.cons p2 (.cons p113 (.cons p1601 (.cons p8219 .nil)))) (by decide +kernel)
private theorem p168109 : Nat.Prime 168109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (14009, 1)]) (.cons p2 (.cons p3 (.cons p14009 .nil))) (by decide +kernel)
private theorem p41018597 : Nat.Prime 41018597 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (168109, 1)]) (.cons p2 (.cons p61 (.cons p168109 .nil))) (by decide +kernel)
private theorem p11895393131 : Nat.Prime 11895393131 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (41018597, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p41018597 .nil)))) (by decide +kernel)
private theorem row27265 : Covered 27265 27266 :=
  one (certified_pair (j:=27265) (d:=777) p11895391577 p11895393131 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p15767 : Nat.Prime 15767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7883, 1)]) (.cons p2 (.cons p7883 .nil)) (by decide +kernel)
private theorem p160760333 : Nat.Prime 160760333 :=
  certified_prime (a:=2) (f:=[(2, 2), (2549, 1), (15767, 1)]) (.cons p2 (.cons p2549 (.cons p15767 .nil))) (by decide +kernel)
private theorem p11896264643 : Nat.Prime 11896264643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (37, 1), (160760333, 1)]) (.cons p2 (.cons p37 (.cons p160760333 .nil))) (by decide +kernel)
private theorem p777737 : Nat.Prime 777737 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (1451, 1)]) (.cons p2 (.cons p67 (.cons p1451 .nil))) (by decide +kernel)
private theorem p11896265153 : Nat.Prime 11896265153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (239, 1), (777737, 1)]) (.cons p2 (.cons p239 (.cons p777737 .nil))) (by decide +kernel)
private theorem row27266 : Covered 27266 27267 :=
  one (certified_pair (j:=27266) (d:=255) p11896264643 p11896265153 (by decide +kernel))
private theorem p33427 : Nat.Prime 33427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (619, 1)]) (.cons p2 (.cons p3 (.cons p619 .nil))) (by decide +kernel)
private theorem p11897137279 : Nat.Prime 11897137279 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (13, 3), (33427, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p33427 .nil)))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p11897137669 : Nat.Prime 11897137669 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (109, 1), (457, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 (.cons p457 (.cons p1531 .nil)))))) (by decide +kernel)
private theorem row27267 : Covered 27267 27268 :=
  one (certified_pair (j:=27267) (d:=195) p11897137279 p11897137669 (by decide +kernel))
private theorem p25873 : Nat.Prime 25873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11898009527 : Nat.Prime 11898009527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (769, 1), (25873, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p769 (.cons p25873 .nil))))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p14097169 : Nat.Prime 14097169 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 2), (223, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p439 .nil)))) (by decide +kernel)
private theorem p11898010637 : Nat.Prime 11898010637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (211, 1), (14097169, 1)]) (.cons p2 (.cons p211 (.cons p14097169 .nil))) (by decide +kernel)
private theorem row27268 : Covered 27268 27269 :=
  one (certified_pair (j:=27268) (d:=555) p11898009527 p11898010637 (by decide +kernel))
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p17294887 : Nat.Prime 17294887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (317, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p317 (.cons p433 .nil))))) (by decide +kernel)
private theorem p11898882257 : Nat.Prime 11898882257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (43, 1), (17294887, 1)]) (.cons p2 (.cons p43 (.cons p17294887 .nil))) (by decide +kernel)
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p25037 : Nat.Prime 25037 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (569, 1)]) (.cons p2 (.cons p11 (.cons p569 .nil))) (by decide +kernel)
private theorem p150223 : Nat.Prime 150223 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (25037, 1)]) (.cons p2 (.cons p3 (.cons p25037 .nil))) (by decide +kernel)
private theorem p600893 : Nat.Prime 600893 :=
  certified_prime (a:=2) (f:=[(2, 2), (150223, 1)]) (.cons p2 (.cons p150223 .nil)) (by decide +kernel)
private theorem p11898883187 : Nat.Prime 11898883187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (9901, 1), (600893, 1)]) (.cons p2 (.cons p9901 (.cons p600893 .nil))) (by decide +kernel)
private theorem row27269 : Covered 27269 27270 :=
  one (certified_pair (j:=27269) (d:=465) p11898882257 p11898883187 (by decide +kernel))
private theorem p12329 : Nat.Prime 12329 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p11268707 : Nat.Prime 11268707 :=
  certified_prime (a:=2) (f:=[(2, 1), (457, 1), (12329, 1)]) (.cons p2 (.cons p457 (.cons p12329 .nil))) (by decide +kernel)
private theorem p1983292433 : Nat.Prime 1983292433 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (11268707, 1)]) (.cons p2 (.cons p11 (.cons p11268707 .nil))) (by decide +kernel)
private theorem p11899754599 : Nat.Prime 11899754599 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1983292433, 1)]) (.cons p2 (.cons p3 (.cons p1983292433 .nil))) (by decide +kernel)
private theorem p14783 : Nat.Prime 14783 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (389, 1)]) (.cons p2 (.cons p19 (.cons p389 .nil))) (by decide +kernel)
private theorem p384359 : Nat.Prime 384359 :=
  certified_prime (a:=17) (f:=[(2, 1), (13, 1), (14783, 1)]) (.cons p2 (.cons p13 (.cons p14783 .nil))) (by decide +kernel)
private theorem p7687181 : Nat.Prime 7687181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (384359, 1)]) (.cons p2 (.cons p5 (.cons p384359 .nil))) (by decide +kernel)
private theorem p11899756189 : Nat.Prime 11899756189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (43, 1), (7687181, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p7687181 .nil)))) (by decide +kernel)
private theorem row27270 : Covered 27270 27271 :=
  one (certified_pair (j:=27270) (d:=795) p11899754599 p11899756189 (by decide +kernel))
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p1855993 : Nat.Prime 1855993 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (4549, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4549 .nil)))) (by decide +kernel)
private theorem p11900627117 : Nat.Prime 11900627117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (229, 1), (1855993, 1)]) (.cons p2 (.cons p7 (.cons p229 (.cons p1855993 .nil)))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p9738649 : Nat.Prime 9738649 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (41, 1), (3299, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3299 .nil)))) (by decide +kernel)
private theorem p11900629079 : Nat.Prime 11900629079 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (13, 1), (47, 1), (9738649, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p9738649 .nil)))) (by decide +kernel)
private theorem row27271 : Covered 27271 27272 :=
  one (certified_pair (j:=27271) (d:=981) p11900627117 p11900629079 (by decide +kernel))
private theorem p11317 : Nat.Prime 11317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11901500417 : Nat.Prime 11901500417 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 10), (13, 1), (79, 1), (11317, 1)]) (.cons p2 (.cons p13 (.cons p79 (.cons p11317 .nil)))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p9521201 : Nat.Prime 9521201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (13, 1), (1831, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1831 .nil)))) (by decide +kernel)
private theorem p11901501251 : Nat.Prime 11901501251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 4), (9521201, 1)]) (.cons p2 (.cons p5 (.cons p9521201 .nil))) (by decide +kernel)
private theorem row27272 : Covered 27272 27273 :=
  one (certified_pair (j:=27272) (d:=417) p11901500417 p11901501251 (by decide +kernel))
private theorem p367357 : Nat.Prime 367357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2204143 : Nat.Prime 2204143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367357, 1)]) (.cons p2 (.cons p3 (.cons p367357 .nil))) (by decide +kernel)
private theorem p8816573 : Nat.Prime 8816573 :=
  certified_prime (a:=2) (f:=[(2, 2), (2204143, 1)]) (.cons p2 (.cons p2204143 .nil)) (by decide +kernel)
private theorem p11902373551 : Nat.Prime 11902373551 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (8816573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8816573 .nil)))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p78901 : Nat.Prime 78901 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 .nil)))) (by decide +kernel)
private theorem p11902373653 : Nat.Prime 11902373653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (967, 1), (78901, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p967 (.cons p78901 .nil))))) (by decide +kernel)
private theorem row27273 : Covered 27273 27274 :=
  one (certified_pair (j:=27273) (d:=51) p11902373551 p11902373653 (by decide +kernel))
private theorem p1190324563 : Nat.Prime 1190324563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 4), (53, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p11903245631 : Nat.Prime 11903245631 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1190324563, 1)]) (.cons p2 (.cons p5 (.cons p1190324563 .nil))) (by decide +kernel)
private theorem p8108479 : Nat.Prime 8108479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (19, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1129 .nil))))) (by decide +kernel)
private theorem p11903247173 : Nat.Prime 11903247173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (367, 1), (8108479, 1)]) (.cons p2 (.cons p367 (.cons p8108479 .nil))) (by decide +kernel)
private theorem row27274 : Covered 27274 27275 :=
  one (certified_pair (j:=27274) (d:=771) p11903245631 p11903247173 (by decide +kernel))
private theorem p15319 : Nat.Prime 15319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p19427 : Nat.Prime 19427 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (883, 1)]) (.cons p2 (.cons p11 (.cons p883 .nil))) (by decide +kernel)
private theorem p388541 : Nat.Prime 388541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19427, 1)]) (.cons p2 (.cons p5 (.cons p19427 .nil))) (by decide +kernel)
private theorem p11904119159 : Nat.Prime 11904119159 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (15319, 1), (388541, 1)]) (.cons p2 (.cons p15319 (.cons p388541 .nil))) (by decide +kernel)
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p378919 : Nat.Prime 378919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (2339, 1)]) (.cons p2 (.cons p3 (.cons p2339 .nil))) (by decide +kernel)
private theorem p2976029827 : Nat.Prime 2976029827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (17, 1), (378919, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p378919 .nil)))))) (by decide +kernel)
private theorem p11904119309 : Nat.Prime 11904119309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2976029827, 1)]) (.cons p2 (.cons p2976029827 .nil)) (by decide +kernel)
private theorem row27275 : Covered 27275 27276 :=
  one (certified_pair (j:=27275) (d:=75) p11904119159 p11904119309 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p802007 : Nat.Prime 802007 :=
  certified_prime (a:=5) (f:=[(2, 1), (359, 1), (1117, 1)]) (.cons p2 (.cons p359 (.cons p1117 .nil))) (by decide +kernel)
private theorem p11904991909 : Nat.Prime 11904991909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1237, 1), (802007, 1)]) (.cons p2 (.cons p3 (.cons p1237 (.cons p802007 .nil)))) (by decide +kernel)
private theorem p197567 : Nat.Prime 197567 :=
  certified_prime (a:=5) (f:=[(2, 1), (173, 1), (571, 1)]) (.cons p2 (.cons p173 (.cons p571 .nil))) (by decide +kernel)
private theorem p11904992287 : Nat.Prime 11904992287 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (83, 1), (197567, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p197567 .nil))))) (by decide +kernel)
private theorem row27276 : Covered 27276 27277 :=
  one (certified_pair (j:=27276) (d:=189) p11904991909 p11904992287 (by decide +kernel))
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p195319 : Nat.Prime 195319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (3617, 1)]) (.cons p2 (.cons p3 (.cons p3617 .nil))) (by decide +kernel)
private theorem p850418927 : Nat.Prime 850418927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (311, 1), (195319, 1)]) (.cons p2 (.cons p7 (.cons p311 (.cons p195319 .nil)))) (by decide +kernel)
private theorem p11905864979 : Nat.Prime 11905864979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (850418927, 1)]) (.cons p2 (.cons p7 (.cons p850418927 .nil))) (by decide +kernel)
private theorem p5647 : Nat.Prime 5647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p941 .nil))) (by decide +kernel)
private theorem p9419197 : Nat.Prime 9419197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1), (5647, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p5647 .nil)))) (by decide +kernel)
private theorem p11905865009 : Nat.Prime 11905865009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (79, 1), (9419197, 1)]) (.cons p2 (.cons p79 (.cons p9419197 .nil))) (by decide +kernel)
private theorem row27277 : Covered 27277 27278 :=
  one (certified_pair (j:=27277) (d:=15) p11905864979 p11905865009 (by decide +kernel))
private theorem p39499 : Nat.Prime 39499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p227 .nil)))) (by decide +kernel)
private theorem p11906736557 : Nat.Prime 11906736557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (17, 1), (31, 1), (39499, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p17 (.cons p31 (.cons p39499 .nil)))))) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p31219 : Nat.Prime 31219 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (11, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p11906739287 : Nat.Prime 11906739287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (14669, 1), (31219, 1)]) (.cons p2 (.cons p13 (.cons p14669 (.cons p31219 .nil)))) (by decide +kernel)
private theorem row27278 : Covered 27278 27279 :=
  one (certified_pair (j:=27278) (d:=1365) p11906736557 p11906739287 (by decide +kernel))
private theorem p11907610051 : Nat.Prime 11907610051 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 2), (17, 1), (157, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p157 (.cons p607 .nil))))))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11907611713 : Nat.Prime 11907611713 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 4), (823, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p2791 .nil)))) (by decide +kernel)
private theorem row27279 : Covered 27279 27280 :=
  one (certified_pair (j:=27279) (d:=831) p11907610051 p11907611713 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p4763393 : Nat.Prime 4763393 :=
  certified_prime (a:=3) (f:=[(2, 8), (23, 1), (809, 1)]) (.cons p2 (.cons p23 (.cons p809 .nil))) (by decide +kernel)
private theorem p9526787 : Nat.Prime 9526787 :=
  certified_prime (a:=2) (f:=[(2, 1), (4763393, 1)]) (.cons p2 (.cons p4763393 .nil)) (by decide +kernel)
private theorem p11908483751 : Nat.Prime 11908483751 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 4), (9526787, 1)]) (.cons p2 (.cons p5 (.cons p9526787 .nil))) (by decide +kernel)
private theorem p1014697 : Nat.Prime 1014697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p829 .nil)))) (by decide +kernel)
private theorem p2977120999 : Nat.Prime 2977120999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (163, 1), (1014697, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1014697 .nil)))) (by decide +kernel)
private theorem p11908483997 : Nat.Prime 11908483997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2977120999, 1)]) (.cons p2 (.cons p2977120999 .nil)) (by decide +kernel)
private theorem row27280 : Covered 27280 27281 :=
  one (certified_pair (j:=27280) (d:=123) p11908483751 p11908483997 (by decide +kernel))
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p200063 : Nat.Prime 200063 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (1493, 1)]) (.cons p2 (.cons p67 (.cons p1493 .nil))) (by decide +kernel)
private theorem p2800883 : Nat.Prime 2800883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (200063, 1)]) (.cons p2 (.cons p7 (.cons p200063 .nil))) (by decide +kernel)
private theorem p5601767 : Nat.Prime 5601767 :=
  certified_prime (a:=5) (f:=[(2, 1), (2800883, 1)]) (.cons p2 (.cons p2800883 .nil)) (by decide +kernel)
private theorem p11909356643 : Nat.Prime 11909356643 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1063, 1), (5601767, 1)]) (.cons p2 (.cons p1063 (.cons p5601767 .nil))) (by decide +kernel)
private theorem p166667 : Nat.Prime 166667 :=
  certified_prime (a:=2) (f:=[(2, 1), (167, 1), (499, 1)]) (.cons p2 (.cons p167 (.cons p499 .nil))) (by decide +kernel)
private theorem p11909357153 : Nat.Prime 11909357153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (11, 1), (29, 1), (166667, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p166667 .nil))))) (by decide +kernel)
private theorem row27281 : Covered 27281 27282 :=
  one (certified_pair (j:=27281) (d:=255) p11909356643 p11909357153 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p70061 : Nat.Prime 70061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p113 .nil)))) (by decide +kernel)
private theorem p11910229879 : Nat.Prime 11910229879 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (977, 1), (70061, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p977 (.cons p70061 .nil))))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p238529 : Nat.Prime 238529 :=
  certified_prime (a:=3) (f:=[(2, 6), (3727, 1)]) (.cons p2 (.cons p3727 .nil)) (by decide +kernel)
private theorem p11910230029 : Nat.Prime 11910230029 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (73, 1), (238529, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p238529 .nil))))) (by decide +kernel)
private theorem row27282 : Covered 27282 27283 :=
  one (certified_pair (j:=27282) (d:=75) p11910229879 p11910230029 (by decide +kernel))
private theorem p1783099 : Nat.Prime 1783099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (59, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 (.cons p73 .nil))))) (by decide +kernel)
private theorem p7132397 : Nat.Prime 7132397 :=
  certified_prime (a:=2) (f:=[(2, 2), (1783099, 1)]) (.cons p2 (.cons p1783099 .nil)) (by decide +kernel)
private theorem p11911102991 : Nat.Prime 11911102991 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (167, 1), (7132397, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p7132397 .nil)))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p13722469 : Nat.Prime 13722469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (137, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p137 (.cons p491 .nil))))) (by decide +kernel)
private theorem p11911103093 : Nat.Prime 11911103093 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (13722469, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p13722469 .nil)))) (by decide +kernel)
private theorem row27283 : Covered 27283 27284 :=
  one (certified_pair (j:=27283) (d:=51) p11911102991 p11911103093 (by decide +kernel))
private theorem p125813 : Nat.Prime 125813 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (443, 1)]) (.cons p2 (.cons p71 (.cons p443 .nil))) (by decide +kernel)
private theorem p22646341 : Nat.Prime 22646341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (125813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p125813 .nil)))) (by decide +kernel)
private theorem p11911975367 : Nat.Prime 11911975367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (263, 1), (22646341, 1)]) (.cons p2 (.cons p263 (.cons p22646341 .nil))) (by decide +kernel)
private theorem p9431 : Nat.Prime 9431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p584723 : Nat.Prime 584723 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (9431, 1)]) (.cons p2 (.cons p31 (.cons p9431 .nil))) (by decide +kernel)
private theorem p11911976957 : Nat.Prime 11911976957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (463, 1), (584723, 1)]) (.cons p2 (.cons p11 (.cons p463 (.cons p584723 .nil)))) (by decide +kernel)
private theorem row27284 : Covered 27284 27285 :=
  one (certified_pair (j:=27284) (d:=795) p11911975367 p11911976957 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p12823 : Nat.Prime 12823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p2137 .nil))) (by decide +kernel)
private theorem p11912849107 : Nat.Prime 11912849107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (2311, 1), (12823, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p2311 (.cons p12823 .nil))))) (by decide +kernel)
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p18269 : Nat.Prime 18269 :=
  certified_prime (a:=2) (f:=[(2, 2), (4567, 1)]) (.cons p2 (.cons p4567 .nil)) (by decide +kernel)
private theorem p11912849521 : Nat.Prime 11912849521 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (13, 1), (19, 1), (18269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p19 (.cons p18269 .nil))))))) (by decide +kernel)
private theorem row27285 : Covered 27285 27286 :=
  one (certified_pair (j:=27285) (d:=207) p11912849107 p11912849521 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p22123 : Nat.Prime 22123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1229, 1)]) (.cons p2 (.cons p3 (.cons p1229 .nil))) (by decide +kernel)
private theorem p11913722207 : Nat.Prime 11913722207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 2), (509, 1), (22123, 1)]) (.cons p2 (.cons p23 (.cons p509 (.cons p22123 .nil)))) (by decide +kernel)
private theorem p33461 : Nat.Prime 33461 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p19340459 : Nat.Prime 19340459 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (33461, 1)]) (.cons p2 (.cons p17 (.cons p33461 .nil))) (by decide +kernel)
private theorem p270766427 : Nat.Prime 270766427 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19340459, 1)]) (.cons p2 (.cons p7 (.cons p19340459 .nil))) (by decide +kernel)
private theorem p11913722789 : Nat.Prime 11913722789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (270766427, 1)]) (.cons p2 (.cons p11 (.cons p270766427 .nil))) (by decide +kernel)
private theorem row27286 : Covered 27286 27287 :=
  one (certified_pair (j:=27286) (d:=291) p11913722207 p11913722789 (by decide +kernel))
private theorem p12377 : Nat.Prime 12377 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p70920211 : Nat.Prime 70920211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (191, 1), (12377, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p12377 .nil))))) (by decide +kernel)
private theorem p425521267 : Nat.Prime 425521267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (70920211, 1)]) (.cons p2 (.cons p3 (.cons p70920211 .nil))) (by decide +kernel)
private theorem p11914595477 : Nat.Prime 11914595477 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (7, 1), (425521267, 1)]) (.cons p2 (.cons p7 (.cons p425521267 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p813283 : Nat.Prime 813283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p11914595951 : Nat.Prime 11914595951 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (293, 1), (813283, 1)]) (.cons p2 (.cons p5 (.cons p293 (.cons p813283 .nil)))) (by decide +kernel)
private theorem row27287 : Covered 27287 27288 :=
  one (certified_pair (j:=27287) (d:=237) p11914595477 p11914595951 (by decide +kernel))
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p11915468167 : Nat.Prime 11915468167 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (409, 1), (7151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p409 (.cons p7151 .nil)))))) (by decide +kernel)
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p2381189 : Nat.Prime 2381189 :=
  certified_prime (a:=2) (f:=[(2, 2), (269, 1), (2213, 1)]) (.cons p2 (.cons p269 (.cons p2213 .nil))) (by decide +kernel)
private theorem p11915469757 : Nat.Prime 11915469757 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (139, 1), (2381189, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p2381189 .nil)))) (by decide +kernel)
private theorem row27288 : Covered 27288 27289 :=
  one (certified_pair (j:=27288) (d:=795) p11915468167 p11915469757 (by decide +kernel))
private theorem p26833 : Nat.Prime 26833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p590327 : Nat.Prime 590327 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (26833, 1)]) (.cons p2 (.cons p11 (.cons p26833 .nil))) (by decide +kernel)
private theorem p11916340823 : Nat.Prime 11916340823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (10093, 1), (590327, 1)]) (.cons p2 (.cons p10093 (.cons p590327 .nil))) (by decide +kernel)
private theorem p120929 : Nat.Prime 120929 :=
  certified_prime (a:=3) (f:=[(2, 5), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p11916343661 : Nat.Prime 11916343661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (379, 1), (120929, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p379 (.cons p120929 .nil))))) (by decide +kernel)
private theorem row27289 : Covered 27289 27290 :=
  one (certified_pair (j:=27289) (d:=1419) p11916340823 p11916343661 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p35467903 : Nat.Prime 35467903 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (337, 1), (1949, 1)]) (.cons p2 (.cons p3 (.cons p337 (.cons p1949 .nil)))) (by decide +kernel)
private theorem p425614837 : Nat.Prime 425614837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (35467903, 1)]) (.cons p2 (.cons p3 (.cons p35467903 .nil))) (by decide +kernel)
private theorem p11917215437 : Nat.Prime 11917215437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (425614837, 1)]) (.cons p2 (.cons p7 (.cons p425614837 .nil))) (by decide +kernel)
private theorem p32208691 : Nat.Prime 32208691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (59, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p59 (.cons p587 .nil)))))) (by decide +kernel)
private theorem p11917215671 : Nat.Prime 11917215671 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (37, 1), (32208691, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p32208691 .nil)))) (by decide +kernel)
private theorem row27290 : Covered 27290 27291 :=
  one (certified_pair (j:=27290) (d:=117) p11917215437 p11917215671 (by decide +kernel))
private theorem p5701 : Nat.Prime 5701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p5807 : Nat.Prime 5807 :=
  certified_prime (a:=5) (f:=[(2, 1), (2903, 1)]) (.cons p2 (.cons p2903 .nil)) (by decide +kernel)
private theorem p348421 : Nat.Prime 348421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (5807, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5807 .nil)))) (by decide +kernel)
private theorem p11918088727 : Nat.Prime 11918088727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5701, 1), (348421, 1)]) (.cons p2 (.cons p3 (.cons p5701 (.cons p348421 .nil)))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p17791 : Nat.Prime 17791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 .nil)))) (by decide +kernel)
private theorem p106747 : Nat.Prime 106747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17791, 1)]) (.cons p2 (.cons p3 (.cons p17791 .nil))) (by decide +kernel)
private theorem p993174089 : Nat.Prime 993174089 :=
  certified_prime (a:=3) (f:=[(2, 3), (1163, 1), (106747, 1)]) (.cons p2 (.cons p1163 (.cons p106747 .nil))) (by decide +kernel)
private theorem p11918089069 : Nat.Prime 11918089069 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (993174089, 1)]) (.cons p2 (.cons p3 (.cons p993174089 .nil))) (by decide +kernel)
private theorem row27291 : Covered 27291 27292 :=
  one (certified_pair (j:=27291) (d:=171) p11918088727 p11918089069 (by decide +kernel))
private theorem p49999 : Nat.Prime 49999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p641 .nil)))) (by decide +kernel)
private theorem p11918961617 : Nat.Prime 11918961617 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (47, 1), (317, 1), (49999, 1)]) (.cons p2 (.cons p47 (.cons p317 (.cons p49999 .nil)))) (by decide +kernel)
private theorem p2963 : Nat.Prime 2963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1481, 1)]) (.cons p2 (.cons p1481 .nil)) (by decide +kernel)
private theorem p5927 : Nat.Prime 5927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2963, 1)]) (.cons p2 (.cons p2963 .nil)) (by decide +kernel)
private theorem p4054069 : Nat.Prime 4054069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (5927, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5927 .nil)))) (by decide +kernel)
private theorem p170270899 : Nat.Prime 170270899 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (4054069, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4054069 .nil)))) (by decide +kernel)
private theorem p11918962931 : Nat.Prime 11918962931 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (170270899, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p170270899 .nil)))) (by decide +kernel)
private theorem row27292 : Covered 27292 27293 :=
  one (certified_pair (j:=27292) (d:=657) p11918961617 p11918962931 (by decide +kernel))
private theorem p744989701 : Nat.Prime 744989701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (13, 1), (29, 1), (941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p29 (.cons p941 .nil))))))) (by decide +kernel)
private theorem p11919835217 : Nat.Prime 11919835217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (744989701, 1)]) (.cons p2 (.cons p744989701 .nil)) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p33721 : Nat.Prime 33721 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p5462803 : Nat.Prime 5462803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (33721, 1)]) (.cons p2 (.cons p3 (.cons p33721 .nil))) (by decide +kernel)
private theorem p11919836147 : Nat.Prime 11919836147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1091, 1), (5462803, 1)]) (.cons p2 (.cons p1091 (.cons p5462803 .nil))) (by decide +kernel)
private theorem row27293 : Covered 27293 27294 :=
  one (certified_pair (j:=27293) (d:=465) p11919835217 p11919836147 (by decide +kernel))
private theorem p218833 : Nat.Prime 218833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (47, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p97 .nil)))) (by decide +kernel)
private theorem p11920708843 : Nat.Prime 11920708843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1297, 1), (218833, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1297 (.cons p218833 .nil))))) (by decide +kernel)
private theorem p27179 : Nat.Prime 27179 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (127, 1)]) (.cons p2 (.cons p107 (.cons p127 .nil))) (by decide +kernel)
private theorem p11920709401 : Nat.Prime 11920709401 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (5, 2), (17, 1), (43, 1), (27179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p43 (.cons p27179 .nil)))))) (by decide +kernel)
private theorem row27294 : Covered 27294 27295 :=
  one (certified_pair (j:=27294) (d:=279) p11920708843 p11920709401 (by decide +kernel))
private theorem p13297 : Nat.Prime 13297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p53189 : Nat.Prime 53189 :=
  certified_prime (a:=2) (f:=[(2, 2), (13297, 1)]) (.cons p2 (.cons p13297 .nil)) (by decide +kernel)
private theorem p957403 : Nat.Prime 957403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (53189, 1)]) (.cons p2 (.cons p3 (.cons p53189 .nil))) (by decide +kernel)
private theorem p5960791079 : Nat.Prime 5960791079 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (283, 1), (957403, 1)]) (.cons p2 (.cons p11 (.cons p283 (.cons p957403 .nil)))) (by decide +kernel)
private theorem p11921582159 : Nat.Prime 11921582159 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5960791079, 1)]) (.cons p2 (.cons p5960791079 .nil)) (by decide +kernel)
private theorem p9349 : Nat.Prime 9349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 .nil)))) (by decide +kernel)
private theorem p318793 : Nat.Prime 318793 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (37, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p359 .nil)))) (by decide +kernel)
private theorem p11921583029 : Nat.Prime 11921583029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (9349, 1), (318793, 1)]) (.cons p2 (.cons p9349 (.cons p318793 .nil))) (by decide +kernel)
private theorem row27295 : Covered 27295 27296 :=
  one (certified_pair (j:=27295) (d:=435) p11921582159 p11921583029 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3117797 : Nat.Prime 3117797 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (59, 1), (1201, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p11922455729 : Nat.Prime 11922455729 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (239, 1), (3117797, 1)]) (.cons p2 (.cons p239 (.cons p3117797 .nil))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p27191 : Nat.Prime 27191 :=
  certified_prime (a:=26) (f:=[(2, 1), (5, 1), (2719, 1)]) (.cons p2 (.cons p5 (.cons p2719 .nil))) (by decide +kernel)
private theorem p163147 : Nat.Prime 163147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (27191, 1)]) (.cons p2 (.cons p3 (.cons p27191 .nil))) (by decide +kernel)
private theorem p11922456467 : Nat.Prime 11922456467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (599, 1), (163147, 1)]) (.cons p2 (.cons p61 (.cons p599 (.cons p163147 .nil)))) (by decide +kernel)
private theorem row27296 : Covered 27296 27297 :=
  one (certified_pair (j:=27296) (d:=369) p11922455729 p11922456467 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p45613 : Nat.Prime 45613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p11923329427 : Nat.Prime 11923329427 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (2293, 1), (45613, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2293 (.cons p45613 .nil))))) (by decide +kernel)
private theorem p67777 : Nat.Prime 67777 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p353 .nil))) (by decide +kernel)
private theorem p11923329841 : Nat.Prime 11923329841 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (733, 1), (67777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p733 (.cons p67777 .nil))))) (by decide +kernel)
private theorem row27297 : Covered 27297 27298 :=
  one (certified_pair (j:=27297) (d:=207) p11923329427 p11923329841 (by decide +kernel))
private theorem p12241 : Nat.Prime 12241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5962101461 : Nat.Prime 5962101461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 3), (71, 1), (12241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p12241 .nil))))) (by decide +kernel)
private theorem p11924202923 : Nat.Prime 11924202923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5962101461, 1)]) (.cons p2 (.cons p5962101461 .nil)) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p16273 : Nat.Prime 16273 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p11924203481 : Nat.Prime 11924203481 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (5, 1), (7, 1), (2617, 1), (16273, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2617 (.cons p16273 .nil))))) (by decide +kernel)
private theorem row27298 : Covered 27298 27299 :=
  one (certified_pair (j:=27298) (d:=279) p11924202923 p11924203481 (by decide +kernel))
private theorem p28944361 : Nat.Prime 28944361 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (37, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p41 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p11925076733 : Nat.Prime 11925076733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (103, 1), (28944361, 1)]) (.cons p2 (.cons p103 (.cons p28944361 .nil))) (by decide +kernel)
private theorem p626317 : Nat.Prime 626317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p67 .nil))))) (by decide +kernel)
private theorem p10021073 : Nat.Prime 10021073 :=
  certified_prime (a:=3) (f:=[(2, 4), (626317, 1)]) (.cons p2 (.cons p626317 .nil)) (by decide +kernel)
private theorem p11925076871 : Nat.Prime 11925076871 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (10021073, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p10021073 .nil))))) (by decide +kernel)
private theorem row27299 : Covered 27299 27300 :=
  one (certified_pair (j:=27299) (d:=69) p11925076733 p11925076871 (by decide +kernel))
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p12841 : Nat.Prime 12841 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p11925950341 : Nat.Prime 11925950341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (673, 1), (12841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p673 (.cons p12841 .nil)))))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p128951 : Nat.Prime 128951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (2579, 1)]) (.cons p2 (.cons p5 (.cons p2579 .nil))) (by decide +kernel)
private theorem p257903 : Nat.Prime 257903 :=
  certified_prime (a:=5) (f:=[(2, 1), (128951, 1)]) (.cons p2 (.cons p128951 .nil)) (by decide +kernel)
private theorem p11925950527 : Nat.Prime 11925950527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (367, 1), (257903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 (.cons p257903 .nil))))) (by decide +kernel)
private theorem row27300 : Covered 27300 27301 :=
  one (certified_pair (j:=27300) (d:=93) p11925950341 p11925950527 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p37307 : Nat.Prime 37307 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (811, 1)]) (.cons p2 (.cons p23 (.cons p811 .nil))) (by decide +kernel)
private theorem p11926824059 : Nat.Prime 11926824059 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (47, 1), (179, 1), (37307, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p179 (.cons p37307 .nil))))) (by decide +kernel)
private theorem p8236757 : Nat.Prime 8236757 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (131, 1), (1429, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p11926824137 : Nat.Prime 11926824137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (181, 1), (8236757, 1)]) (.cons p2 (.cons p181 (.cons p8236757 .nil))) (by decide +kernel)
private theorem row27301 : Covered 27301 27302 :=
  one (certified_pair (j:=27301) (d:=39) p11926824059 p11926824137 (by decide +kernel))
private theorem p58189 : Nat.Prime 58189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p373 .nil)))) (by decide +kernel)
private theorem p11927697599 : Nat.Prime 11927697599 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (113, 1), (907, 1), (58189, 1)]) (.cons p2 (.cons p113 (.cons p907 (.cons p58189 .nil)))) (by decide +kernel)
private theorem p29683 : Nat.Prime 29683 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (17, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p97 .nil)))) (by decide +kernel)
private theorem p5581 : Nat.Prime 5581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p100459 : Nat.Prime 100459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5581, 1)]) (.cons p2 (.cons p3 (.cons p5581 .nil))) (by decide +kernel)
private theorem p11927697989 : Nat.Prime 11927697989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (29683, 1), (100459, 1)]) (.cons p2 (.cons p29683 (.cons p100459 .nil))) (by decide +kernel)
private theorem row27302 : Covered 27302 27303 :=
  one (certified_pair (j:=27302) (d:=195) p11927697599 p11927697989 (by decide +kernel))
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p10733 : Nat.Prime 10733 :=
  certified_prime (a:=2) (f:=[(2, 2), (2683, 1)]) (.cons p2 (.cons p2683 .nil)) (by decide +kernel)
private theorem p14618347 : Nat.Prime 14618347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (227, 1), (10733, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p10733 .nil)))) (by decide +kernel)
private theorem p11928571153 : Nat.Prime 11928571153 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (17, 1), (14618347, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p14618347 .nil)))) (by decide +kernel)
private theorem p1858033 : Nat.Prime 1858033 :=
  certified_prime (a:=20) (f:=[(2, 4), (3, 3), (11, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p397619063 : Nat.Prime 397619063 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (1858033, 1)]) (.cons p2 (.cons p107 (.cons p1858033 .nil))) (by decide +kernel)
private theorem p11928571891 : Nat.Prime 11928571891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (397619063, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p397619063 .nil)))) (by decide +kernel)
private theorem row27303 : Covered 27303 27304 :=
  one (certified_pair (j:=27303) (d:=369) p11928571153 p11928571891 (by decide +kernel))
private theorem p295693 : Nat.Prime 295693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (41, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p601 .nil)))) (by decide +kernel)
private theorem p1774159 : Nat.Prime 1774159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (295693, 1)]) (.cons p2 (.cons p3 (.cons p295693 .nil))) (by decide +kernel)
private theorem p11929445117 : Nat.Prime 11929445117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (41, 2), (1774159, 1)]) (.cons p2 (.cons p41 (.cons p1774159 .nil))) (by decide +kernel)
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p10391503 : Nat.Prime 10391503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (79, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 (.cons p1993 .nil))))) (by decide +kernel)
private theorem p5964722723 : Nat.Prime 5964722723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (10391503, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p10391503 .nil)))) (by decide +kernel)
private theorem p11929445447 : Nat.Prime 11929445447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5964722723, 1)]) (.cons p2 (.cons p5964722723 .nil)) (by decide +kernel)
private theorem row27304 : Covered 27304 27305 :=
  one (certified_pair (j:=27304) (d:=165) p11929445117 p11929445447 (by decide +kernel))
private theorem p5836751 : Nat.Prime 5836751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (37, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p631 .nil)))) (by decide +kernel)
private theorem p5965159523 : Nat.Prime 5965159523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (73, 1), (5836751, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p5836751 .nil)))) (by decide +kernel)
private theorem p11930319047 : Nat.Prime 11930319047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5965159523, 1)]) (.cons p2 (.cons p5965159523 .nil)) (by decide +kernel)
private theorem p5623 : Nat.Prime 5623 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (937, 1)]) (.cons p2 (.cons p3 (.cons p937 .nil))) (by decide +kernel)
private theorem p11930319101 : Nat.Prime 11930319101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (7, 2), (433, 1), (5623, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p433 (.cons p5623 .nil))))) (by decide +kernel)
private theorem row27305 : Covered 27305 27306 :=
  one (certified_pair (j:=27305) (d:=27) p11930319047 p11930319101 (by decide +kernel))
private theorem p338531 : Nat.Prime 338531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (97, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p349 .nil)))) (by decide +kernel)
private theorem p2031187 : Nat.Prime 2031187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (338531, 1)]) (.cons p2 (.cons p3 (.cons p338531 .nil))) (by decide +kernel)
private theorem p11931192439 : Nat.Prime 11931192439 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (89, 1), (2031187, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p2031187 .nil))))) (by decide +kernel)
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p11931193357 : Nat.Prime 11931193357 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (41, 2), (79, 1), (7487, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p79 (.cons p7487 .nil))))) (by decide +kernel)
private theorem row27306 : Covered 27306 27307 :=
  one (certified_pair (j:=27306) (d:=459) p11931192439 p11931193357 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p5966032799 : Nat.Prime 5966032799 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (373, 1), (829, 1), (877, 1)]) (.cons p2 (.cons p11 (.cons p373 (.cons p829 (.cons p877 .nil))))) (by decide +kernel)
private theorem p11932065599 : Nat.Prime 11932065599 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5966032799, 1)]) (.cons p2 (.cons p5966032799 .nil)) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p50773 : Nat.Prime 50773 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (4231, 1)]) (.cons p2 (.cons p3 (.cons p4231 .nil))) (by decide +kernel)
private theorem p1827829 : Nat.Prime 1827829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (50773, 1)]) (.cons p2 (.cons p3 (.cons p50773 .nil))) (by decide +kernel)
private theorem p62146187 : Nat.Prime 62146187 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1827829, 1)]) (.cons p2 (.cons p17 (.cons p1827829 .nil))) (by decide +kernel)
private theorem p2983016977 : Nat.Prime 2983016977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (62146187, 1)]) (.cons p2 (.cons p3 (.cons p62146187 .nil))) (by decide +kernel)
private theorem p11932067909 : Nat.Prime 11932067909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2983016977, 1)]) (.cons p2 (.cons p2983016977 .nil)) (by decide +kernel)
private theorem row27307 : Covered 27307 27308 :=
  one (certified_pair (j:=27307) (d:=1155) p11932065599 p11932067909 (by decide +kernel))
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p67699 : Nat.Prime 67699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3761, 1)]) (.cons p2 (.cons p3 (.cons p3761 .nil))) (by decide +kernel)
private theorem p270797 : Nat.Prime 270797 :=
  certified_prime (a:=2) (f:=[(2, 2), (67699, 1)]) (.cons p2 (.cons p67699 .nil)) (by decide +kernel)
private theorem p11932940603 : Nat.Prime 11932940603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (2003, 1), (270797, 1)]) (.cons p2 (.cons p11 (.cons p2003 (.cons p270797 .nil)))) (by decide +kernel)
private theorem p9341 : Nat.Prime 9341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p467 .nil))) (by decide +kernel)
private theorem p11932940681 : Nat.Prime 11932940681 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (109, 1), (293, 1), (9341, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p293 (.cons p9341 .nil))))) (by decide +kernel)
private theorem row27308 : Covered 27308 27309 :=
  one (certified_pair (j:=27308) (d:=39) p11932940603 p11932940681 (by decide +kernel))
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p212633 : Nat.Prime 212633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (3797, 1)]) (.cons p2 (.cons p7 (.cons p3797 .nil))) (by decide +kernel)
private theorem p11933814493 : Nat.Prime 11933814493 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (1559, 1), (212633, 1)]) (.cons p2 (.cons p3 (.cons p1559 (.cons p212633 .nil)))) (by decide +kernel)
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p6629897 : Nat.Prime 6629897 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (13, 1), (1301, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1301 .nil)))) (by decide +kernel)
private theorem p397793821 : Nat.Prime 397793821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (6629897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6629897 .nil)))) (by decide +kernel)
private theorem p11933814631 : Nat.Prime 11933814631 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (397793821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p397793821 .nil)))) (by decide +kernel)
private theorem row27309 : Covered 27309 27310 :=
  one (certified_pair (j:=27309) (d:=69) p11933814493 p11933814631 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p78079 : Nat.Prime 78079 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p11934687467 : Nat.Prime 11934687467 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (5879, 1), (78079, 1)]) (.cons p2 (.cons p13 (.cons p5879 (.cons p78079 .nil)))) (by decide +kernel)
private theorem p6938773 : Nat.Prime 6938773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (127, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p127 (.cons p157 .nil))))) (by decide +kernel)
private theorem p11934689561 : Nat.Prime 11934689561 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (6938773, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p6938773 .nil)))) (by decide +kernel)
private theorem row27310 : Covered 27310 27311 :=
  one (certified_pair (j:=27310) (d:=1047) p11934687467 p11934689561 (by decide +kernel))
private theorem p68881 : Nat.Prime 68881 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 .nil))))) (by decide +kernel)
private theorem p11935561919 : Nat.Prime 11935561919 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (12377, 1), (68881, 1)]) (.cons p2 (.cons p7 (.cons p12377 (.cons p68881 .nil)))) (by decide +kernel)
private theorem p825191 : Nat.Prime 825191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (179, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p461 .nil)))) (by decide +kernel)
private theorem p26406113 : Nat.Prime 26406113 :=
  certified_prime (a:=3) (f:=[(2, 5), (825191, 1)]) (.cons p2 (.cons p825191 .nil)) (by decide +kernel)
private theorem p11935563077 : Nat.Prime 11935563077 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (113, 1), (26406113, 1)]) (.cons p2 (.cons p113 (.cons p26406113 .nil))) (by decide +kernel)
private theorem row27311 : Covered 27311 27312 :=
  one (certified_pair (j:=27311) (d:=579) p11935561919 p11935563077 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p24107 : Nat.Prime 24107 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (709, 1)]) (.cons p2 (.cons p17 (.cons p709 .nil))) (by decide +kernel)
private theorem p11936436409 : Nat.Prime 11936436409 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 2), (13, 1), (23, 2), (24107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p24107 .nil))))) (by decide +kernel)
private theorem p3533581 : Nat.Prime 3533581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (67, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p293 .nil))))) (by decide +kernel)
private theorem p11936436619 : Nat.Prime 11936436619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (563, 1), (3533581, 1)]) (.cons p2 (.cons p3 (.cons p563 (.cons p3533581 .nil)))) (by decide +kernel)
private theorem row27312 : Covered 27312 27313 :=
  one (certified_pair (j:=27312) (d:=105) p11936436409 p11936436619 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p22171 : Nat.Prime 22171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p739 .nil)))) (by decide +kernel)
private theorem p26921 : Nat.Prime 26921 :=
  certified_prime (a:=13) (f:=[(2, 3), (5, 1), (673, 1)]) (.cons p2 (.cons p5 (.cons p673 .nil))) (by decide +kernel)
private theorem p11937309821 : Nat.Prime 11937309821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (22171, 1), (26921, 1)]) (.cons p2 (.cons p5 (.cons p22171 (.cons p26921 .nil)))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p11937311303 : Nat.Prime 11937311303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (167, 1), (509, 1), (1433, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p509 (.cons p1433 .nil))))) (by decide +kernel)
private theorem row27313 : Covered 27313 27314 :=
  one (certified_pair (j:=27313) (d:=741) p11937309821 p11937311303 (by decide +kernel))
private theorem p2138693 : Nat.Prime 2138693 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (103, 1), (179, 1)]) (.cons p2 (.cons p29 (.cons p103 (.cons p179 .nil)))) (by decide +kernel)
private theorem p11938184327 : Nat.Prime 11938184327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (2791, 1), (2138693, 1)]) (.cons p2 (.cons p2791 (.cons p2138693 .nil))) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p35323 : Nat.Prime 35323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p11938184957 : Nat.Prime 11938184957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (4447, 1), (35323, 1)]) (.cons p2 (.cons p19 (.cons p4447 (.cons p35323 .nil)))) (by decide +kernel)
private theorem row27314 : Covered 27314 27315 :=
  one (certified_pair (j:=27314) (d:=315) p11938184327 p11938184957 (by decide +kernel))
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p47911 : Nat.Prime 47911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1597 .nil)))) (by decide +kernel)
private theorem p574933 : Nat.Prime 574933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47911, 1)]) (.cons p2 (.cons p3 (.cons p47911 .nil))) (by decide +kernel)
private theorem p11939058679 : Nat.Prime 11939058679 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (3461, 1), (574933, 1)]) (.cons p2 (.cons p3 (.cons p3461 (.cons p574933 .nil)))) (by decide +kernel)
private theorem p3209 : Nat.Prime 3209 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1)]) (.cons p2 (.cons p401 .nil)) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11483 : Nat.Prime 11483 :=
  certified_prime (a:=2) (f:=[(2, 1), (5741, 1)]) (.cons p2 (.cons p5741 .nil)) (by decide +kernel)
private theorem p11939058829 : Nat.Prime 11939058829 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 4), (3209, 1), (11483, 1)]) (.cons p2 (.cons p3 (.cons p3209 (.cons p11483 .nil)))) (by decide +kernel)
private theorem row27315 : Covered 27315 27316 :=
  one (certified_pair (j:=27315) (d:=75) p11939058679 p11939058829 (by decide +kernel))
private theorem p118621 : Nat.Prime 118621 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p659 .nil)))) (by decide +kernel)
private theorem p711727 : Nat.Prime 711727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (118621, 1)]) (.cons p2 (.cons p3 (.cons p118621 .nil))) (by decide +kernel)
private theorem p25622173 : Nat.Prime 25622173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (711727, 1)]) (.cons p2 (.cons p3 (.cons p711727 .nil))) (by decide +kernel)
private theorem p11939932619 : Nat.Prime 11939932619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (233, 1), (25622173, 1)]) (.cons p2 (.cons p233 (.cons p25622173 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p18301 : Nat.Prime 18301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p219613 : Nat.Prime 219613 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (18301, 1)]) (.cons p2 (.cons p3 (.cons p18301 .nil))) (by decide +kernel)
private theorem p878453 : Nat.Prime 878453 :=
  certified_prime (a:=2) (f:=[(2, 2), (219613, 1)]) (.cons p2 (.cons p219613 .nil)) (by decide +kernel)
private theorem p11939933177 : Nat.Prime 11939933177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1699, 1), (878453, 1)]) (.cons p2 (.cons p1699 (.cons p878453 .nil))) (by decide +kernel)
private theorem row27316 : Covered 27316 27317 :=
  one (certified_pair (j:=27316) (d:=279) p11939932619 p11939933177 (by decide +kernel))
private theorem p7417 : Nat.Prime 7417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p11940806309 : Nat.Prime 11940806309 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (277, 1), (1453, 1), (7417, 1)]) (.cons p2 (.cons p277 (.cons p1453 (.cons p7417 .nil)))) (by decide +kernel)
private theorem p568177 : Nat.Prime 568177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p89 .nil))))) (by decide +kernel)
private theorem p2985201959 : Nat.Prime 2985201959 :=
  certified_prime (a:=11) (f:=[(2, 1), (37, 1), (71, 1), (568177, 1)]) (.cons p2 (.cons p37 (.cons p71 (.cons p568177 .nil)))) (by decide +kernel)
private theorem p5970403919 : Nat.Prime 5970403919 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2985201959, 1)]) (.cons p2 (.cons p2985201959 .nil)) (by decide +kernel)
private theorem p11940807839 : Nat.Prime 11940807839 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5970403919, 1)]) (.cons p2 (.cons p5970403919 .nil)) (by decide +kernel)
private theorem row27317 : Covered 27317 27318 :=
  one (certified_pair (j:=27317) (d:=765) p11940806309 p11940807839 (by decide +kernel))
private theorem p13313 : Nat.Prime 13313 :=
  certified_prime (a:=3) (f:=[(2, 10), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p11941681123 : Nat.Prime 11941681123 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (7, 2), (113, 1), (13313, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p13313 .nil))))) (by decide +kernel)
private theorem p23057 : Nat.Prime 23057 :=
  certified_prime (a:=5) (f:=[(2, 4), (11, 1), (131, 1)]) (.cons p2 (.cons p11 (.cons p131 .nil))) (by decide +kernel)
private theorem p11941681441 : Nat.Prime 11941681441 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (13, 1), (83, 1), (23057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p83 (.cons p23057 .nil)))))) (by decide +kernel)
private theorem row27318 : Covered 27318 27319 :=
  one (certified_pair (j:=27318) (d:=159) p11941681123 p11941681441 (by decide +kernel))
private theorem p14699 : Nat.Prime 14699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7349, 1)]) (.cons p2 (.cons p7349 .nil)) (by decide +kernel)
private theorem p31249 : Nat.Prime 31249 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p11942555327 : Nat.Prime 11942555327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (14699, 1), (31249, 1)]) (.cons p2 (.cons p13 (.cons p14699 (.cons p31249 .nil)))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p11942555717 : Nat.Prime 11942555717 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1), (919, 1), (1879, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p919 (.cons p1879 .nil)))))) (by decide +kernel)
private theorem row27319 : Covered 27319 27320 :=
  one (certified_pair (j:=27319) (d:=195) p11942555327 p11942555717 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p67097917 : Nat.Prime 67097917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (229, 1), (2713, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p2713 .nil)))) (by decide +kernel)
private theorem p11943429227 : Nat.Prime 11943429227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (89, 1), (67097917, 1)]) (.cons p2 (.cons p89 (.cons p67097917 .nil))) (by decide +kernel)
private theorem p11437 : Nat.Prime 11437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p953 .nil))) (by decide +kernel)
private theorem p26107 : Nat.Prime 26107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p229 .nil)))) (by decide +kernel)
private theorem p11943430361 : Nat.Prime 11943430361 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (11437, 1), (26107, 1)]) (.cons p2 (.cons p5 (.cons p11437 (.cons p26107 .nil)))) (by decide +kernel)
private theorem row27320 : Covered 27320 27321 :=
  one (certified_pair (j:=27320) (d:=567) p11943429227 p11943430361 (by decide +kernel))
private theorem p47389 : Nat.Prime 47389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p359 .nil)))) (by decide +kernel)
private theorem p8435243 : Nat.Prime 8435243 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (47389, 1)]) (.cons p2 (.cons p89 (.cons p47389 .nil))) (by decide +kernel)
private theorem p11944304089 : Nat.Prime 11944304089 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 3), (3, 1), (59, 1), (8435243, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p8435243 .nil)))) (by decide +kernel)
private theorem p9127 : Nat.Prime 9127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p31159 : Nat.Prime 31159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p11944304107 : Nat.Prime 11944304107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (9127, 1), (31159, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9127 (.cons p31159 .nil))))) (by decide +kernel)
private theorem row27321 : Covered 27321 27322 :=
  one (certified_pair (j:=27321) (d:=9) p11944304089 p11944304107 (by decide +kernel))
private theorem p1676281 : Nat.Prime 1676281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p229 .nil))))) (by decide +kernel)
private theorem p11945178407 : Nat.Prime 11945178407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (509, 1), (1676281, 1)]) (.cons p2 (.cons p7 (.cons p509 (.cons p1676281 .nil)))) (by decide +kernel)
private theorem p92627 : Nat.Prime 92627 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1597, 1)]) (.cons p2 (.cons p29 (.cons p1597 .nil))) (by decide +kernel)
private theorem p22971497 : Nat.Prime 22971497 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (92627, 1)]) (.cons p2 (.cons p31 (.cons p92627 .nil))) (by decide +kernel)
private theorem p597258923 : Nat.Prime 597258923 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (22971497, 1)]) (.cons p2 (.cons p13 (.cons p22971497 .nil))) (by decide +kernel)
private theorem p11945178461 : Nat.Prime 11945178461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (597258923, 1)]) (.cons p2 (.cons p5 (.cons p597258923 .nil))) (by decide +kernel)
private theorem row27322 : Covered 27322 27323 :=
  one (certified_pair (j:=27322) (d:=27) p11945178407 p11945178461 (by decide +kernel))
private theorem p4969 : Nat.Prime 4969 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p616157 : Nat.Prime 616157 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (4969, 1)]) (.cons p2 (.cons p31 (.cons p4969 .nil))) (by decide +kernel)
private theorem p11946051917 : Nat.Prime 11946051917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (37, 1), (131, 1), (616157, 1)]) (.cons p2 (.cons p37 (.cons p131 (.cons p616157 .nil)))) (by decide +kernel)
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p22147 : Nat.Prime 22147 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p3691 .nil))) (by decide +kernel)
private theorem p88589 : Nat.Prime 88589 :=
  certified_prime (a:=2) (f:=[(2, 2), (22147, 1)]) (.cons p2 (.cons p22147 .nil)) (by decide +kernel)
private theorem p2834849 : Nat.Prime 2834849 :=
  certified_prime (a:=3) (f:=[(2, 5), (88589, 1)]) (.cons p2 (.cons p88589 .nil)) (by decide +kernel)
private theorem p11946053687 : Nat.Prime 11946053687 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (43, 1), (2834849, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p2834849 .nil)))) (by decide +kernel)
private theorem row27323 : Covered 27323 27324 :=
  one (certified_pair (j:=27323) (d:=885) p11946051917 p11946053687 (by decide +kernel))
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p2630323 : Nat.Prime 2630323 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (7691, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p7691 .nil)))) (by decide +kernel)
private theorem p11946927067 : Nat.Prime 11946927067 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (757, 1), (2630323, 1)]) (.cons p2 (.cons p3 (.cons p757 (.cons p2630323 .nil)))) (by decide +kernel)
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1823 : Nat.Prime 1823 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1)]) (.cons p2 (.cons p911 .nil)) (by decide +kernel)
private theorem p2242291 : Nat.Prime 2242291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (1823, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p1823 .nil))))) (by decide +kernel)
private theorem p13453747 : Nat.Prime 13453747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2242291, 1)]) (.cons p2 (.cons p3 (.cons p2242291 .nil))) (by decide +kernel)
private theorem p11946927337 : Nat.Prime 11946927337 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (13453747, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p13453747 .nil)))) (by decide +kernel)
private theorem row27324 : Covered 27324 27325 :=
  one (certified_pair (j:=27324) (d:=135) p11946927067 p11946927337 (by decide +kernel))
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p395047 : Nat.Prime 395047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p11947801469 : Nat.Prime 11947801469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7561, 1), (395047, 1)]) (.cons p2 (.cons p7561 (.cons p395047 .nil))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p1377427 : Nat.Prime 1377427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (173, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p1327 .nil)))) (by decide +kernel)
private theorem p11947801799 : Nat.Prime 11947801799 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (4337, 1), (1377427, 1)]) (.cons p2 (.cons p4337 (.cons p1377427 .nil))) (by decide +kernel)
private theorem row27325 : Covered 27325 27326 :=
  one (certified_pair (j:=27325) (d:=165) p11947801469 p11947801799 (by decide +kernel))
private theorem p4051 : Nat.Prime 4051 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p11948675663 : Nat.Prime 11948675663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (107, 1), (179, 1), (4051, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p107 (.cons p179 (.cons p4051 .nil)))))) (by decide +kernel)
private theorem p108439 : Nat.Prime 108439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p53 .nil))))) (by decide +kernel)
private theorem p11948676533 : Nat.Prime 11948676533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 2), (163, 1), (108439, 1)]) (.cons p2 (.cons p13 (.cons p163 (.cons p108439 .nil)))) (by decide +kernel)
private theorem row27326 : Covered 27326 27327 :=
  one (certified_pair (j:=27326) (d:=435) p11948675663 p11948676533 (by decide +kernel))
private theorem p66653 : Nat.Prime 66653 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (877, 1)]) (.cons p2 (.cons p19 (.cons p877 .nil))) (by decide +kernel)
private theorem p99579583 : Nat.Prime 99579583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (83, 1), (66653, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p66653 .nil)))) (by decide +kernel)
private theorem p11949549961 : Nat.Prime 11949549961 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (99579583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p99579583 .nil)))) (by decide +kernel)
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p39050821 : Nat.Prime 39050821 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (29, 1), (7481, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p7481 .nil))))) (by decide +kernel)
private theorem p11949551227 : Nat.Prime 11949551227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (39050821, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p39050821 .nil)))) (by decide +kernel)
private theorem row27327 : Covered 27327 27328 :=
  one (certified_pair (j:=27327) (d:=633) p11949549961 p11949551227 (by decide +kernel))
private theorem p8761 : Nat.Prime 8761 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p853601753 : Nat.Prime 853601753 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (641, 1), (8761, 1)]) (.cons p2 (.cons p19 (.cons p641 (.cons p8761 .nil)))) (by decide +kernel)
private theorem p11950424543 : Nat.Prime 11950424543 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (853601753, 1)]) (.cons p2 (.cons p7 (.cons p853601753 .nil))) (by decide +kernel)
private theorem p10039 : Nat.Prime 10039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p239 .nil)))) (by decide +kernel)
private theorem p119504257 : Nat.Prime 119504257 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (31, 1), (10039, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p10039 .nil)))) (by decide +kernel)
private theorem p11950425701 : Nat.Prime 11950425701 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (119504257, 1)]) (.cons p2 (.cons p5 (.cons p119504257 .nil))) (by decide +kernel)
private theorem row27328 : Covered 27328 27329 :=
  one (certified_pair (j:=27328) (d:=579) p11950424543 p11950425701 (by decide +kernel))
private theorem p113051 : Nat.Prime 113051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p11951299517 : Nat.Prime 11951299517 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (107, 1), (113051, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p107 (.cons p113051 .nil))))) (by decide +kernel)
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p5693 : Nat.Prime 5693 :=
  certified_prime (a:=2) (f:=[(2, 2), (1423, 1)]) (.cons p2 (.cons p1423 .nil)) (by decide +kernel)
private theorem p1548497 : Nat.Prime 1548497 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (5693, 1)]) (.cons p2 (.cons p17 (.cons p5693 .nil))) (by decide +kernel)
private theorem p11951299847 : Nat.Prime 11951299847 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (227, 1), (1548497, 1)]) (.cons p2 (.cons p17 (.cons p227 (.cons p1548497 .nil)))) (by decide +kernel)
private theorem row27329 : Covered 27329 27330 :=
  one (certified_pair (j:=27329) (d:=165) p11951299517 p11951299847 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p449161 : Nat.Prime 449161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p197 .nil))))) (by decide +kernel)
private theorem p11952174211 : Nat.Prime 11952174211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (887, 1), (449161, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p887 (.cons p449161 .nil))))) (by decide +kernel)
private theorem p18439 : Nat.Prime 18439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p73757 : Nat.Prime 73757 :=
  certified_prime (a:=2) (f:=[(2, 2), (18439, 1)]) (.cons p2 (.cons p18439 .nil)) (by decide +kernel)
private theorem p11952174337 : Nat.Prime 11952174337 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 8), (3, 1), (211, 1), (73757, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p73757 .nil)))) (by decide +kernel)
private theorem row27330 : Covered 27330 27331 :=
  one (certified_pair (j:=27330) (d:=63) p11952174211 p11952174337 (by decide +kernel))
private theorem p81870197 : Nat.Prime 81870197 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (101, 1), (5477, 1)]) (.cons p2 (.cons p37 (.cons p101 (.cons p5477 .nil)))) (by decide +kernel)
private theorem p11953048763 : Nat.Prime 11953048763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 1), (81870197, 1)]) (.cons p2 (.cons p73 (.cons p81870197 .nil))) (by decide +kernel)
private theorem p239713 : Nat.Prime 239713 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p11953049033 : Nat.Prime 11953049033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (23, 1), (271, 1), (239713, 1)]) (.cons p2 (.cons p23 (.cons p271 (.cons p239713 .nil)))) (by decide +kernel)
private theorem row27331 : Covered 27331 27332 :=
  one (certified_pair (j:=27331) (d:=135) p11953048763 p11953049033 (by decide +kernel))
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p102563 : Nat.Prime 102563 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (2699, 1)]) (.cons p2 (.cons p19 (.cons p2699 .nil))) (by decide +kernel)
private theorem p11953922777 : Nat.Prime 11953922777 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (17, 1), (857, 1), (102563, 1)]) (.cons p2 (.cons p17 (.cons p857 (.cons p102563 .nil)))) (by decide +kernel)
private theorem p29155913 : Nat.Prime 29155913 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (223, 1), (277, 1)]) (.cons p2 (.cons p59 (.cons p223 (.cons p277 .nil)))) (by decide +kernel)
private theorem p11953924331 : Nat.Prime 11953924331 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (29155913, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p29155913 .nil)))) (by decide +kernel)
private theorem row27332 : Covered 27332 27333 :=
  one (certified_pair (j:=27332) (d:=777) p11953922777 p11953924331 (by decide +kernel))
private theorem p9109 : Nat.Prime 9109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p13554193 : Nat.Prime 13554193 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (31, 1), (9109, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p9109 .nil)))) (by decide +kernel)
private theorem p11954798227 : Nat.Prime 11954798227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (13554193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13554193 .nil)))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p249058297 : Nat.Prime 249058297 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (17, 1), (67, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 (.cons p3037 .nil))))) (by decide +kernel)
private theorem p11954798257 : Nat.Prime 11954798257 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (249058297, 1)]) (.cons p2 (.cons p3 (.cons p249058297 .nil))) (by decide +kernel)
private theorem row27333 : Covered 27333 27334 :=
  one (certified_pair (j:=27333) (d:=15) p11954798227 p11954798257 (by decide +kernel))
private theorem p16381 : Nat.Prime 16381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p11955672851 : Nat.Prime 11955672851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (1327, 1), (16381, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1327 (.cons p16381 .nil))))) (by decide +kernel)
private theorem p27329 : Nat.Prime 27329 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p15249583 : Nat.Prime 15249583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (31, 1), (27329, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p27329 .nil)))) (by decide +kernel)
private theorem p11955673073 : Nat.Prime 11955673073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 2), (15249583, 1)]) (.cons p2 (.cons p7 (.cons p15249583 .nil))) (by decide +kernel)
private theorem row27334 : Covered 27334 27335 :=
  one (certified_pair (j:=27334) (d:=111) p11955672851 p11955673073 (by decide +kernel))
private theorem p34273 : Nat.Prime 34273 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p17443 : Nat.Prime 17443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p174431 : Nat.Prime 174431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (17443, 1)]) (.cons p2 (.cons p5 (.cons p17443 .nil))) (by decide +kernel)
private theorem p11956547327 : Nat.Prime 11956547327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (34273, 1), (174431, 1)]) (.cons p2 (.cons p34273 (.cons p174431 .nil))) (by decide +kernel)
private theorem p550993 : Nat.Prime 550993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p883 .nil)))) (by decide +kernel)
private theorem p11956548101 : Nat.Prime 11956548101 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (31, 1), (550993, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p550993 .nil))))) (by decide +kernel)
private theorem row27335 : Covered 27335 27336 :=
  one (certified_pair (j:=27335) (d:=387) p11956547327 p11956548101 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p45293267 : Nat.Prime 45293267 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (281, 1), (971, 1)]) (.cons p2 (.cons p83 (.cons p281 (.cons p971 .nil)))) (by decide +kernel)
private theorem p11957422489 : Nat.Prime 11957422489 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (11, 1), (45293267, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p45293267 .nil)))) (by decide +kernel)
private theorem p77563 : Nat.Prime 77563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p139 .nil)))) (by decide +kernel)
private theorem p68720819 : Nat.Prime 68720819 :=
  certified_prime (a:=2) (f:=[(2, 1), (443, 1), (77563, 1)]) (.cons p2 (.cons p443 (.cons p77563 .nil))) (by decide +kernel)
private theorem p11957422507 : Nat.Prime 11957422507 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (68720819, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p68720819 .nil)))) (by decide +kernel)
private theorem row27336 : Covered 27336 27337 :=
  one (certified_pair (j:=27336) (d:=9) p11957422489 p11957422507 (by decide +kernel))
private theorem p16189 : Nat.Prime 16189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 .nil)))) (by decide +kernel)
private theorem p161598599 : Nat.Prime 161598599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (31, 1), (16189, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p31 (.cons p16189 .nil))))) (by decide +kernel)
private theorem p11958296327 : Nat.Prime 11958296327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (161598599, 1)]) (.cons p2 (.cons p37 (.cons p161598599 .nil))) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p9198691 : Nat.Prime 9198691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (59, 1), (5197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p5197 .nil))))) (by decide +kernel)
private theorem p11958298301 : Nat.Prime 11958298301 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 2), (13, 1), (9198691, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p9198691 .nil)))) (by decide +kernel)
private theorem row27337 : Covered 27337 27338 :=
  one (certified_pair (j:=27337) (d:=987) p11958296327 p11958298301 (by decide +kernel))
private theorem p13649 : Nat.Prime 13649 :=
  certified_prime (a:=3) (f:=[(2, 4), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p19913 : Nat.Prime 19913 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (131, 1)]) (.cons p2 (.cons p19 (.cons p131 .nil))) (by decide +kernel)
private theorem p39827 : Nat.Prime 39827 :=
  certified_prime (a:=2) (f:=[(2, 1), (19913, 1)]) (.cons p2 (.cons p19913 .nil)) (by decide +kernel)
private theorem p11959171907 : Nat.Prime 11959171907 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (13649, 1), (39827, 1)]) (.cons p2 (.cons p11 (.cons p13649 (.cons p39827 .nil)))) (by decide +kernel)
private theorem p59021 : Nat.Prime 59021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p118043 : Nat.Prime 118043 :=
  certified_prime (a:=2) (f:=[(2, 1), (59021, 1)]) (.cons p2 (.cons p59021 .nil)) (by decide +kernel)
private theorem p11959172417 : Nat.Prime 11959172417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (1583, 1), (118043, 1)]) (.cons p2 (.cons p1583 (.cons p118043 .nil))) (by decide +kernel)
private theorem row27338 : Covered 27338 27339 :=
  one (certified_pair (j:=27338) (d:=255) p11959171907 p11959172417 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p11960046913 : Nat.Prime 11960046913 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (11, 1), (643, 1), (8807, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p643 (.cons p8807 .nil))))) (by decide +kernel)
private theorem p338141 : Nat.Prime 338141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (29, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 (.cons p53 .nil))))) (by decide +kernel)
private theorem p11960047171 : Nat.Prime 11960047171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (131, 1), (338141, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 (.cons p338141 .nil))))) (by decide +kernel)
private theorem row27339 : Covered 27339 27340 :=
  one (certified_pair (j:=27339) (d:=129) p11960046913 p11960047171 (by decide +kernel))
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p832933 : Nat.Prime 832933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p3331733 : Nat.Prime 3331733 :=
  certified_prime (a:=2) (f:=[(2, 2), (832933, 1)]) (.cons p2 (.cons p832933 .nil)) (by decide +kernel)
private theorem p11960921471 : Nat.Prime 11960921471 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (359, 1), (3331733, 1)]) (.cons p2 (.cons p5 (.cons p359 (.cons p3331733 .nil)))) (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p6659 : Nat.Prime 6659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3329, 1)]) (.cons p2 (.cons p3329 .nil)) (by decide +kernel)
private theorem p449051 : Nat.Prime 449051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (1283, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1283 .nil)))) (by decide +kernel)
private theorem p11960922437 : Nat.Prime 11960922437 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (6659, 1), (449051, 1)]) (.cons p2 (.cons p6659 (.cons p449051 .nil))) (by decide +kernel)
private theorem row27340 : Covered 27340 27341 :=
  one (certified_pair (j:=27340) (d:=483) p11960921471 p11960922437 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p29959 : Nat.Prime 29959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4993, 1)]) (.cons p2 (.cons p3 (.cons p4993 .nil))) (by decide +kernel)
private theorem p1737623 : Nat.Prime 1737623 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (29959, 1)]) (.cons p2 (.cons p29 (.cons p29959 .nil))) (by decide +kernel)
private theorem p11961796733 : Nat.Prime 11961796733 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1721, 1), (1737623, 1)]) (.cons p2 (.cons p1721 (.cons p1737623 .nil))) (by decide +kernel)
private theorem p23828281 : Nat.Prime 23828281 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (19, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p1493 .nil)))))) (by decide +kernel)
private theorem p11961797063 : Nat.Prime 11961797063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (251, 1), (23828281, 1)]) (.cons p2 (.cons p251 (.cons p23828281 .nil))) (by decide +kernel)
private theorem row27341 : Covered 27341 27342 :=
  one (certified_pair (j:=27341) (d:=165) p11961796733 p11961797063 (by decide +kernel))
private theorem p86686027 : Nat.Prime 86686027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (167, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p167 (.cons p727 .nil)))))) (by decide +kernel)
private theorem p11962671727 : Nat.Prime 11962671727 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (86686027, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p86686027 .nil)))) (by decide +kernel)
private theorem p11962672021 : Nat.Prime 11962672021 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (37, 1), (233, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p233 (.cons p593 .nil))))))) (by decide +kernel)
private theorem row27342 : Covered 27342 27343 :=
  one (certified_pair (j:=27342) (d:=147) p11962671727 p11962672021 (by decide +kernel))
private theorem p81942101 : Nat.Prime 81942101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (23, 2), (1549, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p11963546747 : Nat.Prime 11963546747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (73, 1), (81942101, 1)]) (.cons p2 (.cons p73 (.cons p81942101 .nil))) (by decide +kernel)
private theorem p108791 : Nat.Prime 108791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p43 .nil))))) (by decide +kernel)
private theorem p652747 : Nat.Prime 652747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (108791, 1)]) (.cons p2 (.cons p3 (.cons p108791 .nil))) (by decide +kernel)
private theorem p11963547017 : Nat.Prime 11963547017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (29, 1), (79, 1), (652747, 1)]) (.cons p2 (.cons p29 (.cons p79 (.cons p652747 .nil)))) (by decide +kernel)
private theorem row27343 : Covered 27343 27344 :=
  one (certified_pair (j:=27343) (d:=135) p11963546747 p11963547017 (by decide +kernel))
private theorem p89527 : Nat.Prime 89527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p347 .nil)))) (by decide +kernel)
private theorem p358109 : Nat.Prime 358109 :=
  certified_prime (a:=2) (f:=[(2, 2), (89527, 1)]) (.cons p2 (.cons p89527 .nil)) (by decide +kernel)
private theorem p11964421691 : Nat.Prime 11964421691 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (257, 1), (358109, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p257 (.cons p358109 .nil))))) (by decide +kernel)
private theorem p99017 : Nat.Prime 99017 :=
  certified_prime (a:=3) (f:=[(2, 3), (12377, 1)]) (.cons p2 (.cons p12377 .nil)) (by decide +kernel)
private theorem p1495552769 : Nat.Prime 1495552769 :=
  certified_prime (a:=3) (f:=[(2, 8), (59, 1), (99017, 1)]) (.cons p2 (.cons p59 (.cons p99017 .nil))) (by decide +kernel)
private theorem p11964422153 : Nat.Prime 11964422153 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1495552769, 1)]) (.cons p2 (.cons p1495552769 .nil)) (by decide +kernel)
private theorem row27344 : Covered 27344 27345 :=
  one (certified_pair (j:=27344) (d:=231) p11964421691 p11964422153 (by decide +kernel))
private theorem p48781 : Nat.Prime 48781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p271 .nil)))) (by decide +kernel)
private theorem p11965296367 : Nat.Prime 11965296367 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13627, 1), (48781, 1)]) (.cons p2 (.cons p3 (.cons p13627 (.cons p48781 .nil)))) (by decide +kernel)
private theorem p1634603 : Nat.Prime 1634603 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (83, 1), (229, 1)]) (.cons p2 (.cons p43 (.cons p83 (.cons p229 .nil)))) (by decide +kernel)
private theorem p3269207 : Nat.Prime 3269207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1634603, 1)]) (.cons p2 (.cons p1634603 .nil)) (by decide +kernel)
private theorem p11965297621 : Nat.Prime 11965297621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (61, 1), (3269207, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p3269207 .nil))))) (by decide +kernel)
private theorem row27345 : Covered 27345 27346 :=
  one (certified_pair (j:=27345) (d:=627) p11965296367 p11965297621 (by decide +kernel))
private theorem p75629 : Nat.Prime 75629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p73 .nil)))) (by decide +kernel)
private theorem p79111 : Nat.Prime 79111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 .nil)))) (by decide +kernel)
private theorem p11966171639 : Nat.Prime 11966171639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (75629, 1), (79111, 1)]) (.cons p2 (.cons p75629 (.cons p79111 .nil))) (by decide +kernel)
private theorem p11966172557 : Nat.Prime 11966172557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (23, 2), (59, 1), (73, 1), (101, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p59 (.cons p73 (.cons p101 .nil)))))) (by decide +kernel)
private theorem row27346 : Covered 27346 27347 :=
  one (certified_pair (j:=27346) (d:=459) p11966171639 p11966172557 (by decide +kernel))
private theorem p1167289 : Nat.Prime 1167289 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (17, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2861 .nil)))) (by decide +kernel)
private theorem p11967046829 : Nat.Prime 11967046829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (233, 1), (1167289, 1)]) (.cons p2 (.cons p11 (.cons p233 (.cons p1167289 .nil)))) (by decide +kernel)
private theorem p32059 : Nat.Prime 32059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p11967047639 : Nat.Prime 11967047639 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (13, 1), (293, 1), (32059, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p293 (.cons p32059 .nil))))) (by decide +kernel)
private theorem row27347 : Covered 27347 27348 :=
  one (certified_pair (j:=27347) (d:=405) p11967046829 p11967047639 (by decide +kernel))
private theorem p285767 : Nat.Prime 285767 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (29, 1), (379, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p379 .nil)))) (by decide +kernel)
private theorem p11967921961 : Nat.Prime 11967921961 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (349, 1), (285767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 (.cons p285767 .nil))))) (by decide +kernel)
private theorem p468889 : Nat.Prime 468889 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (7, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p1994653807 : Nat.Prime 1994653807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (709, 1), (468889, 1)]) (.cons p2 (.cons p3 (.cons p709 (.cons p468889 .nil)))) (by decide +kernel)
private theorem p11967922843 : Nat.Prime 11967922843 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1994653807, 1)]) (.cons p2 (.cons p3 (.cons p1994653807 .nil))) (by decide +kernel)
private theorem row27348 : Covered 27348 27349 :=
  one (certified_pair (j:=27348) (d:=441) p11967921961 p11967922843 (by decide +kernel))
private theorem p12288293 : Nat.Prime 12288293 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (79, 1), (1051, 1)]) (.cons p2 (.cons p37 (.cons p79 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p11968797383 : Nat.Prime 11968797383 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (487, 1), (12288293, 1)]) (.cons p2 (.cons p487 (.cons p12288293 .nil))) (by decide +kernel)
private theorem p11968797821 : Nat.Prime 11968797821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (59, 1), (317, 1), (653, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p317 (.cons p653 .nil)))))) (by decide +kernel)
private theorem row27349 : Covered 27349 27350 :=
  one (certified_pair (j:=27349) (d:=219) p11968797383 p11968797821 (by decide +kernel))
private theorem p15791 : Nat.Prime 15791 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (1579, 1)]) (.cons p2 (.cons p5 (.cons p1579 .nil))) (by decide +kernel)
private theorem p11969672747 : Nat.Prime 11969672747 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (53, 1), (7151, 1), (15791, 1)]) (.cons p2 (.cons p53 (.cons p7151 (.cons p15791 .nil)))) (by decide +kernel)
private theorem p15817 : Nat.Prime 15817 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p659 .nil))) (by decide +kernel)
private theorem p18919 : Nat.Prime 18919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p11969672921 : Nat.Prime 11969672921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (15817, 1), (18919, 1)]) (.cons p2 (.cons p5 (.cons p15817 (.cons p18919 .nil)))) (by decide +kernel)
private theorem row27350 : Covered 27350 27351 :=
  one (certified_pair (j:=27350) (d:=87) p11969672747 p11969672921 (by decide +kernel))
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p13037 : Nat.Prime 13037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3259, 1)]) (.cons p2 (.cons p3259 .nil)) (by decide +kernel)
private theorem p11970547327 : Nat.Prime 11970547327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (29, 1), (1759, 1), (13037, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1759 (.cons p13037 .nil))))) (by decide +kernel)
private theorem p23751089 : Nat.Prime 23751089 :=
  certified_prime (a:=6) (f:=[(2, 4), (23, 1), (233, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p233 (.cons p277 .nil)))) (by decide +kernel)
private theorem p997545739 : Nat.Prime 997545739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (23751089, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23751089 .nil)))) (by decide +kernel)
private theorem p11970548869 : Nat.Prime 11970548869 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (997545739, 1)]) (.cons p2 (.cons p3 (.cons p997545739 .nil))) (by decide +kernel)
private theorem row27351 : Covered 27351 27352 :=
  one (certified_pair (j:=27351) (d:=771) p11970547327 p11970548869 (by decide +kernel))
private theorem p5471 : Nat.Prime 5471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p11971423361 : Nat.Prime 11971423361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (5, 1), (13, 1), (263, 1), (5471, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p263 (.cons p5471 .nil))))) (by decide +kernel)
private theorem p352100689 : Nat.Prime 352100689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (47, 1), (97, 1), (1609, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p97 (.cons p1609 .nil))))) (by decide +kernel)
private theorem p11971423427 : Nat.Prime 11971423427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (352100689, 1)]) (.cons p2 (.cons p17 (.cons p352100689 .nil))) (by decide +kernel)
private theorem row27352 : Covered 27352 27353 :=
  one (certified_pair (j:=27352) (d:=33) p11971423361 p11971423427 (by decide +kernel))
private theorem p44015801 : Nat.Prime 44015801 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (101, 1), (2179, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p11972297873 : Nat.Prime 11972297873 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (17, 1), (44015801, 1)]) (.cons p2 (.cons p17 (.cons p44015801 .nil))) (by decide +kernel)
private theorem p818339 : Nat.Prime 818339 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (67, 1), (197, 1)]) (.cons p2 (.cons p31 (.cons p67 (.cons p197 .nil)))) (by decide +kernel)
private theorem p11972299571 : Nat.Prime 11972299571 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (19, 1), (818339, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p818339 .nil)))))) (by decide +kernel)
private theorem row27353 : Covered 27353 27354 :=
  one (certified_pair (j:=27353) (d:=849) p11972297873 p11972299571 (by decide +kernel))
private theorem p6547 : Nat.Prime 6547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p1091 .nil))) (by decide +kernel)
private theorem p654701 : Nat.Prime 654701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (6547, 1)]) (.cons p2 (.cons p5 (.cons p6547 .nil))) (by decide +kernel)
private theorem p7856413 : Nat.Prime 7856413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (654701, 1)]) (.cons p2 (.cons p3 (.cons p654701 .nil))) (by decide +kernel)
private theorem p11973173413 : Nat.Prime 11973173413 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (127, 1), (7856413, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p7856413 .nil)))) (by decide +kernel)
private theorem p7907 : Nat.Prime 7907 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (67, 1)]) (.cons p2 (.cons p59 (.cons p67 .nil))) (by decide +kernel)
private theorem p11973174751 : Nat.Prime 11973174751 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (3, 2), (5, 3), (673, 1), (7907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p673 (.cons p7907 .nil))))) (by decide +kernel)
private theorem row27354 : Covered 27354 27355 :=
  one (certified_pair (j:=27354) (d:=669) p11973173413 p11973174751 (by decide +kernel))
private theorem p467371 : Nat.Prime 467371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p577 .nil)))) (by decide +kernel)
private theorem p2804227 : Nat.Prime 2804227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467371, 1)]) (.cons p2 (.cons p3 (.cons p467371 .nil))) (by decide +kernel)
private theorem p11974049291 : Nat.Prime 11974049291 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1), (2804227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p2804227 .nil))))) (by decide +kernel)
private theorem p11974049657 : Nat.Prime 11974049657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (29, 1), (61, 1), (569, 1), (1487, 1)]) (.cons p2 (.cons p29 (.cons p61 (.cons p569 (.cons p1487 .nil))))) (by decide +kernel)
private theorem row27355 : Covered 27355 27356 :=
  one (certified_pair (j:=27355) (d:=183) p11974049291 p11974049657 (by decide +kernel))
private theorem p4931 : Nat.Prime 4931 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p29587 : Nat.Prime 29587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4931, 1)]) (.cons p2 (.cons p3 (.cons p4931 .nil))) (by decide +kernel)
private theorem p124738793 : Nat.Prime 124738793 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1), (29587, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p29587 .nil)))) (by decide +kernel)
private theorem p2993731033 : Nat.Prime 2993731033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (124738793, 1)]) (.cons p2 (.cons p3 (.cons p124738793 .nil))) (by decide +kernel)
private theorem p11974924133 : Nat.Prime 11974924133 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2993731033, 1)]) (.cons p2 (.cons p2993731033 .nil)) (by decide +kernel)
private theorem p30548279 : Nat.Prime 30548279 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (149, 1), (4457, 1)]) (.cons p2 (.cons p23 (.cons p149 (.cons p4457 .nil)))) (by decide +kernel)
private theorem p61096559 : Nat.Prime 61096559 :=
  certified_prime (a:=19) (f:=[(2, 1), (30548279, 1)]) (.cons p2 (.cons p30548279 .nil)) (by decide +kernel)
private theorem p122193119 : Nat.Prime 122193119 :=
  certified_prime (a:=11) (f:=[(2, 1), (61096559, 1)]) (.cons p2 (.cons p61096559 .nil)) (by decide +kernel)
private theorem p11974925663 : Nat.Prime 11974925663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (122193119, 1)]) (.cons p2 (.cons p7 (.cons p122193119 .nil))) (by decide +kernel)
private theorem row27356 : Covered 27356 27357 :=
  one (certified_pair (j:=27356) (d:=765) p11974924133 p11974925663 (by decide +kernel))
private theorem p4588429 : Nat.Prime 4588429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (67, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p439 .nil))))) (by decide +kernel)
private theorem p11975799691 : Nat.Prime 11975799691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (29, 1), (4588429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p4588429 .nil))))) (by decide +kernel)
private theorem p1190911 : Nat.Prime 1190911 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (53, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p11975801017 : Nat.Prime 11975801017 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (419, 1), (1190911, 1)]) (.cons p2 (.cons p3 (.cons p419 (.cons p1190911 .nil)))) (by decide +kernel)
private theorem row27357 : Covered 27357 27358 :=
  one (certified_pair (j:=27357) (d:=663) p11975799691 p11975801017 (by decide +kernel))
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p212843 : Nat.Prime 212843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (661, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p661 .nil)))) (by decide +kernel)
private theorem p11976675611 : Nat.Prime 11976675611 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (17, 1), (331, 1), (212843, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p331 (.cons p212843 .nil))))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p193247 : Nat.Prime 193247 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (4201, 1)]) (.cons p2 (.cons p23 (.cons p4201 .nil))) (by decide +kernel)
private theorem p11976676073 : Nat.Prime 11976676073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (61, 1), (127, 1), (193247, 1)]) (.cons p2 (.cons p61 (.cons p127 (.cons p193247 .nil)))) (by decide +kernel)
private theorem row27358 : Covered 27358 27359 :=
  one (certified_pair (j:=27358) (d:=231) p11976675611 p11976676073 (by decide +kernel))
private theorem p25243 : Nat.Prime 25243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p11977551071 : Nat.Prime 11977551071 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (2063, 1), (25243, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p2063 (.cons p25243 .nil))))) (by decide +kernel)
private theorem p2077993 : Nat.Prime 2077993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p31 .nil))))) (by decide +kernel)
private theorem p11977551653 : Nat.Prime 11977551653 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (131, 1), (2077993, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p2077993 .nil)))) (by decide +kernel)
private theorem row27359 : Covered 27359 27360 :=
  one (certified_pair (j:=27359) (d:=291) p11977551071 p11977551653 (by decide +kernel))
private theorem p4937 : Nat.Prime 4937 :=
  certified_prime (a:=3) (f:=[(2, 3), (617, 1)]) (.cons p2 (.cons p617 .nil)) (by decide +kernel)
private theorem p17210383 : Nat.Prime 17210383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (83, 1), (4937, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p4937 .nil))))) (by decide +kernel)
private theorem p11978426569 : Nat.Prime 11978426569 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (29, 1), (17210383, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p17210383 .nil)))) (by decide +kernel)
private theorem p28319 : Nat.Prime 28319 :=
  certified_prime (a:=7) (f:=[(2, 1), (14159, 1)]) (.cons p2 (.cons p14159 .nil)) (by decide +kernel)
private theorem p11978427259 : Nat.Prime 11978427259 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (373, 1), (28319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 (.cons p28319 .nil))))) (by decide +kernel)
private theorem row27360 : Covered 27360 27361 :=
  one (certified_pair (j:=27360) (d:=345) p11978426569 p11978427259 (by decide +kernel))
private theorem p15919 : Nat.Prime 15919 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 .nil)))) (by decide +kernel)
private theorem p5989651103 : Nat.Prime 5989651103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (179, 1), (1051, 1), (15919, 1)]) (.cons p2 (.cons p179 (.cons p1051 (.cons p15919 .nil)))) (by decide +kernel)
private theorem p11979302207 : Nat.Prime 11979302207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5989651103, 1)]) (.cons p2 (.cons p5989651103 .nil)) (by decide +kernel)
private theorem p64781 : Nat.Prime 64781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p79 .nil)))) (by decide +kernel)
private theorem p44698891 : Nat.Prime 44698891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (64781, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p64781 .nil))))) (by decide +kernel)
private theorem p11979302789 : Nat.Prime 11979302789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (67, 1), (44698891, 1)]) (.cons p2 (.cons p67 (.cons p44698891 .nil))) (by decide +kernel)
private theorem row27361 : Covered 27361 27362 :=
  one (certified_pair (j:=27361) (d:=291) p11979302207 p11979302789 (by decide +kernel))
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p12953 : Nat.Prime 12953 :=
  certified_prime (a:=3) (f:=[(2, 3), (1619, 1)]) (.cons p2 (.cons p1619 .nil)) (by decide +kernel)
private theorem p11980177889 : Nat.Prime 11980177889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (4129, 1), (12953, 1)]) (.cons p2 (.cons p7 (.cons p4129 (.cons p12953 .nil)))) (by decide +kernel)
private theorem p315267851 : Nat.Prime 315267851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (53, 1), (271, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p271 (.cons p439 .nil))))) (by decide +kernel)
private theorem p11980178339 : Nat.Prime 11980178339 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (315267851, 1)]) (.cons p2 (.cons p19 (.cons p315267851 .nil))) (by decide +kernel)
private theorem row27362 : Covered 27362 27363 :=
  one (certified_pair (j:=27362) (d:=225) p11980177889 p11980178339 (by decide +kernel))
private theorem p17257 : Nat.Prime 17257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p15600329 : Nat.Prime 15600329 :=
  certified_prime (a:=3) (f:=[(2, 3), (113, 1), (17257, 1)]) (.cons p2 (.cons p113 (.cons p17257 .nil))) (by decide +kernel)
private theorem p11981052673 : Nat.Prime 11981052673 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 8), (3, 1), (15600329, 1)]) (.cons p2 (.cons p3 (.cons p15600329 .nil))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p1948139 : Nat.Prime 1948139 :=
  certified_prime (a:=2) (f:=[(2, 1), (977, 1), (997, 1)]) (.cons p2 (.cons p977 (.cons p997 .nil))) (by decide +kernel)
private theorem p11981054851 : Nat.Prime 11981054851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (41, 1), (1948139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p1948139 .nil))))) (by decide +kernel)
private theorem row27363 : Covered 27363 27364 :=
  one (certified_pair (j:=27363) (d:=1089) p11981052673 p11981054851 (by decide +kernel))
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p720241 : Nat.Prime 720241 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (3001, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3001 .nil)))) (by decide +kernel)
private theorem p11981929277 : Nat.Prime 11981929277 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (4159, 1), (720241, 1)]) (.cons p2 (.cons p4159 (.cons p720241 .nil))) (by decide +kernel)
private theorem p539921 : Nat.Prime 539921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p397 .nil)))) (by decide +kernel)
private theorem p4319369 : Nat.Prime 4319369 :=
  certified_prime (a:=3) (f:=[(2, 3), (539921, 1)]) (.cons p2 (.cons p539921 .nil)) (by decide +kernel)
private theorem p11981929607 : Nat.Prime 11981929607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (73, 1), (4319369, 1)]) (.cons p2 (.cons p19 (.cons p73 (.cons p4319369 .nil)))) (by decide +kernel)
private theorem row27364 : Covered 27364 27365 :=
  one (certified_pair (j:=27364) (d:=165) p11981929277 p11981929607 (by decide +kernel))
private theorem p42703 : Nat.Prime 42703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p647 .nil)))) (by decide +kernel)
private theorem p2995700857 : Nat.Prime 2995700857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (79, 1), (42703, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p79 (.cons p42703 .nil))))) (by decide +kernel)
private theorem p11982803429 : Nat.Prime 11982803429 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2995700857, 1)]) (.cons p2 (.cons p2995700857 .nil)) (by decide +kernel)
private theorem p20107 : Nat.Prime 20107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p855914777 : Nat.Prime 855914777 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (313, 1), (20107, 1)]) (.cons p2 (.cons p17 (.cons p313 (.cons p20107 .nil)))) (by decide +kernel)
private theorem p11982806879 : Nat.Prime 11982806879 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (855914777, 1)]) (.cons p2 (.cons p7 (.cons p855914777 .nil))) (by decide +kernel)
private theorem row27365 : Covered 27365 27366 :=
  one (certified_pair (j:=27365) (d:=1725) p11982803429 p11982806879 (by decide +kernel))
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p47554289 : Nat.Prime 47554289 :=
  certified_prime (a:=3) (f:=[(2, 4), (1303, 1), (2281, 1)]) (.cons p2 (.cons p1303 (.cons p2281 .nil))) (by decide +kernel)
private theorem p11983680829 : Nat.Prime 11983680829 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (47554289, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47554289 .nil)))) (by decide +kernel)
private theorem p2173319 : Nat.Prime 2173319 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (53, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p53 (.cons p101 .nil))))) (by decide +kernel)
private theorem p11983680967 : Nat.Prime 11983680967 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (919, 1), (2173319, 1)]) (.cons p2 (.cons p3 (.cons p919 (.cons p2173319 .nil)))) (by decide +kernel)
private theorem row27366 : Covered 27366 27367 :=
  one (certified_pair (j:=27366) (d:=69) p11983680829 p11983680967 (by decide +kernel))
private theorem p206033 : Nat.Prime 206033 :=
  certified_prime (a:=3) (f:=[(2, 4), (79, 1), (163, 1)]) (.cons p2 (.cons p79 (.cons p163 .nil))) (by decide +kernel)
private theorem p412067 : Nat.Prime 412067 :=
  certified_prime (a:=2) (f:=[(2, 1), (206033, 1)]) (.cons p2 (.cons p206033 .nil)) (by decide +kernel)
private theorem p11984556629 : Nat.Prime 11984556629 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (661, 1), (412067, 1)]) (.cons p2 (.cons p11 (.cons p661 (.cons p412067 .nil)))) (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p272376289 : Nat.Prime 272376289 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 2), (311, 1), (3041, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p3041 .nil)))) (by decide +kernel)
private theorem p5992278359 : Nat.Prime 5992278359 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (272376289, 1)]) (.cons p2 (.cons p11 (.cons p272376289 .nil))) (by decide +kernel)
private theorem p11984556719 : Nat.Prime 11984556719 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5992278359, 1)]) (.cons p2 (.cons p5992278359 .nil)) (by decide +kernel)
private theorem row27367 : Covered 27367 27368 :=
  one (certified_pair (j:=27367) (d:=45) p11984556629 p11984556719 (by decide +kernel))
private theorem p128621 : Nat.Prime 128621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p109 .nil)))) (by decide +kernel)
private theorem p1028969 : Nat.Prime 1028969 :=
  certified_prime (a:=3) (f:=[(2, 3), (128621, 1)]) (.cons p2 (.cons p128621 .nil)) (by decide +kernel)
private theorem p8231753 : Nat.Prime 8231753 :=
  certified_prime (a:=3) (f:=[(2, 3), (1028969, 1)]) (.cons p2 (.cons p1028969 .nil)) (by decide +kernel)
private theorem p1498179047 : Nat.Prime 1498179047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (8231753, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p8231753 .nil)))) (by decide +kernel)
private theorem p11985432377 : Nat.Prime 11985432377 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1498179047, 1)]) (.cons p2 (.cons p1498179047 .nil)) (by decide +kernel)
private theorem p6857 : Nat.Prime 6857 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1)]) (.cons p2 (.cons p857 .nil)) (by decide +kernel)
private theorem p5992716293 : Nat.Prime 5992716293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (73, 2), (6857, 1)]) (.cons p2 (.cons p41 (.cons p73 (.cons p6857 .nil)))) (by decide +kernel)
private theorem p11985432587 : Nat.Prime 11985432587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5992716293, 1)]) (.cons p2 (.cons p5992716293 .nil)) (by decide +kernel)
private theorem row27368 : Covered 27368 27369 :=
  one (certified_pair (j:=27368) (d:=105) p11985432377 p11985432587 (by decide +kernel))
private theorem p38417653 : Nat.Prime 38417653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1), (13, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1303 .nil))))) (by decide +kernel)
private theorem p11986307737 : Nat.Prime 11986307737 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (38417653, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p38417653 .nil)))) (by decide +kernel)
private theorem p14537 : Nat.Prime 14537 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (79, 1)]) (.cons p2 (.cons p23 (.cons p79 .nil))) (by decide +kernel)
private theorem p11986308907 : Nat.Prime 11986308907 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (31, 2), (14537, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p31 (.cons p14537 .nil)))))) (by decide +kernel)
private theorem row27369 : Covered 27369 27370 :=
  one (certified_pair (j:=27369) (d:=585) p11986307737 p11986308907 (by decide +kernel))
private theorem p72073 : Nat.Prime 72073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p4756819 : Nat.Prime 4756819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (72073, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p72073 .nil)))) (by decide +kernel)
private theorem p428113711 : Nat.Prime 428113711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (4756819, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4756819 .nil)))) (by decide +kernel)
private theorem p11987183909 : Nat.Prime 11987183909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (428113711, 1)]) (.cons p2 (.cons p7 (.cons p428113711 .nil))) (by decide +kernel)
private theorem p8191 : Nat.Prime 8191 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p731729 : Nat.Prime 731729 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (29, 1), (83, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p83 .nil)))) (by decide +kernel)
private theorem p11987184479 : Nat.Prime 11987184479 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (8191, 1), (731729, 1)]) (.cons p2 (.cons p8191 (.cons p731729 .nil))) (by decide +kernel)
private theorem row27370 : Covered 27370 27371 :=
  one (certified_pair (j:=27370) (d:=285) p11987183909 p11987184479 (by decide +kernel))
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p11988059843 : Nat.Prime 11988059843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (19, 2), (647, 1), (2333, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p647 (.cons p2333 .nil))))) (by decide +kernel)
private theorem p11988060353 : Nat.Prime 11988060353 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (127, 1), (911, 1), (1619, 1)]) (.cons p2 (.cons p127 (.cons p911 (.cons p1619 .nil)))) (by decide +kernel)
private theorem row27371 : Covered 27371 27372 :=
  one (certified_pair (j:=27371) (d:=255) p11988059843 p11988060353 (by decide +kernel))
private theorem p11988935461 : Nat.Prime 11988935461 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (41, 1), (89, 1), (18253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p89 (.cons p18253 .nil)))))) (by decide +kernel)
private theorem p152531 : Nat.Prime 152531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (2179, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2179 .nil)))) (by decide +kernel)
private theorem p1998156101 : Nat.Prime 1998156101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (131, 1), (152531, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p152531 .nil)))) (by decide +kernel)
private theorem p11988936607 : Nat.Prime 11988936607 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (1998156101, 1)]) (.cons p2 (.cons p3 (.cons p1998156101 .nil))) (by decide +kernel)
private theorem row27372 : Covered 27372 27373 :=
  one (certified_pair (j:=27372) (d:=573) p11988935461 p11988936607 (by decide +kernel))
private theorem p39440171 : Nat.Prime 39440171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (17, 1), (23, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p23 (.cons p131 .nil))))))) (by decide +kernel)
private theorem p1498726499 : Nat.Prime 1498726499 :=
  certified_prime (a:=6) (f:=[(2, 1), (19, 1), (39440171, 1)]) (.cons p2 (.cons p19 (.cons p39440171 .nil))) (by decide +kernel)
private theorem p11989811993 : Nat.Prime 11989811993 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1498726499, 1)]) (.cons p2 (.cons p1498726499 .nil)) (by decide +kernel)
private theorem p6029 : Nat.Prime 6029 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (137, 1)]) (.cons p2 (.cons p11 (.cons p137 .nil))) (by decide +kernel)
private theorem p11989812011 : Nat.Prime 11989812011 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (101, 1), (179, 1), (6029, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p101 (.cons p179 (.cons p6029 .nil)))))) (by decide +kernel)
private theorem row27373 : Covered 27373 27374 :=
  one (certified_pair (j:=27373) (d:=9) p11989811993 p11989812011 (by decide +kernel))
private theorem p22751 : Nat.Prime 22751 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p16653733 : Nat.Prime 16653733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (22751, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p22751 .nil)))) (by decide +kernel)
private theorem p166537331 : Nat.Prime 166537331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (16653733, 1)]) (.cons p2 (.cons p5 (.cons p16653733 .nil))) (by decide +kernel)
private theorem p2997671959 : Nat.Prime 2997671959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (166537331, 1)]) (.cons p2 (.cons p3 (.cons p166537331 .nil))) (by decide +kernel)
private theorem p11990687837 : Nat.Prime 11990687837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (2997671959, 1)]) (.cons p2 (.cons p2997671959 .nil)) (by decide +kernel)
private theorem p11990688167 : Nat.Prime 11990688167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (211, 1), (251, 1), (6659, 1)]) (.cons p2 (.cons p17 (.cons p211 (.cons p251 (.cons p6659 .nil))))) (by decide +kernel)
private theorem row27374 : Covered 27374 27375 :=
  one (certified_pair (j:=27374) (d:=165) p11990687837 p11990688167 (by decide +kernel))
private theorem p61723 : Nat.Prime 61723 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p617231 : Nat.Prime 617231 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (61723, 1)]) (.cons p2 (.cons p5 (.cons p61723 .nil))) (by decide +kernel)
private theorem p11991563869 : Nat.Prime 11991563869 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (1619, 1), (617231, 1)]) (.cons p2 (.cons p3 (.cons p1619 (.cons p617231 .nil)))) (by decide +kernel)
private theorem p11991564199 : Nat.Prime 11991564199 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (131, 1), (227, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p131 (.cons p227 (.cons p521 .nil)))))) (by decide +kernel)
private theorem row27375 : Covered 27375 27376 :=
  one (certified_pair (j:=27375) (d:=165) p11991563869 p11991564199 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p19697 : Nat.Prime 19697 :=
  certified_prime (a:=3) (f:=[(2, 4), (1231, 1)]) (.cons p2 (.cons p1231 .nil)) (by decide +kernel)
private theorem p11992439663 : Nat.Prime 11992439663 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (157, 1), (277, 1), (19697, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p277 (.cons p19697 .nil))))) (by decide +kernel)
private theorem p5569 : Nat.Prime 5569 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p538357 : Nat.Prime 538357 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 (.cons p29 .nil)))))) (by decide +kernel)
private theorem p11992440533 : Nat.Prime 11992440533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5569, 1), (538357, 1)]) (.cons p2 (.cons p5569 (.cons p538357 .nil))) (by decide +kernel)
private theorem row27376 : Covered 27376 27377 :=
  one (certified_pair (j:=27376) (d:=435) p11992439663 p11992440533 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p379679 : Nat.Prime 379679 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (17, 1), (859, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p859 .nil)))) (by decide +kernel)
private theorem p759359 : Nat.Prime 759359 :=
  certified_prime (a:=17) (f:=[(2, 1), (379679, 1)]) (.cons p2 (.cons p379679 .nil)) (by decide +kernel)
private theorem p11993316047 : Nat.Prime 11993316047 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (53, 1), (149, 1), (759359, 1)]) (.cons p2 (.cons p53 (.cons p149 (.cons p759359 .nil)))) (by decide +kernel)
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p173917 : Nat.Prime 173917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (4831, 1)]) (.cons p2 (.cons p3 (.cons p4831 .nil))) (by decide +kernel)
private theorem p599665817 : Nat.Prime 599665817 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1), (173917, 1)]) (.cons p2 (.cons p431 (.cons p173917 .nil))) (by decide +kernel)
private theorem p11993316341 : Nat.Prime 11993316341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (599665817, 1)]) (.cons p2 (.cons p5 (.cons p599665817 .nil))) (by decide +kernel)
private theorem row27377 : Covered 27377 27378 :=
  one (certified_pair (j:=27377) (d:=147) p11993316047 p11993316341 (by decide +kernel))
private theorem p245521 : Nat.Prime 245521 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 2), (5, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p11994191893 : Nat.Prime 11994191893 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (59, 1), (245521, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 (.cons p245521 .nil))))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p940721 : Nat.Prime 940721 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (1069, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p11994192751 : Nat.Prime 11994192751 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (17, 1), (940721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p940721 .nil))))) (by decide +kernel)
private theorem row27378 : Covered 27378 27379 :=
  one (certified_pair (j:=27378) (d:=429) p11994191893 p11994192751 (by decide +kernel))
private theorem p256579 : Nat.Prime 256579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p149 .nil))))) (by decide +kernel)
private theorem p11995068251 : Nat.Prime 11995068251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 3), (11, 1), (17, 1), (256579, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p256579 .nil))))) (by decide +kernel)
private theorem p136307599 : Nat.Prime 136307599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (29, 2), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 (.cons p227 .nil)))))) (by decide +kernel)
private theorem p11995068713 : Nat.Prime 11995068713 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (11, 1), (136307599, 1)]) (.cons p2 (.cons p11 (.cons p136307599 .nil))) (by decide +kernel)
private theorem row27379 : Covered 27379 27380 :=
  one (certified_pair (j:=27379) (d:=231) p11995068251 p11995068713 (by decide +kernel))
private theorem p30911 : Nat.Prime 30911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (11, 1), (281, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p281 .nil)))) (by decide +kernel)
private theorem p4080253 : Nat.Prime 4080253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (30911, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p30911 .nil)))) (by decide +kernel)
private theorem p171370627 : Nat.Prime 171370627 :=
  certified_prime (a:=22) (f:=[(2, 1), (3, 1), (7, 1), (4080253, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4080253 .nil)))) (by decide +kernel)
private theorem p11995943891 : Nat.Prime 11995943891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (171370627, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p171370627 .nil)))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p11995945457 : Nat.Prime 11995945457 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (11, 1), (89, 1), (347, 1), (2207, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p347 (.cons p2207 .nil))))) (by decide +kernel)
private theorem row27380 : Covered 27380 27381 :=
  one (certified_pair (j:=27380) (d:=783) p11995943891 p11995945457 (by decide +kernel))
private theorem p11996819869 : Nat.Prime 11996819869 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (19, 2), (271, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p271 (.cons p929 .nil)))))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1163159 : Nat.Prime 1163159 :=
  certified_prime (a:=7) (f:=[(2, 1), (563, 1), (1033, 1)]) (.cons p2 (.cons p563 (.cons p1033 .nil))) (by decide +kernel)
private theorem p11996821927 : Nat.Prime 11996821927 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (191, 1), (1163159, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p1163159 .nil)))) (by decide +kernel)
private theorem row27381 : Covered 27381 27382 :=
  one (certified_pair (j:=27381) (d:=1029) p11996819869 p11996821927 (by decide +kernel))
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p272674921 : Nat.Prime 272674921 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (83, 1), (3911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 (.cons p3911 .nil)))))) (by decide +kernel)
private theorem p5998848263 : Nat.Prime 5998848263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (272674921, 1)]) (.cons p2 (.cons p11 (.cons p272674921 .nil))) (by decide +kernel)
private theorem p11997696527 : Nat.Prime 11997696527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (5998848263, 1)]) (.cons p2 (.cons p5998848263 .nil)) (by decide +kernel)
private theorem p178537 : Nat.Prime 178537 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (43, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p173 .nil)))) (by decide +kernel)
private theorem p1071223 : Nat.Prime 1071223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (178537, 1)]) (.cons p2 (.cons p3 (.cons p178537 .nil))) (by decide +kernel)
private theorem p74985611 : Nat.Prime 74985611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1071223, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1071223 .nil)))) (by decide +kernel)
private theorem p599884889 : Nat.Prime 599884889 :=
  certified_prime (a:=3) (f:=[(2, 3), (74985611, 1)]) (.cons p2 (.cons p74985611 .nil)) (by decide +kernel)
private theorem p11997697781 : Nat.Prime 11997697781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (599884889, 1)]) (.cons p2 (.cons p5 (.cons p599884889 .nil))) (by decide +kernel)
private theorem row27382 : Covered 27382 27383 :=
  one (certified_pair (j:=27382) (d:=627) p11997696527 p11997697781 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p394223 : Nat.Prime 394223 :=
  certified_prime (a:=5) (f:=[(2, 1), (439, 1), (449, 1)]) (.cons p2 (.cons p439 (.cons p449 .nil))) (by decide +kernel)
private theorem p5519123 : Nat.Prime 5519123 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (394223, 1)]) (.cons p2 (.cons p7 (.cons p394223 .nil))) (by decide +kernel)
private theorem p11998573403 : Nat.Prime 11998573403 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1087, 1), (5519123, 1)]) (.cons p2 (.cons p1087 (.cons p5519123 .nil))) (by decide +kernel)
private theorem p110281 : Nat.Prime 110281 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p919 .nil)))) (by decide +kernel)
private theorem p17644961 : Nat.Prime 17644961 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (110281, 1)]) (.cons p2 (.cons p5 (.cons p110281 .nil))) (by decide +kernel)
private theorem p11998573481 : Nat.Prime 11998573481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (17644961, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p17644961 .nil)))) (by decide +kernel)
private theorem row27383 : Covered 27383 27384 :=
  one (certified_pair (j:=27383) (d:=39) p11998573403 p11998573481 (by decide +kernel))
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p11999449603 : Nat.Prime 11999449603 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (97, 1), (193, 1), (5087, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p193 (.cons p5087 .nil)))))) (by decide +kernel)
private theorem p140443 : Nat.Prime 140443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p263 .nil)))) (by decide +kernel)
private theorem p11999449921 : Nat.Prime 11999449921 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 6), (3, 1), (5, 1), (89, 1), (140443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p140443 .nil))))) (by decide +kernel)
private theorem row27384 : Covered 27384 27385 :=
  one (certified_pair (j:=27384) (d:=159) p11999449603 p11999449921 (by decide +kernel))
private theorem p9397 : Nat.Prime 9397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p12000326087 : Nat.Prime 12000326087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 2), (83, 1), (157, 1), (9397, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p157 (.cons p9397 .nil))))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p15889 : Nat.Prime 15889 :=
  certified_prime (a:=21) (f:=[(2, 4), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p12000326141 : Nat.Prime 12000326141 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (3433, 1), (15889, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3433 (.cons p15889 .nil))))) (by decide +kernel)
private theorem row27385 : Covered 27385 27386 :=
  one (certified_pair (j:=27385) (d:=27) p12000326087 p12000326141 (by decide +kernel))
private theorem p13691 : Nat.Prime 13691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 2)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p750075127 : Nat.Prime 750075127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (397, 1), (13691, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p397 (.cons p13691 .nil))))) (by decide +kernel)
private theorem p12001202033 : Nat.Prime 12001202033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (750075127, 1)]) (.cons p2 (.cons p750075127 .nil)) (by decide +kernel)
private theorem p23011 : Nat.Prime 23011 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p59 .nil))))) (by decide +kernel)
private theorem p37253 : Nat.Prime 37253 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (139, 1)]) (.cons p2 (.cons p67 (.cons p139 .nil))) (by decide +kernel)
private theorem p12001202963 : Nat.Prime 12001202963 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (23011, 1), (37253, 1)]) (.cons p2 (.cons p7 (.cons p23011 (.cons p37253 .nil)))) (by decide +kernel)
private theorem row27386 : Covered 27386 27387 :=
  one (certified_pair (j:=27386) (d:=465) p12001202033 p12001202963 (by decide +kernel))
private theorem p12002078449 : Nat.Prime 12002078449 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 4), (3, 4), (173, 1), (199, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p199 (.cons p269 .nil))))) (by decide +kernel)
private theorem p24100561 : Nat.Prime 24100561 :=
  certified_prime (a:=37) (f:=[(2, 4), (3, 2), (5, 1), (11, 1), (17, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p12002079379 : Nat.Prime 12002079379 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (24100561, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p24100561 .nil)))) (by decide +kernel)
private theorem row27387 : Covered 27387 27388 :=
  one (certified_pair (j:=27387) (d:=465) p12002078449 p12002079379 (by decide +kernel))
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p10663 : Nat.Prime 10663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1777, 1)]) (.cons p2 (.cons p3 (.cons p1777 .nil))) (by decide +kernel)
private theorem p12002955233 : Nat.Prime 12002955233 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (29, 1), (1213, 1), (10663, 1)]) (.cons p2 (.cons p29 (.cons p1213 (.cons p10663 .nil)))) (by decide +kernel)
private theorem p65479 : Nat.Prime 65479 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p12002955491 : Nat.Prime 12002955491 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (797, 1), (65479, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p797 (.cons p65479 .nil))))) (by decide +kernel)
private theorem row27388 : Covered 27388 27389 :=
  one (certified_pair (j:=27388) (d:=129) p12002955233 p12002955491 (by decide +kernel))
private theorem p36457 : Nat.Prime 36457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p12003831821 : Nat.Prime 12003831821 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (101, 1), (163, 1), (36457, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p163 (.cons p36457 .nil))))) (by decide +kernel)
private theorem p11299 : Nat.Prime 11299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p49602611 : Nat.Prime 49602611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (439, 1), (11299, 1)]) (.cons p2 (.cons p5 (.cons p439 (.cons p11299 .nil)))) (by decide +kernel)
private theorem p12003831863 : Nat.Prime 12003831863 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 2), (49602611, 1)]) (.cons p2 (.cons p11 (.cons p49602611 .nil))) (by decide +kernel)
private theorem row27389 : Covered 27389 27390 :=
  one (certified_pair (j:=27389) (d:=21) p12003831821 p12003831863 (by decide +kernel))
private theorem p21943 : Nat.Prime 21943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p53 .nil)))) (by decide +kernel)
private theorem p12004708099 : Nat.Prime 12004708099 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (19, 1), (4799, 1), (21943, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4799 (.cons p21943 .nil))))) (by decide +kernel)
private theorem p2657 : Nat.Prime 2657 :=
  certified_prime (a:=3) (f:=[(2, 5), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p12004708609 : Nat.Prime 12004708609 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 8), (3, 2), (37, 1), (53, 1), (2657, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p53 (.cons p2657 .nil))))) (by decide +kernel)
private theorem row27390 : Covered 27390 27391 :=
  one (certified_pair (j:=27390) (d:=255) p12004708099 p12004708609 (by decide +kernel))
private theorem p8663 : Nat.Prime 8663 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p8999 : Nat.Prime 8999 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p12005583899 : Nat.Prime 12005583899 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (8663, 1), (8999, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p8663 (.cons p8999 .nil))))) (by decide +kernel)
private theorem p13789 : Nat.Prime 13789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p12005585897 : Nat.Prime 12005585897 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (43, 1), (2531, 1), (13789, 1)]) (.cons p2 (.cons p43 (.cons p2531 (.cons p13789 .nil)))) (by decide +kernel)
private theorem row27391 : Covered 27391 27392 :=
  one (certified_pair (j:=27391) (d:=999) p12005583899 p12005585897 (by decide +kernel))
private theorem p7993 : Nat.Prime 7993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p751061 : Nat.Prime 751061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (47, 2)]) (.cons p2 (.cons p5 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p12006461147 : Nat.Prime 12006461147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7993, 1), (751061, 1)]) (.cons p2 (.cons p7993 (.cons p751061 .nil))) (by decide +kernel)
private theorem p2144011 : Nat.Prime 2144011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (73, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p60032309 : Nat.Prime 60032309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2144011, 1)]) (.cons p2 (.cons p7 (.cons p2144011 .nil))) (by decide +kernel)
private theorem p12006461801 : Nat.Prime 12006461801 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (5, 2), (60032309, 1)]) (.cons p2 (.cons p5 (.cons p60032309 .nil))) (by decide +kernel)
private theorem row27392 : Covered 27392 27393 :=
  one (certified_pair (j:=27392) (d:=327) p12006461147 p12006461801 (by decide +kernel))
private theorem p5683 : Nat.Prime 5683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p25153 : Nat.Prime 25153 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p12007337917 : Nat.Prime 12007337917 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (5683, 1), (25153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5683 (.cons p25153 .nil))))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p8135053 : Nat.Prime 8135053 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p773 (.cons p877 .nil)))) (by decide +kernel)
private theorem p667074347 : Nat.Prime 667074347 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (8135053, 1)]) (.cons p2 (.cons p41 (.cons p8135053 .nil))) (by decide +kernel)
private theorem p12007338247 : Nat.Prime 12007338247 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (667074347, 1)]) (.cons p2 (.cons p3 (.cons p667074347 .nil))) (by decide +kernel)
private theorem row27393 : Covered 27393 27394 :=
  one (certified_pair (j:=27393) (d:=165) p12007337917 p12007338247 (by decide +kernel))
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p130439 : Nat.Prime 130439 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 2), (11, 3)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p12008214341 : Nat.Prime 12008214341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (4603, 1), (130439, 1)]) (.cons p2 (.cons p5 (.cons p4603 (.cons p130439 .nil)))) (by decide +kernel)
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8963 : Nat.Prime 8963 :=
  certified_prime (a:=2) (f:=[(2, 1), (4481, 1)]) (.cons p2 (.cons p4481 .nil)) (by decide +kernel)
private theorem p12008215103 : Nat.Prime 12008215103 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (227, 2), (8963, 1)]) (.cons p2 (.cons p13 (.cons p227 (.cons p8963 .nil)))) (by decide +kernel)
private theorem row27394 : Covered 27394 27395 :=
  one (certified_pair (j:=27394) (d:=381) p12008214341 p12008215103 (by decide +kernel))
private theorem p24281 : Nat.Prime 24281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p607 .nil))) (by decide +kernel)
private theorem p12009091229 : Nat.Prime 12009091229 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (2027, 1), (24281, 1)]) (.cons p2 (.cons p61 (.cons p2027 (.cons p24281 .nil)))) (by decide +kernel)
private theorem p70001 : Nat.Prime 70001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 4), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p6004545779 : Nat.Prime 6004545779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (557, 1), (70001, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p557 (.cons p70001 .nil))))) (by decide +kernel)
private theorem p12009091559 : Nat.Prime 12009091559 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (6004545779, 1)]) (.cons p2 (.cons p6004545779 .nil)) (by decide +kernel)
private theorem row27395 : Covered 27395 27396 :=
  one (certified_pair (j:=27395) (d:=165) p12009091229 p12009091559 (by decide +kernel))
private theorem p3547 : Nat.Prime 3547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p524957 : Nat.Prime 524957 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (3547, 1)]) (.cons p2 (.cons p37 (.cons p3547 .nil))) (by decide +kernel)
private theorem p12009966247 : Nat.Prime 12009966247 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (41, 1), (524957, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p41 (.cons p524957 .nil))))) (by decide +kernel)
private theorem p10139 : Nat.Prime 10139 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (137, 1)]) (.cons p2 (.cons p37 (.cons p137 .nil))) (by decide +kernel)
private theorem p9871 : Nat.Prime 9871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 .nil))))) (by decide +kernel)
private theorem p98711 : Nat.Prime 98711 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (9871, 1)]) (.cons p2 (.cons p5 (.cons p9871 .nil))) (by decide +kernel)
private theorem p12009969949 : Nat.Prime 12009969949 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 1), (10139, 1), (98711, 1)]) (.cons p2 (.cons p3 (.cons p10139 (.cons p98711 .nil)))) (by decide +kernel)
private theorem row27396 : Covered 27396 27397 :=
  one (certified_pair (j:=27396) (d:=1851) p12009966247 p12009969949 (by decide +kernel))
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p23186957 : Nat.Prime 23186957 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1), (2953, 1)]) (.cons p2 (.cons p13 (.cons p151 (.cons p2953 .nil)))) (by decide +kernel)
private theorem p12010843727 : Nat.Prime 12010843727 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (23186957, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p23186957 .nil)))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p25639 : Nat.Prime 25639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4273, 1)]) (.cons p2 (.cons p3 (.cons p4273 .nil))) (by decide +kernel)
private theorem p12010845941 : Nat.Prime 12010845941 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (397, 1), (25639, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p397 (.cons p25639 .nil))))) (by decide +kernel)
private theorem row27397 : Covered 27397 27398 :=
  one (certified_pair (j:=27397) (d:=1107) p12010843727 p12010845941 (by decide +kernel))
private theorem p1232983 : Nat.Prime 1232983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (43, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p59 .nil)))) (by decide +kernel)
private theorem p12011720387 : Nat.Prime 12011720387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4871, 1), (1232983, 1)]) (.cons p2 (.cons p4871 (.cons p1232983 .nil))) (by decide +kernel)
private theorem p20011 : Nat.Prime 20011 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p12011722817 : Nat.Prime 12011722817 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (83, 1), (113, 1), (20011, 1)]) (.cons p2 (.cons p83 (.cons p113 (.cons p20011 .nil)))) (by decide +kernel)
private theorem row27398 : Covered 27398 27399 :=
  one (certified_pair (j:=27398) (d:=1215) p12011720387 p12011722817 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p21727 : Nat.Prime 21727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p12012597577 : Nat.Prime 12012597577 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (1097, 1), (21727, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1097 (.cons p21727 .nil))))) (by decide +kernel)
private theorem p54013 : Nat.Prime 54013 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p643 .nil)))) (by decide +kernel)
private theorem p12012599227 : Nat.Prime 12012599227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (101, 1), (367, 1), (54013, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p367 (.cons p54013 .nil))))) (by decide +kernel)
private theorem row27399 : Covered 27399 27400 :=
  one (certified_pair (j:=27399) (d:=825) p12012597577 p12012599227 (by decide +kernel))
private theorem p456439 : Nat.Prime 456439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (127, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p599 .nil)))) (by decide +kernel)
private theorem p12013474481 : Nat.Prime 12013474481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (47, 1), (456439, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 (.cons p456439 .nil))))) (by decide +kernel)
private theorem p35221 : Nat.Prime 35221 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p587 .nil)))) (by decide +kernel)
private theorem p774863 : Nat.Prime 774863 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (35221, 1)]) (.cons p2 (.cons p11 (.cons p35221 .nil))) (by decide +kernel)
private theorem p353337529 : Nat.Prime 353337529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (774863, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p774863 .nil)))) (by decide +kernel)
private theorem p12013475987 : Nat.Prime 12013475987 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (17, 1), (353337529, 1)]) (.cons p2 (.cons p17 (.cons p353337529 .nil))) (by decide +kernel)
private theorem row27400 : Covered 27400 27401 :=
  one (certified_pair (j:=27400) (d:=753) p12013474481 p12013475987 (by decide +kernel))
private theorem p53591 : Nat.Prime 53591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (233, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p233 .nil)))) (by decide +kernel)
private theorem p12014351927 : Nat.Prime 12014351927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (197, 1), (569, 1), (53591, 1)]) (.cons p2 (.cons p197 (.cons p569 (.cons p53591 .nil)))) (by decide +kernel)
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p150881 : Nat.Prime 150881 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12014352269 : Nat.Prime 12014352269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (1171, 1), (150881, 1)]) (.cons p2 (.cons p17 (.cons p1171 (.cons p150881 .nil)))) (by decide +kernel)
private theorem row27401 : Covered 27401 27402 :=
  one (certified_pair (j:=27401) (d:=171) p12014351927 p12014352269 (by decide +kernel))
private theorem p6091 : Nat.Prime 6091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 .nil))))) (by decide +kernel)
private theorem p44500847 : Nat.Prime 44500847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (281, 1), (6091, 1)]) (.cons p2 (.cons p13 (.cons p281 (.cons p6091 .nil)))) (by decide +kernel)
private theorem p12015228691 : Nat.Prime 12015228691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (44500847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p44500847 .nil)))) (by decide +kernel)
private theorem p160357 : Nat.Prime 160357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p83 .nil))))) (by decide +kernel)
private theorem p12015229297 : Nat.Prime 12015229297 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (223, 1), (160357, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p223 (.cons p160357 .nil))))) (by decide +kernel)
private theorem row27402 : Covered 27402 27403 :=
  one (certified_pair (j:=27402) (d:=303) p12015228691 p12015229297 (by decide +kernel))
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p805369 : Nat.Prime 805369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1459 .nil)))) (by decide +kernel)
private theorem p12016105481 : Nat.Prime 12016105481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (373, 1), (805369, 1)]) (.cons p2 (.cons p5 (.cons p373 (.cons p805369 .nil)))) (by decide +kernel)
private theorem p15053 : Nat.Prime 15053 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (71, 1)]) (.cons p2 (.cons p53 (.cons p71 .nil))) (by decide +kernel)
private theorem p632227 : Nat.Prime 632227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (15053, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p15053 .nil)))) (by decide +kernel)
private theorem p12016106363 : Nat.Prime 12016106363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (43, 1), (632227, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p43 (.cons p632227 .nil))))) (by decide +kernel)
private theorem row27403 : Covered 27403 27404 :=
  one (certified_pair (j:=27403) (d:=441) p12016105481 p12016106363 (by decide +kernel))
private theorem p21306707 : Nat.Prime 21306707 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (367357, 1)]) (.cons p2 (.cons p29 (.cons p367357 .nil))) (by decide +kernel)
private theorem p127840243 : Nat.Prime 127840243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (21306707, 1)]) (.cons p2 (.cons p3 (.cons p21306707 .nil))) (by decide +kernel)
private theorem p12016982843 : Nat.Prime 12016982843 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (127840243, 1)]) (.cons p2 (.cons p47 (.cons p127840243 .nil))) (by decide +kernel)
private theorem p6917 : Nat.Prime 6917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p55337 : Nat.Prime 55337 :=
  certified_prime (a:=3) (f:=[(2, 3), (6917, 1)]) (.cons p2 (.cons p6917 .nil)) (by decide +kernel)
private theorem p12016982921 : Nat.Prime 12016982921 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (61, 1), (89, 1), (55337, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p89 (.cons p55337 .nil))))) (by decide +kernel)
private theorem row27404 : Covered 27404 27405 :=
  one (certified_pair (j:=27404) (d:=39) p12016982843 p12016982921 (by decide +kernel))
private theorem p157951 : Nat.Prime 157951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12017859787 : Nat.Prime 12017859787 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (1409, 1), (157951, 1)]) (.cons p2 (.cons p3 (.cons p1409 (.cons p157951 .nil)))) (by decide +kernel)
private theorem p9007 : Nat.Prime 9007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p79 .nil)))) (by decide +kernel)
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p12017859961 : Nat.Prime 12017859961 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (9007, 1), (11119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9007 (.cons p11119 .nil))))) (by decide +kernel)
private theorem row27405 : Covered 27405 27406 :=
  one (certified_pair (j:=27405) (d:=87) p12017859787 p12017859961 (by decide +kernel))
private theorem p7853 : Nat.Prime 7853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (151, 1)]) (.cons p2 (.cons p13 (.cons p151 .nil))) (by decide +kernel)
private theorem p4444799 : Nat.Prime 4444799 :=
  certified_prime (a:=7) (f:=[(2, 1), (283, 1), (7853, 1)]) (.cons p2 (.cons p283 (.cons p7853 .nil))) (by decide +kernel)
private theorem p462259097 : Nat.Prime 462259097 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (4444799, 1)]) (.cons p2 (.cons p13 (.cons p4444799 .nil))) (by decide +kernel)
private theorem p12018736523 : Nat.Prime 12018736523 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (462259097, 1)]) (.cons p2 (.cons p13 (.cons p462259097 .nil))) (by decide +kernel)
private theorem p95581 : Nat.Prime 95581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p1502342159 : Nat.Prime 1502342159 :=
  certified_prime (a:=13) (f:=[(2, 1), (29, 1), (271, 1), (95581, 1)]) (.cons p2 (.cons p29 (.cons p271 (.cons p95581 .nil)))) (by decide +kernel)
private theorem p12018737273 : Nat.Prime 12018737273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1502342159, 1)]) (.cons p2 (.cons p1502342159 .nil)) (by decide +kernel)
private theorem row27406 : Covered 27406 27407 :=
  one (certified_pair (j:=27406) (d:=375) p12018736523 p12018737273 (by decide +kernel))
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p30197 : Nat.Prime 30197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7549, 1)]) (.cons p2 (.cons p7549 .nil)) (by decide +kernel)
private theorem p1201961389 : Nat.Prime 1201961389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (107, 1), (30197, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p107 (.cons p30197 .nil))))) (by decide +kernel)
private theorem p12019613891 : Nat.Prime 12019613891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1201961389, 1)]) (.cons p2 (.cons p5 (.cons p1201961389 .nil))) (by decide +kernel)
private theorem p9884551 : Nat.Prime 9884551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (37, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p137 .nil)))))) (by decide +kernel)
private theorem p12019614017 : Nat.Prime 12019614017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (19, 1), (9884551, 1)]) (.cons p2 (.cons p19 (.cons p9884551 .nil))) (by decide +kernel)
private theorem row27407 : Covered 27407 27408 :=
  one (certified_pair (j:=27407) (d:=63) p12019613891 p12019614017 (by decide +kernel))
private theorem p179969 : Nat.Prime 179969 :=
  certified_prime (a:=3) (f:=[(2, 8), (19, 1), (37, 1)]) (.cons p2 (.cons p19 (.cons p37 .nil))) (by decide +kernel)
private theorem p7918637 : Nat.Prime 7918637 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (179969, 1)]) (.cons p2 (.cons p11 (.cons p179969 .nil))) (by decide +kernel)
private theorem p12020490967 : Nat.Prime 12020490967 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (23, 1), (7918637, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p7918637 .nil))))) (by decide +kernel)
private theorem p5351 : Nat.Prime 5351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p2568481 : Nat.Prime 2568481 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (5351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5351 .nil)))) (by decide +kernel)
private theorem p333902531 : Nat.Prime 333902531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (2568481, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2568481 .nil)))) (by decide +kernel)
private theorem p12020491117 : Nat.Prime 12020491117 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 2), (333902531, 1)]) (.cons p2 (.cons p3 (.cons p333902531 .nil))) (by decide +kernel)
private theorem row27408 : Covered 27408 27409 :=
  one (certified_pair (j:=27408) (d:=75) p12020490967 p12020491117 (by decide +kernel))
private theorem p27407 : Nat.Prime 27407 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (193, 1)]) (.cons p2 (.cons p71 (.cons p193 .nil))) (by decide +kernel)
private theorem p3005341993 : Nat.Prime 3005341993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1523, 1), (27407, 1)]) (.cons p2 (.cons p3 (.cons p1523 (.cons p27407 .nil)))) (by decide +kernel)
private theorem p12021367973 : Nat.Prime 12021367973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3005341993, 1)]) (.cons p2 (.cons p3005341993 .nil)) (by decide +kernel)
private theorem p634373 : Nat.Prime 634373 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (491, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p491 .nil)))) (by decide +kernel)
private theorem p12021368351 : Nat.Prime 12021368351 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (379, 1), (634373, 1)]) (.cons p2 (.cons p5 (.cons p379 (.cons p634373 .nil)))) (by decide +kernel)
private theorem row27409 : Covered 27409 27410 :=
  one (certified_pair (j:=27409) (d:=189) p12021367973 p12021368351 (by decide +kernel))
private theorem p43271 : Nat.Prime 43271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (4327, 1)]) (.cons p2 (.cons p5 (.cons p4327 .nil))) (by decide +kernel)
private theorem p3375139 : Nat.Prime 3375139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (43271, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43271 .nil)))) (by decide +kernel)
private theorem p12022245119 : Nat.Prime 12022245119 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (13, 1), (137, 1), (3375139, 1)]) (.cons p2 (.cons p13 (.cons p137 (.cons p3375139 .nil)))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p9391 : Nat.Prime 9391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p313 .nil)))) (by decide +kernel)
private theorem p12022245509 : Nat.Prime 12022245509 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (3517, 1), (9391, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p3517 (.cons p9391 .nil))))) (by decide +kernel)
private theorem row27410 : Covered 27410 27411 :=
  one (certified_pair (j:=27410) (d:=195) p12022245119 p12022245509 (by decide +kernel))
private theorem p47710799 : Nat.Prime 47710799 :=
  certified_prime (a:=11) (f:=[(2, 1), (31, 1), (41, 1), (137, 2)]) (.cons p2 (.cons p31 (.cons p41 (.cons p137 .nil)))) (by decide +kernel)
private theorem p12023121349 : Nat.Prime 12023121349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (47710799, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47710799 .nil)))) (by decide +kernel)
private theorem p1518071 : Nat.Prime 1518071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (59, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p59 (.cons p83 .nil))))) (by decide +kernel)
private theorem p9108427 : Nat.Prime 9108427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1518071, 1)]) (.cons p2 (.cons p3 (.cons p1518071 .nil))) (by decide +kernel)
private theorem p2003853941 : Nat.Prime 2003853941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (9108427, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p9108427 .nil)))) (by decide +kernel)
private theorem p12023123647 : Nat.Prime 12023123647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (2003853941, 1)]) (.cons p2 (.cons p3 (.cons p2003853941 .nil))) (by decide +kernel)
private theorem row27411 : Covered 27411 27412 :=
  one (certified_pair (j:=27411) (d:=1149) p12023121349 p12023123647 (by decide +kernel))
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p12023998757 : Nat.Prime 12023998757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (67, 1), (103, 1), (5657, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p67 (.cons p103 (.cons p5657 .nil)))))) (by decide +kernel)
private theorem p161461 : Nat.Prime 161461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p12024000671 : Nat.Prime 12024000671 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (677, 1), (161461, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p677 (.cons p161461 .nil))))) (by decide +kernel)
private theorem row27412 : Covered 27412 27413 :=
  one (certified_pair (j:=27412) (d:=957) p12023998757 p12024000671 (by decide +kernel))
private theorem p6012438461 : Nat.Prime 6012438461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (113, 1), (389, 1), (977, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p113 (.cons p389 (.cons p977 .nil)))))) (by decide +kernel)
private theorem p12024876923 : Nat.Prime 12024876923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6012438461, 1)]) (.cons p2 (.cons p6012438461 .nil)) (by decide +kernel)
private theorem p12024877001 : Nat.Prime 12024877001 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 3), (1237, 1), (9721, 1)]) (.cons p2 (.cons p5 (.cons p1237 (.cons p9721 .nil)))) (by decide +kernel)
private theorem row27413 : Covered 27413 27414 :=
  one (certified_pair (j:=27413) (d:=39) p12024876923 p12024877001 (by decide +kernel))
private theorem p21739 : Nat.Prime 21739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3623, 1)]) (.cons p2 (.cons p3 (.cons p3623 .nil))) (by decide +kernel)
private theorem p46099 : Nat.Prime 46099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p197 .nil)))) (by decide +kernel)
private theorem p12025753933 : Nat.Prime 12025753933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (21739, 1), (46099, 1)]) (.cons p2 (.cons p3 (.cons p21739 (.cons p46099 .nil)))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1406521 : Nat.Prime 1406521 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (3907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3907 .nil)))) (by decide +kernel)
private theorem p12025754551 : Nat.Prime 12025754551 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (19, 1), (1406521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1406521 .nil))))) (by decide +kernel)
private theorem row27414 : Covered 27414 27415 :=
  one (certified_pair (j:=27414) (d:=309) p12025753933 p12025754551 (by decide +kernel))
private theorem p7451 : Nat.Prime 7451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (149, 1)]) (.cons p2 (.cons p5 (.cons p149 .nil))) (by decide +kernel)
private theorem p149021 : Nat.Prime 149021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7451, 1)]) (.cons p2 (.cons p5 (.cons p7451 .nil))) (by decide +kernel)
private theorem p298043 : Nat.Prime 298043 :=
  certified_prime (a:=2) (f:=[(2, 1), (149021, 1)]) (.cons p2 (.cons p149021 .nil)) (by decide +kernel)
private theorem p12026631137 : Nat.Prime 12026631137 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (13, 1), (97, 1), (298043, 1)]) (.cons p2 (.cons p13 (.cons p97 (.cons p298043 .nil)))) (by decide +kernel)
private theorem p17911 : Nat.Prime 17911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p199 .nil)))) (by decide +kernel)
private theorem p107467 : Nat.Prime 107467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17911, 1)]) (.cons p2 (.cons p3 (.cons p17911 .nil))) (by decide +kernel)
private theorem p12026631971 : Nat.Prime 12026631971 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (19, 2), (31, 1), (107467, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 (.cons p107467 .nil))))) (by decide +kernel)
private theorem row27415 : Covered 27415 27416 :=
  one (certified_pair (j:=27415) (d:=417) p12026631137 p12026631971 (by decide +kernel))
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p48473 : Nat.Prime 48473 :=
  certified_prime (a:=3) (f:=[(2, 3), (73, 1), (83, 1)]) (.cons p2 (.cons p73 (.cons p83 .nil))) (by decide +kernel)
private theorem p1503438569 : Nat.Prime 1503438569 :=
  certified_prime (a:=3) (f:=[(2, 3), (3877, 1), (48473, 1)]) (.cons p2 (.cons p3877 (.cons p48473 .nil))) (by decide +kernel)
private theorem p12027508553 : Nat.Prime 12027508553 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1503438569, 1)]) (.cons p2 (.cons p1503438569 .nil)) (by decide +kernel)
private theorem p29624407 : Nat.Prime 29624407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (61, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p61 (.cons p373 .nil)))))) (by decide +kernel)
private theorem p12027509243 : Nat.Prime 12027509243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (29624407, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p29624407 .nil)))) (by decide +kernel)
private theorem row27416 : Covered 27416 27417 :=
  one (certified_pair (j:=27416) (d:=345) p12027508553 p12027509243 (by decide +kernel))
private theorem p13633 : Nat.Prime 13633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p81799 : Nat.Prime 81799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13633, 1)]) (.cons p2 (.cons p3 (.cons p13633 .nil))) (by decide +kernel)
private theorem p1799579 : Nat.Prime 1799579 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (81799, 1)]) (.cons p2 (.cons p11 (.cons p81799 .nil))) (by decide +kernel)
private theorem p12028386037 : Nat.Prime 12028386037 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 2), (3, 1), (557, 1), (1799579, 1)]) (.cons p2 (.cons p3 (.cons p557 (.cons p1799579 .nil)))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p106663 : Nat.Prime 106663 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p613 .nil)))) (by decide +kernel)
private theorem p12028386511 : Nat.Prime 12028386511 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (179, 1), (106663, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p179 (.cons p106663 .nil)))))) (by decide +kernel)
private theorem row27417 : Covered 27417 27418 :=
  one (certified_pair (j:=27417) (d:=237) p12028386037 p12028386511 (by decide +kernel))
private theorem p7913989 : Nat.Prime 7913989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (367, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p367 (.cons p599 .nil)))) (by decide +kernel)
private theorem p6014631641 : Nat.Prime 6014631641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (7913989, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p7913989 .nil)))) (by decide +kernel)
private theorem p12029263283 : Nat.Prime 12029263283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6014631641, 1)]) (.cons p2 (.cons p6014631641 .nil)) (by decide +kernel)
private theorem p65921 : Nat.Prime 65921 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p12029264081 : Nat.Prime 12029264081 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (2281, 1), (65921, 1)]) (.cons p2 (.cons p5 (.cons p2281 (.cons p65921 .nil)))) (by decide +kernel)
private theorem row27418 : Covered 27418 27419 :=
  one (certified_pair (j:=27418) (d:=399) p12029263283 p12029264081 (by decide +kernel))
private theorem p885611 : Nat.Prime 885611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (83, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p97 .nil))))) (by decide +kernel)
private theorem p10627333 : Nat.Prime 10627333 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (885611, 1)]) (.cons p2 (.cons p3 (.cons p885611 .nil))) (by decide +kernel)
private theorem p12030140957 : Nat.Prime 12030140957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (283, 1), (10627333, 1)]) (.cons p2 (.cons p283 (.cons p10627333 .nil))) (by decide +kernel)
private theorem p8317 : Nat.Prime 8317 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p51659 : Nat.Prime 51659 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (1123, 1)]) (.cons p2 (.cons p23 (.cons p1123 .nil))) (by decide +kernel)
private theorem p6015070643 : Nat.Prime 6015070643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (8317, 1), (51659, 1)]) (.cons p2 (.cons p7 (.cons p8317 (.cons p51659 .nil)))) (by decide +kernel)
private theorem p12030141287 : Nat.Prime 12030141287 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6015070643, 1)]) (.cons p2 (.cons p6015070643 .nil)) (by decide +kernel)
private theorem row27419 : Covered 27419 27420 :=
  one (certified_pair (j:=27419) (d:=165) p12030140957 p12030141287 (by decide +kernel))
private theorem p582221 : Nat.Prime 582221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (43, 1), (677, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p677 .nil)))) (by decide +kernel)
private theorem p3493327 : Nat.Prime 3493327 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (582221, 1)]) (.cons p2 (.cons p3 (.cons p582221 .nil))) (by decide +kernel)
private theorem p12031018189 : Nat.Prime 12031018189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (41, 1), (3493327, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p3493327 .nil))))) (by decide +kernel)
private theorem p86579 : Nat.Prime 86579 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (593, 1)]) (.cons p2 (.cons p73 (.cons p593 .nil))) (by decide +kernel)
private theorem p10389481 : Nat.Prime 10389481 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (86579, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p86579 .nil)))) (by decide +kernel)
private theorem p12031018999 : Nat.Prime 12031018999 :=
  certified_prime_with_fuel (fuel:=34) (a:=21) (f:=[(2, 1), (3, 1), (193, 1), (10389481, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p10389481 .nil)))) (by decide +kernel)
private theorem row27420 : Covered 27420 27421 :=
  one (certified_pair (j:=27420) (d:=405) p12031018189 p12031018999 (by decide +kernel))
private theorem p5204107 : Nat.Prime 5204107 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (131, 1), (2207, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p2207 .nil)))) (by decide +kernel)
private theorem p176939639 : Nat.Prime 176939639 :=
  certified_prime (a:=7) (f:=[(2, 1), (17, 1), (5204107, 1)]) (.cons p2 (.cons p17 (.cons p5204107 .nil))) (by decide +kernel)
private theorem p12031895453 : Nat.Prime 12031895453 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (176939639, 1)]) (.cons p2 (.cons p17 (.cons p176939639 .nil))) (by decide +kernel)
private theorem p6701 : Nat.Prime 6701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p53609 : Nat.Prime 53609 :=
  certified_prime (a:=3) (f:=[(2, 3), (6701, 1)]) (.cons p2 (.cons p6701 .nil)) (by decide +kernel)
private theorem p12031896743 : Nat.Prime 12031896743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (293, 1), (383, 1), (53609, 1)]) (.cons p2 (.cons p293 (.cons p383 (.cons p53609 .nil)))) (by decide +kernel)
private theorem row27421 : Covered 27421 27422 :=
  one (certified_pair (j:=27421) (d:=645) p12031895453 p12031896743 (by decide +kernel))
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p44029 : Nat.Prime 44029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1223, 1)]) (.cons p2 (.cons p3 (.cons p1223 .nil))) (by decide +kernel)
private theorem p12032773469 : Nat.Prime 12032773469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (4019, 1), (44029, 1)]) (.cons p2 (.cons p17 (.cons p4019 (.cons p44029 .nil)))) (by decide +kernel)
private theorem p40283 : Nat.Prime 40283 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1831, 1)]) (.cons p2 (.cons p11 (.cons p1831 .nil))) (by decide +kernel)
private theorem p12032773799 : Nat.Prime 12032773799 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (233, 1), (641, 1), (40283, 1)]) (.cons p2 (.cons p233 (.cons p641 (.cons p40283 .nil)))) (by decide +kernel)
private theorem row27422 : Covered 27422 27423 :=
  one (certified_pair (j:=27422) (d:=165) p12032773469 p12032773799 (by decide +kernel))
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p7607 : Nat.Prime 7607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3803, 1)]) (.cons p2 (.cons p3803 .nil)) (by decide +kernel)
private theorem p12033650227 : Nat.Prime 12033650227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (1193, 1), (7607, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p1193 (.cons p7607 .nil)))))) (by decide +kernel)
private theorem p3733 : Nat.Prime 3733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p918319 : Nat.Prime 918319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (41, 1), (3733, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3733 .nil)))) (by decide +kernel)
private theorem p12033652177 : Nat.Prime 12033652177 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 4), (3, 2), (7, 1), (13, 1), (918319, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p918319 .nil))))) (by decide +kernel)
private theorem row27423 : Covered 27423 27424 :=
  one (certified_pair (j:=27423) (d:=975) p12033650227 p12033652177 (by decide +kernel))
private theorem p971153 : Nat.Prime 971153 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p29 .nil))))) (by decide +kernel)
private theorem p12034527977 : Nat.Prime 12034527977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1549, 1), (971153, 1)]) (.cons p2 (.cons p1549 (.cons p971153 .nil))) (by decide +kernel)
private theorem p224617 : Nat.Prime 224617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 .nil)))) (by decide +kernel)
private theorem p12034529627 : Nat.Prime 12034529627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (43, 1), (89, 1), (224617, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p89 (.cons p224617 .nil))))) (by decide +kernel)
private theorem row27424 : Covered 27424 27425 :=
  one (certified_pair (j:=27424) (d:=825) p12034527977 p12034529627 (by decide +kernel))
private theorem p19537997 : Nat.Prime 19537997 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (43, 1), (3917, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p3917 .nil)))) (by decide +kernel)
private theorem p273531959 : Nat.Prime 273531959 :=
  certified_prime (a:=14) (f:=[(2, 1), (7, 1), (19537997, 1)]) (.cons p2 (.cons p7 (.cons p19537997 .nil))) (by decide +kernel)
private theorem p12035406197 : Nat.Prime 12035406197 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 1), (273531959, 1)]) (.cons p2 (.cons p11 (.cons p273531959 .nil))) (by decide +kernel)
private theorem p12035406671 : Nat.Prime 12035406671 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (71, 1), (571, 1), (4241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p571 (.cons p4241 .nil)))))) (by decide +kernel)
private theorem row27425 : Covered 27425 27426 :=
  one (certified_pair (j:=27425) (d:=237) p12035406197 p12035406671 (by decide +kernel))
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p364537 : Nat.Prime 364537 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 2), (61, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p83 .nil)))) (by decide +kernel)
private theorem p12036282667 : Nat.Prime 12036282667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5503, 1), (364537, 1)]) (.cons p2 (.cons p3 (.cons p5503 (.cons p364537 .nil)))) (by decide +kernel)
private theorem p58787 : Nat.Prime 58787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p12036285529 : Nat.Prime 12036285529 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 3), (3, 1), (19, 1), (449, 1), (58787, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p449 (.cons p58787 .nil))))) (by decide +kernel)
private theorem row27426 : Covered 27426 27427 :=
  one (certified_pair (j:=27426) (d:=1431) p12036282667 p12036285529 (by decide +kernel))
private theorem p20231 : Nat.Prime 20231 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (7, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p42499 : Nat.Prime 42499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p12037161767 : Nat.Prime 12037161767 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (20231, 1), (42499, 1)]) (.cons p2 (.cons p7 (.cons p20231 (.cons p42499 .nil)))) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p23741 : Nat.Prime 23741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p1187 .nil))) (by decide +kernel)
private theorem p12037161821 : Nat.Prime 12037161821 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (101, 1), (251, 1), (23741, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p251 (.cons p23741 .nil))))) (by decide +kernel)
private theorem row27427 : Covered 27427 27428 :=
  one (certified_pair (j:=27427) (d:=27) p12037161767 p12037161821 (by decide +kernel))
private theorem p697453 : Nat.Prime 697453 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (19, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 .nil))))) (by decide +kernel)
private theorem p12038038781 : Nat.Prime 12038038781 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (863, 1), (697453, 1)]) (.cons p2 (.cons p5 (.cons p863 (.cons p697453 .nil)))) (by decide +kernel)
private theorem p16651 : Nat.Prime 16651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p361481 : Nat.Prime 361481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (1291, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p12038040263 : Nat.Prime 12038040263 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (16651, 1), (361481, 1)]) (.cons p2 (.cons p16651 (.cons p361481 .nil))) (by decide +kernel)
private theorem row27428 : Covered 27428 27429 :=
  one (certified_pair (j:=27428) (d:=741) p12038038781 p12038040263 (by decide +kernel))
private theorem p9883 : Nat.Prime 9883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p12689 : Nat.Prime 12689 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (61, 1)]) (.cons p2 (.cons p13 (.cons p61 .nil))) (by decide +kernel)
private theorem p12038917153 : Nat.Prime 12038917153 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (9883, 1), (12689, 1)]) (.cons p2 (.cons p3 (.cons p9883 (.cons p12689 .nil)))) (by decide +kernel)
private theorem p127033 : Nat.Prime 127033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (67, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p79 .nil)))) (by decide +kernel)
private theorem p12038917411 : Nat.Prime 12038917411 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 6), (5, 1), (13, 1), (127033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p127033 .nil))))) (by decide +kernel)
private theorem row27429 : Covered 27429 27430 :=
  one (certified_pair (j:=27429) (d:=129) p12038917153 p12038917411 (by decide +kernel))
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p12039795041 : Nat.Prime 12039795041 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 5), (5, 1), (7, 1), (13, 1), (211, 1), (3919, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p211 (.cons p3919 .nil)))))) (by decide +kernel)
private theorem p43963 : Nat.Prime 43963 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (17, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p431 .nil)))) (by decide +kernel)
private theorem p12039795107 : Nat.Prime 12039795107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (149, 1), (919, 1), (43963, 1)]) (.cons p2 (.cons p149 (.cons p919 (.cons p43963 .nil)))) (by decide +kernel)
private theorem row27430 : Covered 27430 27431 :=
  one (certified_pair (j:=27430) (d:=33) p12039795041 p12039795107 (by decide +kernel))
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12040672757 : Nat.Prime 12040672757 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (37, 1), (461, 1), (1483, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p37 (.cons p461 (.cons p1483 .nil)))))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p23537 : Nat.Prime 23537 :=
  certified_prime (a:=3) (f:=[(2, 4), (1471, 1)]) (.cons p2 (.cons p1471 .nil)) (by decide +kernel)
private theorem p141223 : Nat.Prime 141223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23537, 1)]) (.cons p2 (.cons p3 (.cons p23537 .nil))) (by decide +kernel)
private theorem p207597811 : Nat.Prime 207597811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (141223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p141223 .nil))))) (by decide +kernel)
private theorem p12040673039 : Nat.Prime 12040673039 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (29, 1), (207597811, 1)]) (.cons p2 (.cons p29 (.cons p207597811 .nil))) (by decide +kernel)
private theorem row27431 : Covered 27431 27432 :=
  one (certified_pair (j:=27431) (d:=141) p12040672757 p12040673039 (by decide +kernel))
private theorem p69697 : Nat.Prime 69697 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p12041550691 : Nat.Prime 12041550691 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (443, 1), (69697, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p443 (.cons p69697 .nil)))))) (by decide +kernel)
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p36979 : Nat.Prime 36979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6163, 1)]) (.cons p2 (.cons p3 (.cons p6163 .nil))) (by decide +kernel)
private theorem p2366657 : Nat.Prime 2366657 :=
  certified_prime (a:=3) (f:=[(2, 6), (36979, 1)]) (.cons p2 (.cons p36979 .nil)) (by decide +kernel)
private theorem p12041550817 : Nat.Prime 12041550817 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 5), (3, 1), (53, 1), (2366657, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p2366657 .nil)))) (by decide +kernel)
private theorem row27432 : Covered 27432 27433 :=
  one (certified_pair (j:=27432) (d:=63) p12041550691 p12041550817 (by decide +kernel))
private theorem p1864153 : Nat.Prime 1864153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (17, 1), (1523, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p12042428381 : Nat.Prime 12042428381 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (19, 1), (1864153, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p1864153 .nil))))) (by decide +kernel)
private theorem p4637 : Nat.Prime 4637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p19 (.cons p61 .nil))) (by decide +kernel)
private theorem p1196347 : Nat.Prime 1196347 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (4637, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p4637 .nil)))) (by decide +kernel)
private theorem p12042428903 : Nat.Prime 12042428903 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (719, 1), (1196347, 1)]) (.cons p2 (.cons p7 (.cons p719 (.cons p1196347 .nil)))) (by decide +kernel)
private theorem row27433 : Covered 27433 27434 :=
  one (certified_pair (j:=27433) (d:=261) p12042428381 p12042428903 (by decide +kernel))
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p16230871 : Nat.Prime 16230871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (7841, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p7841 .nil))))) (by decide +kernel)
private theorem p12043306283 : Nat.Prime 12043306283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (16230871, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p16230871 .nil)))) (by decide +kernel)
private theorem p32371 : Nat.Prime 32371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p83 .nil))))) (by decide +kernel)
private theorem p12043306841 : Nat.Prime 12043306841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (71, 1), (131, 1), (32371, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p131 (.cons p32371 .nil))))) (by decide +kernel)
private theorem row27434 : Covered 27434 27435 :=
  one (certified_pair (j:=27434) (d:=279) p12043306283 p12043306841 (by decide +kernel))
private theorem p5563 : Nat.Prime 5563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p10613 : Nat.Prime 10613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p379 .nil))) (by decide +kernel)
private theorem p12044184277 : Nat.Prime 12044184277 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (5563, 1), (10613, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5563 (.cons p10613 .nil))))) (by decide +kernel)
private theorem p12044184751 : Nat.Prime 12044184751 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (13, 1), (47, 1), (8761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 (.cons p8761 .nil)))))) (by decide +kernel)
private theorem row27435 : Covered 27435 27436 :=
  one (certified_pair (j:=27435) (d:=237) p12044184277 p12044184751 (by decide +kernel))
private theorem p66949 : Nat.Prime 66949 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p797 .nil)))) (by decide +kernel)
private theorem p12045062387 : Nat.Prime 12045062387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (181, 1), (66949, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p181 (.cons p66949 .nil))))) (by decide +kernel)
private theorem p3697 : Nat.Prime 3697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p12045062609 : Nat.Prime 12045062609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (157, 1), (1297, 1), (3697, 1)]) (.cons p2 (.cons p157 (.cons p1297 (.cons p3697 .nil)))) (by decide +kernel)
private theorem row27436 : Covered 27436 27437 :=
  one (certified_pair (j:=27436) (d:=111) p12045062387 p12045062609 (by decide +kernel))
private theorem p4789 : Nat.Prime 4789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p19157 : Nat.Prime 19157 :=
  certified_prime (a:=2) (f:=[(2, 2), (4789, 1)]) (.cons p2 (.cons p4789 .nil)) (by decide +kernel)
private theorem p957851 : Nat.Prime 957851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (19157, 1)]) (.cons p2 (.cons p5 (.cons p19157 .nil))) (by decide +kernel)
private theorem p1915703 : Nat.Prime 1915703 :=
  certified_prime (a:=5) (f:=[(2, 1), (957851, 1)]) (.cons p2 (.cons p957851 .nil)) (by decide +kernel)
private theorem p3011485117 : Nat.Prime 3011485117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (131, 1), (1915703, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p1915703 .nil)))) (by decide +kernel)
private theorem p12045940469 : Nat.Prime 12045940469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3011485117, 1)]) (.cons p2 (.cons p3011485117 .nil)) (by decide +kernel)
private theorem p607583 : Nat.Prime 607583 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (59, 1), (271, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p271 .nil)))) (by decide +kernel)
private theorem p12045940559 : Nat.Prime 12045940559 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (23, 1), (431, 1), (607583, 1)]) (.cons p2 (.cons p23 (.cons p431 (.cons p607583 .nil)))) (by decide +kernel)
private theorem row27437 : Covered 27437 27438 :=
  one (certified_pair (j:=27437) (d:=45) p12045940469 p12045940559 (by decide +kernel))
private theorem p3217633 : Nat.Prime 3217633 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (11, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p277 .nil)))) (by decide +kernel)
private theorem p12046817953 : Nat.Prime 12046817953 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 5), (3, 2), (13, 1), (3217633, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3217633 .nil)))) (by decide +kernel)
private theorem p9103 : Nat.Prime 9103 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12046819171 : Nat.Prime 12046819171 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (1423, 1), (9103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1423 (.cons p9103 .nil)))))) (by decide +kernel)
private theorem row27438 : Covered 27438 27439 :=
  one (certified_pair (j:=27438) (d:=609) p12046817953 p12046819171 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p12047696627 : Nat.Prime 12047696627 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (97, 1), (1249, 1), (7103, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p1249 (.cons p7103 .nil))))) (by decide +kernel)
private theorem p8431 : Nat.Prime 8431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p281 .nil)))) (by decide +kernel)
private theorem p12047696657 : Nat.Prime 12047696657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (31, 1), (43, 1), (67, 1), (8431, 1)]) (.cons p2 (.cons p31 (.cons p43 (.cons p67 (.cons p8431 .nil))))) (by decide +kernel)
private theorem row27439 : Covered 27439 27440 :=
  one (certified_pair (j:=27439) (d:=15) p12047696627 p12047696657 (by decide +kernel))
private theorem p28687081 : Nat.Prime 28687081 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (61, 1), (3919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p3919 .nil))))) (by decide +kernel)
private theorem p172122487 : Nat.Prime 172122487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (28687081, 1)]) (.cons p2 (.cons p3 (.cons p28687081 .nil))) (by decide +kernel)
private theorem p12048574091 : Nat.Prime 12048574091 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (172122487, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p172122487 .nil)))) (by decide +kernel)
private theorem p10037 : Nat.Prime 10037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (193, 1)]) (.cons p2 (.cons p13 (.cons p193 .nil))) (by decide +kernel)
private theorem p753035963 : Nat.Prime 753035963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (233, 1), (10037, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p233 (.cons p10037 .nil))))) (by decide +kernel)
private theorem p1506071927 : Nat.Prime 1506071927 :=
  certified_prime (a:=5) (f:=[(2, 1), (753035963, 1)]) (.cons p2 (.cons p753035963 .nil)) (by decide +kernel)
private theorem p12048575417 : Nat.Prime 12048575417 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1506071927, 1)]) (.cons p2 (.cons p1506071927 .nil)) (by decide +kernel)
private theorem row27440 : Covered 27440 27441 :=
  one (certified_pair (j:=27440) (d:=663) p12048574091 p12048575417 (by decide +kernel))
private theorem p12049452697 : Nat.Prime 12049452697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (383, 1), (937, 1), (1399, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p937 (.cons p1399 .nil))))) (by decide +kernel)
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p12049453099 : Nat.Prime 12049453099 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (61, 1), (131, 1), (4409, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p61 (.cons p131 (.cons p4409 .nil)))))) (by decide +kernel)
private theorem row27441 : Covered 27441 27442 :=
  one (certified_pair (j:=27441) (d:=201) p12049452697 p12049453099 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p660799 : Nat.Prime 660799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (4079, 1)]) (.cons p2 (.cons p3 (.cons p4079 .nil))) (by decide +kernel)
private theorem p62115107 : Nat.Prime 62115107 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (660799, 1)]) (.cons p2 (.cons p47 (.cons p660799 .nil))) (by decide +kernel)
private theorem p12050330759 : Nat.Prime 12050330759 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (97, 1), (62115107, 1)]) (.cons p2 (.cons p97 (.cons p62115107 .nil))) (by decide +kernel)
private theorem p775639 : Nat.Prime 775639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p3102557 : Nat.Prime 3102557 :=
  certified_prime (a:=2) (f:=[(2, 2), (775639, 1)]) (.cons p2 (.cons p775639 .nil)) (by decide +kernel)
private theorem p12050331389 : Nat.Prime 12050331389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (971, 1), (3102557, 1)]) (.cons p2 (.cons p971 (.cons p3102557 .nil))) (by decide +kernel)
private theorem row27442 : Covered 27442 27443 :=
  one (certified_pair (j:=27442) (d:=315) p12050330759 p12050331389 (by decide +kernel))
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p70009 : Nat.Prime 70009 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (2917, 1)]) (.cons p2 (.cons p3 (.cons p2917 .nil))) (by decide +kernel)
private theorem p21517 : Nat.Prime 21517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163 .nil)))) (by decide +kernel)
private theorem p86069 : Nat.Prime 86069 :=
  certified_prime (a:=2) (f:=[(2, 2), (21517, 1)]) (.cons p2 (.cons p21517 .nil)) (by decide +kernel)
private theorem p12051209243 : Nat.Prime 12051209243 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (70009, 1), (86069, 1)]) (.cons p2 (.cons p70009 (.cons p86069 .nil))) (by decide +kernel)
private theorem p15629 : Nat.Prime 15629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3907, 1)]) (.cons p2 (.cons p3907 .nil)) (by decide +kernel)
private theorem p12051209321 : Nat.Prime 12051209321 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (521, 1), (15629, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p521 (.cons p15629 .nil))))) (by decide +kernel)
private theorem row27443 : Covered 27443 27444 :=
  one (certified_pair (j:=27443) (d:=39) p12051209243 p12051209321 (by decide +kernel))
private theorem p9151 : Nat.Prime 9151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p1004340553 : Nat.Prime 1004340553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (269, 1), (9151, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p269 (.cons p9151 .nil))))) (by decide +kernel)
private theorem p12052086637 : Nat.Prime 12052086637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1004340553, 1)]) (.cons p2 (.cons p3 (.cons p1004340553 .nil))) (by decide +kernel)
private theorem p11159341 : Nat.Prime 11159341 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (61, 1), (3049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p3049 .nil))))) (by decide +kernel)
private theorem p111593411 : Nat.Prime 111593411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11159341, 1)]) (.cons p2 (.cons p5 (.cons p11159341 .nil))) (by decide +kernel)
private theorem p669560467 : Nat.Prime 669560467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (111593411, 1)]) (.cons p2 (.cons p3 (.cons p111593411 .nil))) (by decide +kernel)
private theorem p12052088407 : Nat.Prime 12052088407 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (669560467, 1)]) (.cons p2 (.cons p3 (.cons p669560467 .nil))) (by decide +kernel)
private theorem row27444 : Covered 27444 27445 :=
  one (certified_pair (j:=27444) (d:=885) p12052086637 p12052088407 (by decide +kernel))
private theorem p492601 : Nat.Prime 492601 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 2), (821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p821 .nil)))) (by decide +kernel)
private theorem p2955607 : Nat.Prime 2955607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (492601, 1)]) (.cons p2 (.cons p3 (.cons p492601 .nil))) (by decide +kernel)
private theorem p12052965347 : Nat.Prime 12052965347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2039, 1), (2955607, 1)]) (.cons p2 (.cons p2039 (.cons p2955607 .nil))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p12052966241 : Nat.Prime 12052966241 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (5, 1), (7, 1), (2341, 1), (4597, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2341 (.cons p4597 .nil))))) (by decide +kernel)
private theorem row27445 : Covered 27445 27446 :=
  one (certified_pair (j:=27445) (d:=447) p12052965347 p12052966241 (by decide +kernel))
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p311791 : Nat.Prime 311791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p547 .nil))))) (by decide +kernel)
private theorem p3117911 : Nat.Prime 3117911 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (311791, 1)]) (.cons p2 (.cons p5 (.cons p311791 .nil))) (by decide +kernel)
private theorem p12053843927 : Nat.Prime 12053843927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (1933, 1), (3117911, 1)]) (.cons p2 (.cons p1933 (.cons p3117911 .nil))) (by decide +kernel)
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p3013461067 : Nat.Prime 3013461067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1), (211, 1), (1627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p211 (.cons p1627 .nil))))))) (by decide +kernel)
private theorem p12053844269 : Nat.Prime 12053844269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3013461067, 1)]) (.cons p2 (.cons p3013461067 .nil)) (by decide +kernel)
private theorem row27446 : Covered 27446 27447 :=
  one (certified_pair (j:=27446) (d:=171) p12053843927 p12053844269 (by decide +kernel))
private theorem p12054722401 : Nat.Prime 12054722401 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 3), (5, 2), (7, 1), (61, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p61 (.cons p1307 .nil)))))) (by decide +kernel)
private theorem p220057 : Nat.Prime 220057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p173 .nil)))) (by decide +kernel)
private theorem p2009120411 : Nat.Prime 2009120411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (83, 1), (220057, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p220057 .nil))))) (by decide +kernel)
private theorem p12054722467 : Nat.Prime 12054722467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (2009120411, 1)]) (.cons p2 (.cons p3 (.cons p2009120411 .nil))) (by decide +kernel)
private theorem row27447 : Covered 27447 27448 :=
  one (certified_pair (j:=27447) (d:=33) p12054722401 p12054722467 (by decide +kernel))
private theorem p822571 : Nat.Prime 822571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (3917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3917 .nil))))) (by decide +kernel)
private theorem p12055600577 : Nat.Prime 12055600577 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (229, 1), (822571, 1)]) (.cons p2 (.cons p229 (.cons p822571 .nil))) (by decide +kernel)
private theorem p825613 : Nat.Prime 825613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (107, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p643 .nil)))) (by decide +kernel)
private theorem p12055601027 : Nat.Prime 12055601027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 2), (149, 1), (825613, 1)]) (.cons p2 (.cons p7 (.cons p149 (.cons p825613 .nil)))) (by decide +kernel)
private theorem row27448 : Covered 27448 27449 :=
  one (certified_pair (j:=27448) (d:=225) p12055600577 p12055601027 (by decide +kernel))
private theorem p430588537 : Nat.Prime 430588537 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (37, 1), (53, 1), (1307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p53 (.cons p1307 .nil)))))) (by decide +kernel)
private theorem p12056479037 : Nat.Prime 12056479037 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (430588537, 1)]) (.cons p2 (.cons p7 (.cons p430588537 .nil))) (by decide +kernel)
private theorem p3492607 : Nat.Prime 3492607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (44777, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p44777 .nil)))) (by decide +kernel)
private theorem p6028239683 : Nat.Prime 6028239683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (863, 1), (3492607, 1)]) (.cons p2 (.cons p863 (.cons p3492607 .nil))) (by decide +kernel)
private theorem p12056479367 : Nat.Prime 12056479367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6028239683, 1)]) (.cons p2 (.cons p6028239683 .nil)) (by decide +kernel)
private theorem row27449 : Covered 27449 27450 :=
  one (certified_pair (j:=27449) (d:=165) p12056479037 p12056479367 (by decide +kernel))
private theorem p12057357601 : Nat.Prime 12057357601 :=
  certified_prime_with_fuel (fuel:=34) (a:=41) (f:=[(2, 5), (3, 3), (5, 2), (61, 1), (9151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p9151 .nil))))) (by decide +kernel)
private theorem p7589 : Nat.Prime 7589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p12057357667 : Nat.Prime 12057357667 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (397, 1), (7589, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p397 (.cons p7589 .nil)))))) (by decide +kernel)
private theorem row27450 : Covered 27450 27451 :=
  one (certified_pair (j:=27450) (d:=33) p12057357601 p12057357667 (by decide +kernel))
private theorem p251213251 : Nat.Prime 251213251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (17, 2), (19, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p3014559013 : Nat.Prime 3014559013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (251213251, 1)]) (.cons p2 (.cons p3 (.cons p251213251 .nil))) (by decide +kernel)
private theorem p12058236053 : Nat.Prime 12058236053 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3014559013, 1)]) (.cons p2 (.cons p3014559013 .nil)) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p602911807 : Nat.Prime 602911807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (347, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p347 (.cons p1009 .nil)))))) (by decide +kernel)
private theorem p6029118071 : Nat.Prime 6029118071 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (602911807, 1)]) (.cons p2 (.cons p5 (.cons p602911807 .nil))) (by decide +kernel)
private theorem p12058236143 : Nat.Prime 12058236143 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6029118071, 1)]) (.cons p2 (.cons p6029118071 .nil)) (by decide +kernel)
private theorem row27451 : Covered 27451 27452 :=
  one (certified_pair (j:=27451) (d:=45) p12058236053 p12058236143 (by decide +kernel))
private theorem p12059113481 : Nat.Prime 12059113481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (157, 1), (487, 1), (3943, 1)]) (.cons p2 (.cons p5 (.cons p157 (.cons p487 (.cons p3943 .nil))))) (by decide +kernel)
private theorem p48337 : Nat.Prime 48337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p13050991 : Nat.Prime 13050991 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 3), (5, 1), (48337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p48337 .nil)))) (by decide +kernel)
private theorem p548141623 : Nat.Prime 548141623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13050991, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13050991 .nil)))) (by decide +kernel)
private theorem p12059115707 : Nat.Prime 12059115707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (548141623, 1)]) (.cons p2 (.cons p11 (.cons p548141623 .nil))) (by decide +kernel)
private theorem row27452 : Covered 27452 27453 :=
  one (certified_pair (j:=27452) (d:=1113) p12059113481 p12059115707 (by decide +kernel))
private theorem p170773 : Nat.Prime 170773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p107 .nil))))) (by decide +kernel)
private theorem p3757007 : Nat.Prime 3757007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (170773, 1)]) (.cons p2 (.cons p11 (.cons p170773 .nil))) (by decide +kernel)
private theorem p12059992471 : Nat.Prime 12059992471 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (107, 1), (3757007, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 (.cons p3757007 .nil))))) (by decide +kernel)
private theorem p8713 : Nat.Prime 8713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p139409 : Nat.Prime 139409 :=
  certified_prime (a:=3) (f:=[(2, 4), (8713, 1)]) (.cons p2 (.cons p8713 .nil)) (by decide +kernel)
private theorem p12059993773 : Nat.Prime 12059993773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 5), (89, 1), (139409, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p139409 .nil)))) (by decide +kernel)
private theorem row27453 : Covered 27453 27454 :=
  one (certified_pair (j:=27453) (d:=651) p12059992471 p12059993773 (by decide +kernel))
private theorem p20899 : Nat.Prime 20899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p208991 : Nat.Prime 208991 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (20899, 1)]) (.cons p2 (.cons p5 (.cons p20899 .nil))) (by decide +kernel)
private theorem p12060870611 : Nat.Prime 12060870611 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (199, 1), (208991, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p199 (.cons p208991 .nil))))) (by decide +kernel)
private theorem p753804547 : Nat.Prime 753804547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (89, 1), (181, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p89 (.cons p181 (.cons p709 .nil)))))) (by decide +kernel)
private theorem p12060872753 : Nat.Prime 12060872753 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (753804547, 1)]) (.cons p2 (.cons p753804547 .nil)) (by decide +kernel)
private theorem row27454 : Covered 27454 27455 :=
  one (certified_pair (j:=27454) (d:=1071) p12060870611 p12060872753 (by decide +kernel))
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p168743 : Nat.Prime 168743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (709, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p709 .nil)))) (by decide +kernel)
private theorem p12061749641 : Nat.Prime 12061749641 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (5, 1), (1787, 1), (168743, 1)]) (.cons p2 (.cons p5 (.cons p1787 (.cons p168743 .nil)))) (by decide +kernel)
private theorem p40351 : Nat.Prime 40351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 .nil)))) (by decide +kernel)
private theorem p403511 : Nat.Prime 403511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (40351, 1)]) (.cons p2 (.cons p5 (.cons p40351 .nil))) (by decide +kernel)
private theorem p128316499 : Nat.Prime 128316499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (403511, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p403511 .nil)))) (by decide +kernel)
private theorem p12061750907 : Nat.Prime 12061750907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (128316499, 1)]) (.cons p2 (.cons p47 (.cons p128316499 .nil))) (by decide +kernel)
private theorem row27455 : Covered 27455 27456 :=
  one (certified_pair (j:=27455) (d:=633) p12061749641 p12061750907 (by decide +kernel))
private theorem p1244083 : Nat.Prime 1244083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p12062628769 : Nat.Prime 12062628769 :=
  certified_prime_with_fuel (fuel:=34) (a:=34) (f:=[(2, 5), (3, 1), (101, 1), (1244083, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p1244083 .nil)))) (by decide +kernel)
private theorem p1772873 : Nat.Prime 1772873 :=
  certified_prime (a:=3) (f:=[(2, 3), (167, 1), (1327, 1)]) (.cons p2 (.cons p167 (.cons p1327 .nil))) (by decide +kernel)
private theorem p10637239 : Nat.Prime 10637239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1772873, 1)]) (.cons p2 (.cons p3 (.cons p1772873 .nil))) (by decide +kernel)
private theorem p12062629027 : Nat.Prime 12062629027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (10637239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10637239 .nil)))) (by decide +kernel)
private theorem row27456 : Covered 27456 27457 :=
  one (certified_pair (j:=27456) (d:=129) p12062628769 p12062629027 (by decide +kernel))
private theorem p44357 : Nat.Prime 44357 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (853, 1)]) (.cons p2 (.cons p13 (.cons p853 .nil))) (by decide +kernel)
private theorem p12063507149 : Nat.Prime 12063507149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (883, 1), (44357, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p883 (.cons p44357 .nil))))) (by decide +kernel)
private theorem p8803 : Nat.Prime 8803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p12063507959 : Nat.Prime 12063507959 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (23, 1), (31, 3), (8803, 1)]) (.cons p2 (.cons p23 (.cons p31 (.cons p8803 .nil)))) (by decide +kernel)
private theorem row27457 : Covered 27457 27458 :=
  one (certified_pair (j:=27457) (d:=405) p12063507149 p12063507959 (by decide +kernel))
private theorem p1523281 : Nat.Prime 1523281 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p577 .nil))))) (by decide +kernel)
private theorem p54838117 : Nat.Prime 54838117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1523281, 1)]) (.cons p2 (.cons p3 (.cons p1523281 .nil))) (by decide +kernel)
private theorem p12064385741 : Nat.Prime 12064385741 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (54838117, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p54838117 .nil)))) (by decide +kernel)
private theorem p950251 : Nat.Prime 950251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p181 .nil))))) (by decide +kernel)
private theorem p262269277 : Nat.Prime 262269277 :=
  certified_prime (a:=26) (f:=[(2, 2), (3, 1), (23, 1), (950251, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p950251 .nil)))) (by decide +kernel)
private theorem p12064386743 : Nat.Prime 12064386743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (262269277, 1)]) (.cons p2 (.cons p23 (.cons p262269277 .nil))) (by decide +kernel)
private theorem row27458 : Covered 27458 27459 :=
  one (certified_pair (j:=27458) (d:=501) p12064385741 p12064386743 (by decide +kernel))
private theorem p6959 : Nat.Prime 6959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (71, 1)]) (.cons p2 (.cons p7 (.cons p71 .nil))) (by decide +kernel)
private theorem p417541 : Nat.Prime 417541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (6959, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6959 .nil)))) (by decide +kernel)
private theorem p12065264737 : Nat.Prime 12065264737 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 5), (3, 1), (7, 1), (43, 1), (417541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p417541 .nil))))) (by decide +kernel)
private theorem p5851 : Nat.Prime 5851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p26437 : Nat.Prime 26437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2203, 1)]) (.cons p2 (.cons p3 (.cons p2203 .nil))) (by decide +kernel)
private theorem p12065265187 : Nat.Prime 12065265187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (5851, 1), (26437, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5851 (.cons p26437 .nil))))) (by decide +kernel)
private theorem row27459 : Covered 27459 27460 :=
  one (certified_pair (j:=27459) (d:=225) p12065264737 p12065265187 (by decide +kernel))
private theorem p595271 : Nat.Prime 595271 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p241 .nil))))) (by decide +kernel)
private theorem p12066143171 : Nat.Prime 12066143171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (2027, 1), (595271, 1)]) (.cons p2 (.cons p5 (.cons p2027 (.cons p595271 .nil)))) (by decide +kernel)
private theorem p12066144257 : Nat.Prime 12066144257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 14), (19, 1), (83, 1), (467, 1)]) (.cons p2 (.cons p19 (.cons p83 (.cons p467 .nil)))) (by decide +kernel)
private theorem row27460 : Covered 27460 27461 :=
  one (certified_pair (j:=27460) (d:=543) p12066143171 p12066144257 (by decide +kernel))
private theorem p2078371 : Nat.Prime 2078371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (3299, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3299 .nil))))) (by decide +kernel)
private theorem p12067022027 : Nat.Prime 12067022027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2903, 1), (2078371, 1)]) (.cons p2 (.cons p2903 (.cons p2078371 .nil))) (by decide +kernel)
private theorem p79309 : Nat.Prime 79309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2203, 1)]) (.cons p2 (.cons p3 (.cons p2203 .nil))) (by decide +kernel)
private theorem p12067022969 : Nat.Prime 12067022969 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1), (19, 1), (79309, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p19 (.cons p79309 .nil)))))) (by decide +kernel)
private theorem row27461 : Covered 27461 27462 :=
  one (certified_pair (j:=27461) (d:=471) p12067022027 p12067022969 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p809383 : Nat.Prime 809383 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 2), (2753, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p12067900531 : Nat.Prime 12067900531 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (71, 1), (809383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 (.cons p809383 .nil)))))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10589 : Nat.Prime 10589 :=
  certified_prime (a:=2) (f:=[(2, 2), (2647, 1)]) (.cons p2 (.cons p2647 .nil)) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p23743 : Nat.Prime 23743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1319, 1)]) (.cons p2 (.cons p3 (.cons p1319 .nil))) (by decide +kernel)
private theorem p12067902097 : Nat.Prime 12067902097 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (10589, 1), (23743, 1)]) (.cons p2 (.cons p3 (.cons p10589 (.cons p23743 .nil)))) (by decide +kernel)
private theorem row27462 : Covered 27462 27463 :=
  one (certified_pair (j:=27462) (d:=783) p12067900531 p12067902097 (by decide +kernel))
private theorem p33155989 : Nat.Prime 33155989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1), (4691, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p4691 .nil))))) (by decide +kernel)
private theorem p12068779997 : Nat.Prime 12068779997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (33155989, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p33155989 .nil)))) (by decide +kernel)
private theorem p2082979 : Nat.Prime 2082979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1193 .nil)))) (by decide +kernel)
private theorem p12068780327 : Nat.Prime 12068780327 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (2897, 1), (2082979, 1)]) (.cons p2 (.cons p2897 (.cons p2082979 .nil))) (by decide +kernel)
private theorem row27463 : Covered 27463 27464 :=
  one (certified_pair (j:=27463) (d:=165) p12068779997 p12068780327 (by decide +kernel))
private theorem p12069658901 : Nat.Prime 12069658901 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (13, 3), (137, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p137 (.cons p401 .nil))))) (by decide +kernel)
private theorem p16811 : Nat.Prime 16811 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41, 2)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p51283 : Nat.Prime 51283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p12069659183 : Nat.Prime 12069659183 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (16811, 1), (51283, 1)]) (.cons p2 (.cons p7 (.cons p16811 (.cons p51283 .nil)))) (by decide +kernel)
private theorem row27464 : Covered 27464 27465 :=
  one (certified_pair (j:=27464) (d:=141) p12069658901 p12069659183 (by decide +kernel))
private theorem p167646343 : Nat.Prime 167646343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1), (373, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p373 (.cons p433 .nil))))) (by decide +kernel)
private theorem p12070536697 : Nat.Prime 12070536697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (167646343, 1)]) (.cons p2 (.cons p3 (.cons p167646343 .nil))) (by decide +kernel)
private theorem p6563 : Nat.Prime 6563 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p13874183 : Nat.Prime 13874183 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (151, 1), (6563, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p6563 .nil)))) (by decide +kernel)
private theorem p12070539211 : Nat.Prime 12070539211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (13874183, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p13874183 .nil))))) (by decide +kernel)
private theorem row27465 : Covered 27465 27466 :=
  one (certified_pair (j:=27465) (d:=1257) p12070536697 p12070539211 (by decide +kernel))
private theorem p18413 : Nat.Prime 18413 :=
  certified_prime (a:=2) (f:=[(2, 2), (4603, 1)]) (.cons p2 (.cons p4603 .nil)) (by decide +kernel)
private theorem p12071415497 : Nat.Prime 12071415497 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (509, 1), (18413, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p509 (.cons p18413 .nil))))) (by decide +kernel)
private theorem p9221 : Nat.Prime 9221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (461, 1)]) (.cons p2 (.cons p5 (.cons p461 .nil))) (by decide +kernel)
private theorem p18443 : Nat.Prime 18443 :=
  certified_prime (a:=2) (f:=[(2, 1), (9221, 1)]) (.cons p2 (.cons p9221 .nil)) (by decide +kernel)
private theorem p36887 : Nat.Prime 36887 :=
  certified_prime (a:=5) (f:=[(2, 1), (18443, 1)]) (.cons p2 (.cons p18443 .nil)) (by decide +kernel)
private theorem p27271 : Nat.Prime 27271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p163627 : Nat.Prime 163627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (27271, 1)]) (.cons p2 (.cons p3 (.cons p27271 .nil))) (by decide +kernel)
private theorem p12071418299 : Nat.Prime 12071418299 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (36887, 1), (163627, 1)]) (.cons p2 (.cons p36887 (.cons p163627 .nil))) (by decide +kernel)
private theorem row27466 : Covered 27466 27467 :=
  one (certified_pair (j:=27466) (d:=1401) p12071415497 p12071418299 (by decide +kernel))
private theorem p234833 : Nat.Prime 234833 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (1129, 1)]) (.cons p2 (.cons p13 (.cons p1129 .nil))) (by decide +kernel)
private theorem p23952967 : Nat.Prime 23952967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (234833, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p234833 .nil)))) (by decide +kernel)
private theorem p431153407 : Nat.Prime 431153407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (23952967, 1)]) (.cons p2 (.cons p3 (.cons p23952967 .nil))) (by decide +kernel)
private theorem p12072295397 : Nat.Prime 12072295397 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (431153407, 1)]) (.cons p2 (.cons p7 (.cons p431153407 .nil))) (by decide +kernel)
private theorem p10497649 : Nat.Prime 10497649 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (157, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p157 (.cons p199 .nil))))) (by decide +kernel)
private theorem p12072296351 : Nat.Prime 12072296351 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (23, 1), (10497649, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p10497649 .nil)))) (by decide +kernel)
private theorem row27467 : Covered 27467 27468 :=
  one (certified_pair (j:=27467) (d:=477) p12072295397 p12072296351 (by decide +kernel))
private theorem p15737 : Nat.Prime 15737 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (281, 1)]) (.cons p2 (.cons p7 (.cons p281 .nil))) (by decide +kernel)
private theorem p45731723 : Nat.Prime 45731723 :=
  certified_prime (a:=2) (f:=[(2, 1), (1453, 1), (15737, 1)]) (.cons p2 (.cons p1453 (.cons p15737 .nil))) (by decide +kernel)
private theorem p12073174873 : Nat.Prime 12073174873 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (45731723, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p45731723 .nil)))) (by decide +kernel)
private theorem p57491309 : Nat.Prime 57491309 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (521, 1), (563, 1)]) (.cons p2 (.cons p7 (.cons p521 (.cons p563 .nil)))) (by decide +kernel)
private theorem p12073174891 : Nat.Prime 12073174891 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (57491309, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p57491309 .nil))))) (by decide +kernel)
private theorem row27468 : Covered 27468 27469 :=
  one (certified_pair (j:=27468) (d:=9) p12073174873 p12073174891 (by decide +kernel))
private theorem p120049 : Nat.Prime 120049 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3361373 : Nat.Prime 3361373 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (120049, 1)]) (.cons p2 (.cons p7 (.cons p120049 .nil))) (by decide +kernel)
private theorem p6722747 : Nat.Prime 6722747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3361373, 1)]) (.cons p2 (.cons p3361373 .nil)) (by decide +kernel)
private theorem p12074053613 : Nat.Prime 12074053613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (449, 1), (6722747, 1)]) (.cons p2 (.cons p449 (.cons p6722747 .nil))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12074054231 : Nat.Prime 12074054231 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (37, 1), (541, 1), (1231, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p541 (.cons p1231 .nil)))))) (by decide +kernel)
private theorem row27469 : Covered 27469 27470 :=
  one (certified_pair (j:=27469) (d:=309) p12074053613 p12074054231 (by decide +kernel))
private theorem p570649 : Nat.Prime 570649 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p59 .nil))))) (by decide +kernel)
private theorem p12074932841 : Nat.Prime 12074932841 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (23, 2), (570649, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p570649 .nil)))) (by decide +kernel)
private theorem p27481 : Nat.Prime 27481 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p7584757 : Nat.Prime 7584757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (27481, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p27481 .nil)))) (by decide +kernel)
private theorem p6037466573 : Nat.Prime 6037466573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (199, 1), (7584757, 1)]) (.cons p2 (.cons p199 (.cons p7584757 .nil))) (by decide +kernel)
private theorem p12074933147 : Nat.Prime 12074933147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6037466573, 1)]) (.cons p2 (.cons p6037466573 .nil)) (by decide +kernel)
private theorem row27470 : Covered 27470 27471 :=
  one (certified_pair (j:=27470) (d:=153) p12074932841 p12074933147 (by decide +kernel))
private theorem p2818817 : Nat.Prime 2818817 :=
  certified_prime (a:=3) (f:=[(2, 8), (7, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12075812029 : Nat.Prime 12075812029 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (17, 1), (2818817, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p2818817 .nil))))) (by decide +kernel)
private theorem p1211701 : Nat.Prime 1211701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p577 .nil))))) (by decide +kernel)
private theorem p12075812167 : Nat.Prime 12075812167 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (151, 1), (1211701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p151 (.cons p1211701 .nil))))) (by decide +kernel)
private theorem row27471 : Covered 27471 27472 :=
  one (certified_pair (j:=27471) (d:=69) p12075812029 p12075812167 (by decide +kernel))
private theorem p2053859 : Nat.Prime 2053859 :=
  certified_prime (a:=2) (f:=[(2, 1), (883, 1), (1163, 1)]) (.cons p2 (.cons p883 (.cons p1163 .nil))) (by decide +kernel)
private theorem p431310391 : Nat.Prime 431310391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (2053859, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2053859 .nil))))) (by decide +kernel)
private theorem p12076690949 : Nat.Prime 12076690949 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (431310391, 1)]) (.cons p2 (.cons p7 (.cons p431310391 .nil))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6038345759 : Nat.Prime 6038345759 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (37, 1), (163, 1), (269, 1), (1861, 1)]) (.cons p2 (.cons p37 (.cons p163 (.cons p269 (.cons p1861 .nil))))) (by decide +kernel)
private theorem p12076691519 : Nat.Prime 12076691519 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (6038345759, 1)]) (.cons p2 (.cons p6038345759 .nil)) (by decide +kernel)
private theorem row27472 : Covered 27472 27473 :=
  one (certified_pair (j:=27472) (d:=285) p12076690949 p12076691519 (by decide +kernel))
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p2222593 : Nat.Prime 2222593 :=
  certified_prime (a:=11) (f:=[(2, 9), (3, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p1447 .nil))) (by decide +kernel)
private theorem p12077570363 : Nat.Prime 12077570363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (2222593, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p2222593 .nil))))) (by decide +kernel)
private theorem p8539 : Nat.Prime 8539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p1423 .nil))) (by decide +kernel)
private theorem p1366241 : Nat.Prime 1366241 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (8539, 1)]) (.cons p2 (.cons p5 (.cons p8539 .nil))) (by decide +kernel)
private theorem p12077570441 : Nat.Prime 12077570441 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (17, 1), (1366241, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p1366241 .nil))))) (by decide +kernel)
private theorem row27473 : Covered 27473 27474 :=
  one (certified_pair (j:=27473) (d:=39) p12077570363 p12077570441 (by decide +kernel))
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p525607 : Nat.Prime 525607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (5153, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p5153 .nil)))) (by decide +kernel)
private theorem p402614963 : Nat.Prime 402614963 :=
  certified_prime (a:=2) (f:=[(2, 1), (383, 1), (525607, 1)]) (.cons p2 (.cons p383 (.cons p525607 .nil))) (by decide +kernel)
private theorem p12078448891 : Nat.Prime 12078448891 :=
  certified_prime_with_fuel (fuel:=34) (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (402614963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p402614963 .nil)))) (by decide +kernel)
private theorem p1784641 : Nat.Prime 1784641 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p503268763 : Nat.Prime 503268763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (1784641, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1784641 .nil)))) (by decide +kernel)
private theorem p12078450313 : Nat.Prime 12078450313 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (503268763, 1)]) (.cons p2 (.cons p3 (.cons p503268763 .nil))) (by decide +kernel)
private theorem row27474 : Covered 27474 27475 :=
  one (certified_pair (j:=27474) (d:=711) p12078448891 p12078450313 (by decide +kernel))
private theorem p12079328279 : Nat.Prime 12079328279 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (23, 1), (4937, 1), (53189, 1)]) (.cons p2 (.cons p23 (.cons p4937 (.cons p53189 .nil)))) (by decide +kernel)
private theorem p15907 : Nat.Prime 15907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p241 .nil)))) (by decide +kernel)
private theorem p63629 : Nat.Prime 63629 :=
  certified_prime (a:=2) (f:=[(2, 2), (15907, 1)]) (.cons p2 (.cons p15907 .nil)) (by decide +kernel)
private theorem p431404621 : Nat.Prime 431404621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (113, 1), (63629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p63629 .nil))))) (by decide +kernel)
private theorem p12079329389 : Nat.Prime 12079329389 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (431404621, 1)]) (.cons p2 (.cons p7 (.cons p431404621 .nil))) (by decide +kernel)
private theorem row27475 : Covered 27475 27476 :=
  one (certified_pair (j:=27475) (d:=555) p12079328279 p12079329389 (by decide +kernel))
private theorem p2955041 : Nat.Prime 2955041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (11, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p73 .nil))))) (by decide +kernel)
private theorem p12080207609 : Nat.Prime 12080207609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 1), (73, 1), (2955041, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p2955041 .nil)))) (by decide +kernel)
private theorem p593447 : Nat.Prime 593447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 (.cons p97 .nil))))) (by decide +kernel)
private theorem p8308259 : Nat.Prime 8308259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (593447, 1)]) (.cons p2 (.cons p7 (.cons p593447 .nil))) (by decide +kernel)
private theorem p12080208587 : Nat.Prime 12080208587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (727, 1), (8308259, 1)]) (.cons p2 (.cons p727 (.cons p8308259 .nil))) (by decide +kernel)
private theorem row27476 : Covered 27476 27477 :=
  one (certified_pair (j:=27476) (d:=489) p12080207609 p12080208587 (by decide +kernel))
private theorem p128873 : Nat.Prime 128873 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (181, 1)]) (.cons p2 (.cons p89 (.cons p181 .nil))) (by decide +kernel)
private theorem p773239 : Nat.Prime 773239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (128873, 1)]) (.cons p2 (.cons p3 (.cons p128873 .nil))) (by decide +kernel)
private theorem p12081086137 : Nat.Prime 12081086137 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (31, 1), (773239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p773239 .nil))))) (by decide +kernel)
private theorem p12081088651 : Nat.Prime 12081088651 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (43, 3), (1013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p1013 .nil))))) (by decide +kernel)
private theorem row27477 : Covered 27477 27478 :=
  one (certified_pair (j:=27477) (d:=1257) p12081086137 p12081088651 (by decide +kernel))
private theorem p73369 : Nat.Prime 73369 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (1019, 1)]) (.cons p2 (.cons p3 (.cons p1019 .nil))) (by decide +kernel)
private theorem p12081966707 : Nat.Prime 12081966707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (137, 1), (601, 1), (73369, 1)]) (.cons p2 (.cons p137 (.cons p601 (.cons p73369 .nil)))) (by decide +kernel)
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p776077 : Nat.Prime 776077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (9239, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9239 .nil)))) (by decide +kernel)
private theorem p12081966737 : Nat.Prime 12081966737 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (139, 1), (776077, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p776077 .nil)))) (by decide +kernel)
private theorem row27478 : Covered 27478 27479 :=
  one (certified_pair (j:=27478) (d:=15) p12081966707 p12081966737 (by decide +kernel))
private theorem p12082845881 : Nat.Prime 12082845881 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (5, 1), (7, 1), (17, 1), (499, 1), (5087, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p499 (.cons p5087 .nil)))))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p27763 : Nat.Prime 27763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p661 .nil)))) (by decide +kernel)
private theorem p12082846283 : Nat.Prime 12082846283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (881, 1), (27763, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p881 (.cons p27763 .nil))))) (by decide +kernel)
private theorem row27479 : Covered 27479 27480 :=
  one (certified_pair (j:=27479) (d:=201) p12082845881 p12082846283 (by decide +kernel))
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p179321 : Nat.Prime 179321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (4483, 1)]) (.cons p2 (.cons p5 (.cons p4483 .nil))) (by decide +kernel)
private theorem p12083724907 : Nat.Prime 12083724907 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (1021, 1), (179321, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1021 (.cons p179321 .nil))))) (by decide +kernel)
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12083726041 : Nat.Prime 12083726041 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (67, 1), (491, 1), (3061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p491 (.cons p3061 .nil)))))) (by decide +kernel)
private theorem row27480 : Covered 27480 27481 :=
  one (certified_pair (j:=27480) (d:=567) p12083724907 p12083726041 (by decide +kernel))
private theorem p245183 : Nat.Prime 245183 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1), (211, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p211 .nil)))) (by decide +kernel)
private theorem p490367 : Nat.Prime 490367 :=
  certified_prime (a:=5) (f:=[(2, 1), (245183, 1)]) (.cons p2 (.cons p245183 .nil)) (by decide +kernel)
private theorem p12084604349 : Nat.Prime 12084604349 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (61, 1), (101, 1), (490367, 1)]) (.cons p2 (.cons p61 (.cons p101 (.cons p490367 .nil)))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p6359 : Nat.Prime 6359 :=
  certified_prime (a:=13) (f:=[(2, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p12084605447 : Nat.Prime 12084605447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (37, 1), (61, 1), (421, 1), (6359, 1)]) (.cons p2 (.cons p37 (.cons p61 (.cons p421 (.cons p6359 .nil))))) (by decide +kernel)
private theorem row27481 : Covered 27481 27482 :=
  one (certified_pair (j:=27481) (d:=549) p12084604349 p12084605447 (by decide +kernel))
private theorem p1715713 : Nat.Prime 1715713 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p10294279 : Nat.Prime 10294279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1715713, 1)]) (.cons p2 (.cons p3 (.cons p1715713 .nil))) (by decide +kernel)
private theorem p12085483547 : Nat.Prime 12085483547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (587, 1), (10294279, 1)]) (.cons p2 (.cons p587 (.cons p10294279 .nil))) (by decide +kernel)
private theorem p12085485161 : Nat.Prime 12085485161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (31, 1), (419, 1), (3323, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p419 (.cons p3323 .nil)))))) (by decide +kernel)
private theorem row27482 : Covered 27482 27483 :=
  one (certified_pair (j:=27482) (d:=807) p12085483547 p12085485161 (by decide +kernel))
private theorem p197161 : Nat.Prime 197161 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p53 .nil))))) (by decide +kernel)
private theorem p12086363623 : Nat.Prime 12086363623 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (601, 1), (197161, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p601 (.cons p197161 .nil))))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p20509 : Nat.Prime 20509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p1709 .nil))) (by decide +kernel)
private theorem p67146467 : Nat.Prime 67146467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1637, 1), (20509, 1)]) (.cons p2 (.cons p1637 (.cons p20509 .nil))) (by decide +kernel)
private theorem p12086364061 : Nat.Prime 12086364061 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (67146467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67146467 .nil)))) (by decide +kernel)
private theorem row27483 : Covered 27483 27484 :=
  one (certified_pair (j:=27483) (d:=219) p12086363623 p12086364061 (by decide +kernel))
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p12087243221 : Nat.Prime 12087243221 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (4229, 1), (10993, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p4229 (.cons p10993 .nil))))) (by decide +kernel)
private theorem p54979 : Nat.Prime 54979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p30678283 : Nat.Prime 30678283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (54979, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p54979 .nil)))) (by decide +kernel)
private theorem p12087243503 : Nat.Prime 12087243503 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (197, 1), (30678283, 1)]) (.cons p2 (.cons p197 (.cons p30678283 .nil))) (by decide +kernel)
private theorem row27484 : Covered 27484 27485 :=
  one (certified_pair (j:=27484) (d:=141) p12087243221 p12087243503 (by decide +kernel))
private theorem p3677 : Nat.Prime 3677 :=
  certified_prime (a:=2) (f:=[(2, 2), (919, 1)]) (.cons p2 (.cons p919 .nil)) (by decide +kernel)
private theorem p68489 : Nat.Prime 68489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1223, 1)]) (.cons p2 (.cons p7 (.cons p1223 .nil))) (by decide +kernel)
private theorem p136979 : Nat.Prime 136979 :=
  certified_prime (a:=2) (f:=[(2, 1), (68489, 1)]) (.cons p2 (.cons p68489 .nil)) (by decide +kernel)
private theorem p3022030699 : Nat.Prime 3022030699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3677, 1), (136979, 1)]) (.cons p2 (.cons p3 (.cons p3677 (.cons p136979 .nil)))) (by decide +kernel)
private theorem p12088122797 : Nat.Prime 12088122797 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3022030699, 1)]) (.cons p2 (.cons p3022030699 .nil)) (by decide +kernel)
private theorem p34729 : Nat.Prime 34729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p1447 .nil))) (by decide +kernel)
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p34807 : Nat.Prime 34807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5801, 1)]) (.cons p2 (.cons p3 (.cons p5801 .nil))) (by decide +kernel)
private theorem p12088123031 : Nat.Prime 12088123031 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (5, 1), (34729, 1), (34807, 1)]) (.cons p2 (.cons p5 (.cons p34729 (.cons p34807 .nil)))) (by decide +kernel)
private theorem row27485 : Covered 27485 27486 :=
  one (certified_pair (j:=27485) (d:=117) p12088122797 p12088123031 (by decide +kernel))
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p671611217 : Nat.Prime 671611217 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (101, 1), (6203, 1)]) (.cons p2 (.cons p67 (.cons p101 (.cons p6203 .nil)))) (by decide +kernel)
private theorem p12089001907 : Nat.Prime 12089001907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (671611217, 1)]) (.cons p2 (.cons p3 (.cons p671611217 .nil))) (by decide +kernel)
private theorem p251854231 : Nat.Prime 251854231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (227, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p227 (.cons p1193 .nil)))))) (by decide +kernel)
private theorem p12089003089 : Nat.Prime 12089003089 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 4), (3, 1), (251854231, 1)]) (.cons p2 (.cons p3 (.cons p251854231 .nil))) (by decide +kernel)
private theorem row27486 : Covered 27486 27487 :=
  one (certified_pair (j:=27486) (d:=591) p12089001907 p12089003089 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p16471229 : Nat.Prime 16471229 :=
  certified_prime (a:=2) (f:=[(2, 2), (683, 1), (6029, 1)]) (.cons p2 (.cons p683 (.cons p6029 .nil))) (by decide +kernel)
private theorem p12089882087 : Nat.Prime 12089882087 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (367, 1), (16471229, 1)]) (.cons p2 (.cons p367 (.cons p16471229 .nil))) (by decide +kernel)
private theorem p88661 : Nat.Prime 88661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p31 .nil))))) (by decide +kernel)
private theorem p177323 : Nat.Prime 177323 :=
  certified_prime (a:=2) (f:=[(2, 1), (88661, 1)]) (.cons p2 (.cons p88661 .nil)) (by decide +kernel)
private theorem p12089882141 : Nat.Prime 12089882141 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (487, 1), (177323, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p487 (.cons p177323 .nil))))) (by decide +kernel)
private theorem row27487 : Covered 27487 27488 :=
  one (certified_pair (j:=27487) (d:=27) p12089882087 p12089882141 (by decide +kernel))
private theorem p3163 : Nat.Prime 3163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p18979 : Nat.Prime 18979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3163, 1)]) (.cons p2 (.cons p3 (.cons p3163 .nil))) (by decide +kernel)
private theorem p12090761741 : Nat.Prime 12090761741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (601, 1), (18979, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p601 (.cons p18979 .nil))))) (by decide +kernel)
private theorem p1955801 : Nat.Prime 1955801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (11, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p127 .nil))))) (by decide +kernel)
private theorem p12090761783 : Nat.Prime 12090761783 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (281, 1), (1955801, 1)]) (.cons p2 (.cons p11 (.cons p281 (.cons p1955801 .nil)))) (by decide +kernel)
private theorem row27488 : Covered 27488 27489 :=
  one (certified_pair (j:=27488) (d:=21) p12090761741 p12090761783 (by decide +kernel))
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p2197681 : Nat.Prime 2197681 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (9157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9157 .nil)))) (by decide +kernel)
private theorem p12091640863 : Nat.Prime 12091640863 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (131, 1), (2197681, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 (.cons p2197681 .nil))))) (by decide +kernel)
private theorem p329293 : Nat.Prime 329293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (3049, 1)]) (.cons p2 (.cons p3 (.cons p3049 .nil))) (by decide +kernel)
private theorem p3951517 : Nat.Prime 3951517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (329293, 1)]) (.cons p2 (.cons p3 (.cons p329293 .nil))) (by decide +kernel)
private theorem p12091642021 : Nat.Prime 12091642021 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (3951517, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p3951517 .nil))))) (by decide +kernel)
private theorem row27489 : Covered 27489 27490 :=
  one (certified_pair (j:=27489) (d:=579) p12091640863 p12091642021 (by decide +kernel))
private theorem p12092521121 : Nat.Prime 12092521121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (19, 1), (1447, 1), (2749, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1447 (.cons p2749 .nil))))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p33409 : Nat.Prime 33409 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p12092521187 : Nat.Prime 12092521187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (137, 1), (1321, 1), (33409, 1)]) (.cons p2 (.cons p137 (.cons p1321 (.cons p33409 .nil)))) (by decide +kernel)
private theorem row27490 : Covered 27490 27491 :=
  one (certified_pair (j:=27490) (d:=33) p12092521121 p12092521187 (by decide +kernel))
private theorem p1238063 : Nat.Prime 1238063 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (191, 1), (463, 1)]) (.cons p2 (.cons p7 (.cons p191 (.cons p463 .nil)))) (by decide +kernel)
private theorem p14856757 : Nat.Prime 14856757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1238063, 1)]) (.cons p2 (.cons p3 (.cons p1238063 .nil))) (by decide +kernel)
private theorem p12093400199 : Nat.Prime 12093400199 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (37, 1), (14856757, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p14856757 .nil)))) (by decide +kernel)
private theorem p51713 : Nat.Prime 51713 :=
  certified_prime (a:=3) (f:=[(2, 9), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p2895929 : Nat.Prime 2895929 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (51713, 1)]) (.cons p2 (.cons p7 (.cons p51713 .nil))) (by decide +kernel)
private theorem p5791859 : Nat.Prime 5791859 :=
  certified_prime (a:=2) (f:=[(2, 1), (2895929, 1)]) (.cons p2 (.cons p2895929 .nil)) (by decide +kernel)
private theorem p3023350399 : Nat.Prime 3023350399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (29, 1), (5791859, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p5791859 .nil)))) (by decide +kernel)
private theorem p12093401597 : Nat.Prime 12093401597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3023350399, 1)]) (.cons p2 (.cons p3023350399 .nil)) (by decide +kernel)
private theorem row27491 : Covered 27491 27492 :=
  one (certified_pair (j:=27491) (d:=699) p12093400199 p12093401597 (by decide +kernel))
private theorem p37517 : Nat.Prime 37517 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (113, 1)]) (.cons p2 (.cons p83 (.cons p113 .nil))) (by decide +kernel)
private theorem p12094280257 : Nat.Prime 12094280257 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (3, 1), (23, 1), (73, 1), (37517, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 (.cons p37517 .nil))))) (by decide +kernel)
private theorem p85213 : Nat.Prime 85213 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p12094281091 : Nat.Prime 12094281091 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (83, 1), (85213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p83 (.cons p85213 .nil)))))) (by decide +kernel)
private theorem row27492 : Covered 27492 27493 :=
  one (certified_pair (j:=27492) (d:=417) p12094280257 p12094281091 (by decide +kernel))
private theorem p6047580041 : Nat.Prime 6047580041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (137, 1), (593, 1), (1861, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p593 (.cons p1861 .nil))))) (by decide +kernel)
private theorem p12095160083 : Nat.Prime 12095160083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6047580041, 1)]) (.cons p2 (.cons p6047580041 .nil)) (by decide +kernel)
private theorem p12095160881 : Nat.Prime 12095160881 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (23, 1), (31, 1), (37, 1), (521, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p31 (.cons p37 (.cons p521 .nil))))))) (by decide +kernel)
private theorem row27493 : Covered 27493 27494 :=
  one (certified_pair (j:=27493) (d:=399) p12095160083 p12095160881 (by decide +kernel))
private theorem p9161 : Nat.Prime 9161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p229 .nil))) (by decide +kernel)
private theorem p5056873 : Nat.Prime 5056873 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (9161, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p9161 .nil)))) (by decide +kernel)
private theorem p12096040217 : Nat.Prime 12096040217 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (23, 1), (5056873, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p5056873 .nil)))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p13921 : Nat.Prime 13921 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p12096040427 : Nat.Prime 12096040427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (479, 1), (907, 1), (13921, 1)]) (.cons p2 (.cons p479 (.cons p907 (.cons p13921 .nil)))) (by decide +kernel)
private theorem row27494 : Covered 27494 27495 :=
  one (certified_pair (j:=27494) (d:=105) p12096040217 p12096040427 (by decide +kernel))
private theorem p4200319 : Nat.Prime 4200319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (229, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p16801277 : Nat.Prime 16801277 :=
  certified_prime (a:=2) (f:=[(2, 2), (4200319, 1)]) (.cons p2 (.cons p4200319 .nil)) (by decide +kernel)
private theorem p12096919441 : Nat.Prime 12096919441 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (16801277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16801277 .nil)))) (by decide +kernel)
private theorem p1527389 : Nat.Prime 1527389 :=
  certified_prime (a:=2) (f:=[(2, 2), (421, 1), (907, 1)]) (.cons p2 (.cons p421 (.cons p907 .nil))) (by decide +kernel)
private theorem p183286681 : Nat.Prime 183286681 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (1527389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1527389 .nil)))) (by decide +kernel)
private theorem p12096920947 : Nat.Prime 12096920947 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (3, 1), (11, 1), (183286681, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p183286681 .nil)))) (by decide +kernel)
private theorem row27495 : Covered 27495 27496 :=
  one (certified_pair (j:=27495) (d:=753) p12096919441 p12096920947 (by decide +kernel))
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p1512224897 : Nat.Prime 1512224897 :=
  certified_prime (a:=5) (f:=[(2, 7), (7, 1), (13, 1), (19, 1), (6833, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p6833 .nil))))) (by decide +kernel)
private theorem p12097799177 : Nat.Prime 12097799177 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1512224897, 1)]) (.cons p2 (.cons p1512224897 .nil)) (by decide +kernel)
private theorem p9371 : Nat.Prime 9371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p18743 : Nat.Prime 18743 :=
  certified_prime (a:=5) (f:=[(2, 1), (9371, 1)]) (.cons p2 (.cons p9371 .nil)) (by decide +kernel)
private theorem p787207 : Nat.Prime 787207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (18743, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p18743 .nil)))) (by decide +kernel)
private theorem p3148829 : Nat.Prime 3148829 :=
  certified_prime (a:=2) (f:=[(2, 2), (787207, 1)]) (.cons p2 (.cons p787207 .nil)) (by decide +kernel)
private theorem p12097801019 : Nat.Prime 12097801019 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (113, 1), (3148829, 1)]) (.cons p2 (.cons p17 (.cons p113 (.cons p3148829 .nil)))) (by decide +kernel)
private theorem row27496 : Covered 27496 27497 :=
  one (certified_pair (j:=27496) (d:=921) p12097799177 p12097801019 (by decide +kernel))
private theorem p31741 : Nat.Prime 31741 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (23, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p571339 : Nat.Prime 571339 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31741, 1)]) (.cons p2 (.cons p3 (.cons p31741 .nil))) (by decide +kernel)
private theorem p2285357 : Nat.Prime 2285357 :=
  certified_prime (a:=2) (f:=[(2, 2), (571339, 1)]) (.cons p2 (.cons p571339 .nil)) (by decide +kernel)
private theorem p12098679959 : Nat.Prime 12098679959 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (2647, 1), (2285357, 1)]) (.cons p2 (.cons p2647 (.cons p2285357 .nil))) (by decide +kernel)
private theorem p72015953 : Nat.Prime 72015953 :=
  certified_prime (a:=3) (f:=[(2, 4), (89, 1), (103, 1), (491, 1)]) (.cons p2 (.cons p89 (.cons p103 (.cons p491 .nil)))) (by decide +kernel)
private theorem p3024670027 : Nat.Prime 3024670027 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (72015953, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p72015953 .nil)))) (by decide +kernel)
private theorem p12098680109 : Nat.Prime 12098680109 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3024670027, 1)]) (.cons p2 (.cons p3024670027 .nil)) (by decide +kernel)
private theorem row27497 : Covered 27497 27498 :=
  one (certified_pair (j:=27497) (d:=75) p12098679959 p12098680109 (by decide +kernel))
private theorem p4561 : Nat.Prime 4561 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p100343 : Nat.Prime 100343 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4561, 1)]) (.cons p2 (.cons p11 (.cons p4561 .nil))) (by decide +kernel)
private theorem p12099559627 : Nat.Prime 12099559627 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (29, 1), (100343, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p100343 .nil)))))) (by decide +kernel)
private theorem p18911 : Nat.Prime 18911 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p12099560377 : Nat.Prime 12099560377 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (503, 1), (18911, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p503 (.cons p18911 .nil))))) (by decide +kernel)
private theorem row27498 : Covered 27498 27499 :=
  one (certified_pair (j:=27498) (d:=375) p12099559627 p12099560377 (by decide +kernel))
private theorem p12100439471 : Nat.Prime 12100439471 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (1723, 1), (2447, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p1723 (.cons p2447 .nil)))))) (by decide +kernel)
private theorem p22483 : Nat.Prime 22483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1249, 1)]) (.cons p2 (.cons p3 (.cons p1249 .nil))) (by decide +kernel)
private theorem p12100440533 : Nat.Prime 12100440533 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (197, 1), (683, 1), (22483, 1)]) (.cons p2 (.cons p197 (.cons p683 (.cons p22483 .nil)))) (by decide +kernel)
private theorem row27499 : Covered 27499 27500 :=
  one (certified_pair (j:=27499) (d:=531) p12100439471 p12100440533 (by decide +kernel))
private theorem p17477 : Nat.Prime 17477 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (257, 1)]) (.cons p2 (.cons p17 (.cons p257 .nil))) (by decide +kernel)
private theorem p8243 : Nat.Prime 8243 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p13 (.cons p317 .nil))) (by decide +kernel)
private theorem p346207 : Nat.Prime 346207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (8243, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8243 .nil)))) (by decide +kernel)
private theorem p12101319479 : Nat.Prime 12101319479 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (17477, 1), (346207, 1)]) (.cons p2 (.cons p17477 (.cons p346207 .nil))) (by decide +kernel)
private theorem p11329 : Nat.Prime 11329 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p38149 : Nat.Prime 38149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p12101320589 : Nat.Prime 12101320589 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11329, 1), (38149, 1)]) (.cons p2 (.cons p7 (.cons p11329 (.cons p38149 .nil)))) (by decide +kernel)
private theorem row27500 : Covered 27500 27501 :=
  one (certified_pair (j:=27500) (d:=555) p12101319479 p12101320589 (by decide +kernel))
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p36479 : Nat.Prime 36479 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p61 .nil)))) (by decide +kernel)
private theorem p12102200083 : Nat.Prime 12102200083 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (2633, 1), (36479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2633 (.cons p36479 .nil))))) (by decide +kernel)
private theorem p1355533 : Nat.Prime 1355533 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (37, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 (.cons p71 .nil))))) (by decide +kernel)
private theorem p8133199 : Nat.Prime 8133199 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (1355533, 1)]) (.cons p2 (.cons p3 (.cons p1355533 .nil))) (by decide +kernel)
private theorem p12102200113 : Nat.Prime 12102200113 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 4), (3, 1), (31, 1), (8133199, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p8133199 .nil)))) (by decide +kernel)
private theorem row27501 : Covered 27501 27502 :=
  one (certified_pair (j:=27501) (d:=15) p12102200083 p12102200113 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p12103080131 : Nat.Prime 12103080131 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (17, 2), (1753, 1), (2389, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1753 (.cons p2389 .nil))))) (by decide +kernel)
private theorem p9953191 : Nat.Prime 9953191 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (47, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p47 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p12103080257 : Nat.Prime 12103080257 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (19, 1), (9953191, 1)]) (.cons p2 (.cons p19 (.cons p9953191 .nil))) (by decide +kernel)
private theorem row27502 : Covered 27502 27503 :=
  one (certified_pair (j:=27502) (d:=63) p12103080131 p12103080257 (by decide +kernel))
private theorem p1064927 : Nat.Prime 1064927 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (11329, 1)]) (.cons p2 (.cons p47 (.cons p11329 .nil))) (by decide +kernel)
private theorem p12103960283 : Nat.Prime 12103960283 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5683, 1), (1064927, 1)]) (.cons p2 (.cons p5683 (.cons p1064927 .nil))) (by decide +kernel)
private theorem p11321 : Nat.Prime 11321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p283 .nil))) (by decide +kernel)
private theorem p12103960361 : Nat.Prime 12103960361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (11321, 1), (26729, 1)]) (.cons p2 (.cons p5 (.cons p11321 (.cons p26729 .nil)))) (by decide +kernel)
private theorem row27503 : Covered 27503 27504 :=
  one (certified_pair (j:=27503) (d:=39) p12103960283 p12103960361 (by decide +kernel))
private theorem p4133 : Nat.Prime 4133 :=
  certified_prime (a:=2) (f:=[(2, 2), (1033, 1)]) (.cons p2 (.cons p1033 .nil)) (by decide +kernel)
private theorem p24799 : Nat.Prime 24799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4133, 1)]) (.cons p2 (.cons p3 (.cons p4133 .nil))) (by decide +kernel)
private theorem p10169 : Nat.Prime 10169 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p81353 : Nat.Prime 81353 :=
  certified_prime (a:=3) (f:=[(2, 3), (10169, 1)]) (.cons p2 (.cons p10169 .nil)) (by decide +kernel)
private theorem p12104838283 : Nat.Prime 12104838283 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (24799, 1), (81353, 1)]) (.cons p2 (.cons p3 (.cons p24799 (.cons p81353 .nil)))) (by decide +kernel)
private theorem p4803509 : Nat.Prime 4803509 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (103, 1), (131, 1)]) (.cons p2 (.cons p89 (.cons p103 (.cons p131 .nil)))) (by decide +kernel)
private theorem p12104842681 : Nat.Prime 12104842681 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (4803509, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p4803509 .nil))))) (by decide +kernel)
private theorem row27504 : Covered 27504 27505 :=
  one (certified_pair (j:=27504) (d:=2199) p12104838283 p12104842681 (by decide +kernel))
private theorem p159285793 : Nat.Prime 159285793 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (89, 1), (103, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p103 (.cons p181 .nil))))) (by decide +kernel)
private theorem p12105720269 : Nat.Prime 12105720269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (159285793, 1)]) (.cons p2 (.cons p19 (.cons p159285793 .nil))) (by decide +kernel)
private theorem p1081061 : Nat.Prime 1081061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (191, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p283 .nil)))) (by decide +kernel)
private theorem p12105721079 : Nat.Prime 12105721079 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (11, 1), (509, 1), (1081061, 1)]) (.cons p2 (.cons p11 (.cons p509 (.cons p1081061 .nil)))) (by decide +kernel)
private theorem row27505 : Covered 27505 27506 :=
  one (certified_pair (j:=27505) (d:=405) p12105720269 p12105721079 (by decide +kernel))
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p20110631 : Nat.Prime 20110631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (29, 1), (31, 1), (2237, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p31 (.cons p2237 .nil))))) (by decide +kernel)
private theorem p12106599863 : Nat.Prime 12106599863 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (43, 1), (20110631, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p20110631 .nil)))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p3026650483 : Nat.Prime 3026650483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (29, 1), (691, 1), (2797, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p691 (.cons p2797 .nil))))) (by decide +kernel)
private theorem p12106601933 : Nat.Prime 12106601933 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3026650483, 1)]) (.cons p2 (.cons p3026650483 .nil)) (by decide +kernel)
private theorem row27506 : Covered 27506 27507 :=
  one (certified_pair (j:=27506) (d:=1035) p12106599863 p12106601933 (by decide +kernel))
private theorem p12379837 : Nat.Prime 12379837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (293, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p293 (.cons p503 .nil))))) (by decide +kernel)
private theorem p12107480587 : Nat.Prime 12107480587 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (12379837, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p12379837 .nil)))) (by decide +kernel)
private theorem p5953 : Nat.Prime 5953 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p23813 : Nat.Prime 23813 :=
  certified_prime (a:=2) (f:=[(2, 2), (5953, 1)]) (.cons p2 (.cons p5953 .nil)) (by decide +kernel)
private theorem p12107481721 : Nat.Prime 12107481721 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (223, 1), (23813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p223 (.cons p23813 .nil)))))) (by decide +kernel)
private theorem row27507 : Covered 27507 27508 :=
  one (certified_pair (j:=27507) (d:=567) p12107480587 p12107481721 (by decide +kernel))
private theorem p411821 : Nat.Prime 411821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p349 .nil)))) (by decide +kernel)
private theorem p12108361043 : Nat.Prime 12108361043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (61, 1), (241, 1), (411821, 1)]) (.cons p2 (.cons p61 (.cons p241 (.cons p411821 .nil)))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p3220309 : Nat.Prime 3220309 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (13, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p983 .nil))))) (by decide +kernel)
private theorem p12108361841 : Nat.Prime 12108361841 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (47, 1), (3220309, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p3220309 .nil)))) (by decide +kernel)
private theorem row27508 : Covered 27508 27509 :=
  one (certified_pair (j:=27508) (d:=399) p12108361043 p12108361841 (by decide +kernel))
private theorem p2957 : Nat.Prime 2957 :=
  certified_prime (a:=2) (f:=[(2, 2), (739, 1)]) (.cons p2 (.cons p739 .nil)) (by decide +kernel)
private theorem p106453 : Nat.Prime 106453 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (2957, 1)]) (.cons p2 (.cons p3 (.cons p2957 .nil))) (by decide +kernel)
private theorem p12109241657 : Nat.Prime 12109241657 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (59, 1), (241, 1), (106453, 1)]) (.cons p2 (.cons p59 (.cons p241 (.cons p106453 .nil)))) (by decide +kernel)
private theorem p271849 : Nat.Prime 271849 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p241 .nil)))) (by decide +kernel)
private theorem p1513655233 : Nat.Prime 1513655233 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (29, 1), (271849, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p271849 .nil)))) (by decide +kernel)
private theorem p6054620933 : Nat.Prime 6054620933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1513655233, 1)]) (.cons p2 (.cons p1513655233 .nil)) (by decide +kernel)
private theorem p12109241867 : Nat.Prime 12109241867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6054620933, 1)]) (.cons p2 (.cons p6054620933 .nil)) (by decide +kernel)
private theorem row27509 : Covered 27509 27510 :=
  one (certified_pair (j:=27509) (d:=105) p12109241657 p12109241867 (by decide +kernel))
private theorem p9949 : Nat.Prime 9949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p829 .nil))) (by decide +kernel)
private theorem p20287 : Nat.Prime 20287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12110121781 : Nat.Prime 12110121781 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (9949, 1), (20287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9949 (.cons p20287 .nil))))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p948029 : Nat.Prime 948029 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (2663, 1)]) (.cons p2 (.cons p89 (.cons p2663 .nil))) (by decide +kernel)
private theorem p12110122447 : Nat.Prime 12110122447 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2129, 1), (948029, 1)]) (.cons p2 (.cons p3 (.cons p2129 (.cons p948029 .nil)))) (by decide +kernel)
private theorem row27510 : Covered 27510 27511 :=
  one (certified_pair (j:=27510) (d:=333) p12110121781 p12110122447 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p1502233 : Nat.Prime 1502233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1181 .nil)))) (by decide +kernel)
private theorem p12111002447 : Nat.Prime 12111002447 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (29, 1), (139, 1), (1502233, 1)]) (.cons p2 (.cons p29 (.cons p139 (.cons p1502233 .nil)))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p2041639 : Nat.Prime 2041639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (227, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p12111002549 : Nat.Prime 12111002549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (1483, 1), (2041639, 1)]) (.cons p2 (.cons p1483 (.cons p2041639 .nil))) (by decide +kernel)
private theorem row27511 : Covered 27511 27512 :=
  one (certified_pair (j:=27511) (d:=51) p12111002447 p12111002549 (by decide +kernel))
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p10699543 : Nat.Prime 10699543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 3), (1733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1733 .nil)))) (by decide +kernel)
private theorem p12111882677 : Nat.Prime 12111882677 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (283, 1), (10699543, 1)]) (.cons p2 (.cons p283 (.cons p10699543 .nil))) (by decide +kernel)
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p12111883151 : Nat.Prime 12111883151 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (139, 1), (257, 1), (6781, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p257 (.cons p6781 .nil))))) (by decide +kernel)
private theorem row27512 : Covered 27512 27513 :=
  one (certified_pair (j:=27512) (d:=237) p12111882677 p12111883151 (by decide +kernel))
private theorem p15401 : Nat.Prime 15401 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p12112763293 : Nat.Prime 12112763293 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (3121, 1), (15401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3121 (.cons p15401 .nil))))) (by decide +kernel)
private theorem p4861 : Nat.Prime 4861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p29167 : Nat.Prime 29167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4861, 1)]) (.cons p2 (.cons p3 (.cons p4861 .nil))) (by decide +kernel)
private theorem p12112763431 : Nat.Prime 12112763431 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1), (127, 1), (29167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p127 (.cons p29167 .nil)))))) (by decide +kernel)
private theorem row27513 : Covered 27513 27514 :=
  one (certified_pair (j:=27513) (d:=69) p12112763293 p12112763431 (by decide +kernel))
private theorem p17669 : Nat.Prime 17669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (631, 1)]) (.cons p2 (.cons p7 (.cons p631 .nil))) (by decide +kernel)
private theorem p35339 : Nat.Prime 35339 :=
  certified_prime (a:=2) (f:=[(2, 1), (17669, 1)]) (.cons p2 (.cons p17669 .nil)) (by decide +kernel)
private theorem p465909377 : Nat.Prime 465909377 :=
  certified_prime (a:=3) (f:=[(2, 7), (103, 1), (35339, 1)]) (.cons p2 (.cons p103 (.cons p35339 .nil))) (by decide +kernel)
private theorem p12113643803 : Nat.Prime 12113643803 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (465909377, 1)]) (.cons p2 (.cons p13 (.cons p465909377 .nil))) (by decide +kernel)
private theorem p23295469 : Nat.Prime 23295469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1), (73, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p73 (.cons p131 .nil)))))) (by decide +kernel)
private theorem p12113643881 : Nat.Prime 12113643881 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (13, 1), (23295469, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23295469 .nil)))) (by decide +kernel)
private theorem row27514 : Covered 27514 27515 :=
  one (certified_pair (j:=27514) (d:=39) p12113643803 p12113643881 (by decide +kernel))
private theorem p5323 : Nat.Prime 5323 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p53231 : Nat.Prime 53231 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (5323, 1)]) (.cons p2 (.cons p5 (.cons p5323 .nil))) (by decide +kernel)
private theorem p54082697 : Nat.Prime 54082697 :=
  certified_prime (a:=3) (f:=[(2, 3), (127, 1), (53231, 1)]) (.cons p2 (.cons p127 (.cons p53231 .nil))) (by decide +kernel)
private theorem p12114524129 : Nat.Prime 12114524129 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (7, 1), (54082697, 1)]) (.cons p2 (.cons p7 (.cons p54082697 .nil))) (by decide +kernel)
private theorem p151477 : Nat.Prime 151477 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p971 .nil)))) (by decide +kernel)
private theorem p465943253 : Nat.Prime 465943253 :=
  certified_prime (a:=2) (f:=[(2, 2), (769, 1), (151477, 1)]) (.cons p2 (.cons p769 (.cons p151477 .nil))) (by decide +kernel)
private theorem p12114524579 : Nat.Prime 12114524579 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (13, 1), (465943253, 1)]) (.cons p2 (.cons p13 (.cons p465943253 .nil))) (by decide +kernel)
private theorem row27515 : Covered 27515 27516 :=
  one (certified_pair (j:=27515) (d:=225) p12114524129 p12114524579 (by decide +kernel))
private theorem p12115404493 : Nat.Prime 12115404493 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (4871, 1), (10909, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4871 (.cons p10909 .nil))))) (by decide +kernel)
private theorem p2017217 : Nat.Prime 2017217 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1), (733, 1)]) (.cons p2 (.cons p43 (.cons p733 .nil))) (by decide +kernel)
private theorem p12115405303 : Nat.Prime 12115405303 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (2017217, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p2017217 .nil)))))) (by decide +kernel)
private theorem row27516 : Covered 27516 27517 :=
  one (certified_pair (j:=27516) (d:=405) p12115404493 p12115405303 (by decide +kernel))
private theorem p9479 : Nat.Prime 9479 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (677, 1)]) (.cons p2 (.cons p7 (.cons p677 .nil))) (by decide +kernel)
private theorem p79889 : Nat.Prime 79889 :=
  certified_prime (a:=3) (f:=[(2, 4), (4993, 1)]) (.cons p2 (.cons p4993 .nil)) (by decide +kernel)
private theorem p12116285297 : Nat.Prime 12116285297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (9479, 1), (79889, 1)]) (.cons p2 (.cons p9479 (.cons p79889 .nil))) (by decide +kernel)
private theorem p15643 : Nat.Prime 15643 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p12116285651 : Nat.Prime 12116285651 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (2213, 1), (15643, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2213 (.cons p15643 .nil))))) (by decide +kernel)
private theorem row27517 : Covered 27517 27518 :=
  one (certified_pair (j:=27517) (d:=177) p12116285297 p12116285651 (by decide +kernel))
private theorem p2115427 : Nat.Prime 2115427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (271, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p1301 .nil)))) (by decide +kernel)
private theorem p12117165857 : Nat.Prime 12117165857 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (179, 1), (2115427, 1)]) (.cons p2 (.cons p179 (.cons p2115427 .nil))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p181297 : Nat.Prime 181297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (1259, 1)]) (.cons p2 (.cons p3 (.cons p1259 .nil))) (by decide +kernel)
private theorem p865511879 : Nat.Prime 865511879 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (31, 1), (181297, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p31 (.cons p181297 .nil))))) (by decide +kernel)
private theorem p12117166307 : Nat.Prime 12117166307 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (865511879, 1)]) (.cons p2 (.cons p7 (.cons p865511879 .nil))) (by decide +kernel)
private theorem row27518 : Covered 27518 27519 :=
  one (certified_pair (j:=27518) (d:=225) p12117165857 p12117166307 (by decide +kernel))
private theorem p12118046557 : Nat.Prime 12118046557 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (17, 1), (19, 2), (2137, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p19 (.cons p2137 .nil))))))) (by decide +kernel)
private theorem p9173 : Nat.Prime 9173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2293, 1)]) (.cons p2 (.cons p2293 .nil)) (by decide +kernel)
private theorem p61202257 : Nat.Prime 61202257 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1), (9173, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p9173 .nil)))) (by decide +kernel)
private theorem p12118046887 : Nat.Prime 12118046887 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (61202257, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61202257 .nil)))) (by decide +kernel)
private theorem row27519 : Covered 27519 27520 :=
  one (certified_pair (j:=27519) (d:=165) p12118046557 p12118046887 (by decide +kernel))
private theorem p12118927361 : Nat.Prime 12118927361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 11), (5, 1), (17, 1), (43, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p1619 .nil))))) (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p1068877 : Nat.Prime 1068877 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (3299, 1)]) (.cons p2 (.cons p3 (.cons p3299 .nil))) (by decide +kernel)
private theorem p12118927427 : Nat.Prime 12118927427 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5669, 1), (1068877, 1)]) (.cons p2 (.cons p5669 (.cons p1068877 .nil))) (by decide +kernel)
private theorem row27520 : Covered 27520 27521 :=
  one (certified_pair (j:=27520) (d:=33) p12118927361 p12118927427 (by decide +kernel))
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p10687 : Nat.Prime 10687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p137 .nil)))) (by decide +kernel)
private theorem p64123 : Nat.Prime 64123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (10687, 1)]) (.cons p2 (.cons p3 (.cons p10687 .nil))) (by decide +kernel)
private theorem p256493 : Nat.Prime 256493 :=
  certified_prime (a:=2) (f:=[(2, 2), (64123, 1)]) (.cons p2 (.cons p64123 .nil)) (by decide +kernel)
private theorem p12119807237 : Nat.Prime 12119807237 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11813, 1), (256493, 1)]) (.cons p2 (.cons p11813 (.cons p256493 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p28597 : Nat.Prime 28597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p2383 .nil))) (by decide +kernel)
private theorem p12119808959 : Nat.Prime 12119808959 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (19, 2), (587, 1), (28597, 1)]) (.cons p2 (.cons p19 (.cons p587 (.cons p28597 .nil)))) (by decide +kernel)
private theorem row27521 : Covered 27521 27522 :=
  one (certified_pair (j:=27521) (d:=861) p12119807237 p12119808959 (by decide +kernel))
private theorem p7933 : Nat.Prime 7933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p254647 : Nat.Prime 254647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (43, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p47 .nil))))) (by decide +kernel)
private theorem p12120687907 : Nat.Prime 12120687907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7933, 1), (254647, 1)]) (.cons p2 (.cons p3 (.cons p7933 (.cons p254647 .nil)))) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p12120689761 : Nat.Prime 12120689761 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 5), (3, 1), (5, 1), (19, 1), (487, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p487 (.cons p2729 .nil)))))) (by decide +kernel)
private theorem row27522 : Covered 27522 27523 :=
  one (certified_pair (j:=27522) (d:=927) p12120687907 p12120689761 (by decide +kernel))
private theorem p12121569461 : Nat.Prime 12121569461 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 2), (13, 1), (19, 1), (2897, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p19 (.cons p2897 .nil))))))) (by decide +kernel)
private theorem p60007771 : Nat.Prime 60007771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (109, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p2039 .nil))))) (by decide +kernel)
private theorem p12121569743 : Nat.Prime 12121569743 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (101, 1), (60007771, 1)]) (.cons p2 (.cons p101 (.cons p60007771 .nil))) (by decide +kernel)
private theorem row27523 : Covered 27523 27524 :=
  one (certified_pair (j:=27523) (d:=141) p12121569461 p12121569743 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5659 : Nat.Prime 5659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p12122449487 : Nat.Prime 12122449487 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (53, 1), (2887, 1), (5659, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p2887 (.cons p5659 .nil))))) (by decide +kernel)
private theorem p46807 : Nat.Prime 46807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p269 .nil)))) (by decide +kernel)
private theorem p64747 : Nat.Prime 64747 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p12122451317 : Nat.Prime 12122451317 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (46807, 1), (64747, 1)]) (.cons p2 (.cons p46807 (.cons p64747 .nil))) (by decide +kernel)
private theorem row27524 : Covered 27524 27525 :=
  one (certified_pair (j:=27524) (d:=915) p12122449487 p12122451317 (by decide +kernel))
private theorem p5189 : Nat.Prime 5189 :=
  certified_prime (a:=2) (f:=[(2, 2), (1297, 1)]) (.cons p2 (.cons p1297 .nil)) (by decide +kernel)
private theorem p24337 : Nat.Prime 24337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p12123330529 : Nat.Prime 12123330529 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (5189, 1), (24337, 1)]) (.cons p2 (.cons p3 (.cons p5189 (.cons p24337 .nil)))) (by decide +kernel)
private theorem p10781 : Nat.Prime 10781 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p86249 : Nat.Prime 86249 :=
  certified_prime (a:=3) (f:=[(2, 3), (10781, 1)]) (.cons p2 (.cons p10781 .nil)) (by decide +kernel)
private theorem p12123331939 : Nat.Prime 12123331939 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 3), (19, 1), (137, 1), (86249, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 (.cons p86249 .nil))))) (by decide +kernel)
private theorem row27525 : Covered 27525 27526 :=
  one (certified_pair (j:=27525) (d:=705) p12123330529 p12123331939 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p3903481 : Nat.Prime 3903481 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (1549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1549 .nil))))) (by decide +kernel)
private theorem p12124211987 : Nat.Prime 12124211987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1553, 1), (3903481, 1)]) (.cons p2 (.cons p1553 (.cons p3903481 .nil))) (by decide +kernel)
private theorem p39882277 : Nat.Prime 39882277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (23, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p983 .nil))))) (by decide +kernel)
private theorem p12124212209 : Nat.Prime 12124212209 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (19, 1), (39882277, 1)]) (.cons p2 (.cons p19 (.cons p39882277 .nil))) (by decide +kernel)
private theorem row27526 : Covered 27526 27527 :=
  one (certified_pair (j:=27526) (d:=111) p12124211987 p12124212209 (by decide +kernel))
private theorem p71741 : Nat.Prime 71741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p211 .nil)))) (by decide +kernel)
private theorem p4447943 : Nat.Prime 4447943 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (71741, 1)]) (.cons p2 (.cons p31 (.cons p71741 .nil))) (by decide +kernel)
private theorem p12125092619 : Nat.Prime 12125092619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (29, 1), (47, 1), (4447943, 1)]) (.cons p2 (.cons p29 (.cons p47 (.cons p4447943 .nil)))) (by decide +kernel)
private theorem p6796577 : Nat.Prime 6796577 :=
  certified_prime (a:=3) (f:=[(2, 5), (47, 1), (4519, 1)]) (.cons p2 (.cons p47 (.cons p4519 .nil))) (by decide +kernel)
private theorem p12125093369 : Nat.Prime 12125093369 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (223, 1), (6796577, 1)]) (.cons p2 (.cons p223 (.cons p6796577 .nil))) (by decide +kernel)
private theorem row27527 : Covered 27527 27528 :=
  one (certified_pair (j:=27527) (d:=375) p12125092619 p12125093369 (by decide +kernel))
private theorem p235877 : Nat.Prime 235877 :=
  certified_prime (a:=2) (f:=[(2, 2), (109, 1), (541, 1)]) (.cons p2 (.cons p109 (.cons p541 .nil))) (by decide +kernel)
private theorem p1415263 : Nat.Prime 1415263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (235877, 1)]) (.cons p2 (.cons p3 (.cons p235877 .nil))) (by decide +kernel)
private theorem p48118943 : Nat.Prime 48118943 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1415263, 1)]) (.cons p2 (.cons p17 (.cons p1415263 .nil))) (by decide +kernel)
private theorem p12125973637 : Nat.Prime 12125973637 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (48118943, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p48118943 .nil)))) (by decide +kernel)
private theorem p2020995701 : Nat.Prime 2020995701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (43, 1), (27647, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p27647 .nil))))) (by decide +kernel)
private theorem p12125974207 : Nat.Prime 12125974207 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2020995701, 1)]) (.cons p2 (.cons p3 (.cons p2020995701 .nil))) (by decide +kernel)
private theorem row27528 : Covered 27528 27529 :=
  one (certified_pair (j:=27528) (d:=285) p12125973637 p12125974207 (by decide +kernel))
private theorem p16451 : Nat.Prime 16451 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p12126854651 : Nat.Prime 12126854651 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (23, 1), (641, 1), (16451, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p641 (.cons p16451 .nil))))) (by decide +kernel)
private theorem p7297 : Nat.Prime 7297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p12126855113 : Nat.Prime 12126855113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (293, 1), (709, 1), (7297, 1)]) (.cons p2 (.cons p293 (.cons p709 (.cons p7297 .nil)))) (by decide +kernel)
private theorem row27529 : Covered 27529 27530 :=
  one (certified_pair (j:=27529) (d:=231) p12126854651 p12126855113 (by decide +kernel))
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p178349051 : Nat.Prime 178349051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (97, 1), (3343, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 (.cons p3343 .nil))))) (by decide +kernel)
private theorem p12127735469 : Nat.Prime 12127735469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (178349051, 1)]) (.cons p2 (.cons p17 (.cons p178349051 .nil))) (by decide +kernel)
private theorem p81901 : Nat.Prime 81901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p12127736279 : Nat.Prime 12127736279 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (1511, 1), (81901, 1)]) (.cons p2 (.cons p7 (.cons p1511 (.cons p81901 .nil)))) (by decide +kernel)
private theorem row27530 : Covered 27530 27531 :=
  one (certified_pair (j:=27530) (d:=405) p12127735469 p12127736279 (by decide +kernel))
private theorem p6217 : Nat.Prime 6217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p584399 : Nat.Prime 584399 :=
  certified_prime (a:=7) (f:=[(2, 1), (47, 1), (6217, 1)]) (.cons p2 (.cons p47 (.cons p6217 .nil))) (by decide +kernel)
private theorem p12128616847 : Nat.Prime 12128616847 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (1153, 1), (584399, 1)]) (.cons p2 (.cons p3 (.cons p1153 (.cons p584399 .nil)))) (by decide +kernel)
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p70571 : Nat.Prime 70571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7057, 1)]) (.cons p2 (.cons p5 (.cons p7057 .nil))) (by decide +kernel)
private theorem p4657687 : Nat.Prime 4657687 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (70571, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p70571 .nil)))) (by decide +kernel)
private theorem p12128616949 : Nat.Prime 12128616949 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (31, 1), (4657687, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p4657687 .nil))))) (by decide +kernel)
private theorem row27531 : Covered 27531 27532 :=
  one (certified_pair (j:=27531) (d:=51) p12128616847 p12128616949 (by decide +kernel))
private theorem p17569 : Nat.Prime 17569 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p14828237 : Nat.Prime 14828237 :=
  certified_prime (a:=2) (f:=[(2, 2), (211, 1), (17569, 1)]) (.cons p2 (.cons p211 (.cons p17569 .nil))) (by decide +kernel)
private theorem p12129497867 : Nat.Prime 12129497867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (409, 1), (14828237, 1)]) (.cons p2 (.cons p409 (.cons p14828237 .nil))) (by decide +kernel)
private theorem p11867 : Nat.Prime 11867 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (349, 1)]) (.cons p2 (.cons p17 (.cons p349 .nil))) (by decide +kernel)
private theorem p12129498041 : Nat.Prime 12129498041 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (23, 1), (101, 1), (11867, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p101 (.cons p11867 .nil)))))) (by decide +kernel)
private theorem row27532 : Covered 27532 27533 :=
  one (certified_pair (j:=27532) (d:=87) p12129497867 p12129498041 (by decide +kernel))
private theorem p418751 : Nat.Prime 418751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 5), (67, 1)]) (.cons p2 (.cons p5 (.cons p67 .nil))) (by decide +kernel)
private theorem p3032594743 : Nat.Prime 3032594743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (71, 1), (418751, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p71 (.cons p418751 .nil))))) (by decide +kernel)
private theorem p12130378973 : Nat.Prime 12130378973 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3032594743, 1)]) (.cons p2 (.cons p3032594743 .nil)) (by decide +kernel)
private theorem p30509 : Nat.Prime 30509 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (263, 1)]) (.cons p2 (.cons p29 (.cons p263 .nil))) (by decide +kernel)
private theorem p17085041 : Nat.Prime 17085041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (30509, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p30509 .nil)))) (by decide +kernel)
private theorem p12130379111 : Nat.Prime 12130379111 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (71, 1), (17085041, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p17085041 .nil)))) (by decide +kernel)
private theorem row27533 : Covered 27533 27534 :=
  one (certified_pair (j:=27533) (d:=69) p12130378973 p12130379111 (by decide +kernel))
private theorem p12713 : Nat.Prime 12713 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (227, 1)]) (.cons p2 (.cons p7 (.cons p227 .nil))) (by decide +kernel)
private theorem p1779821 : Nat.Prime 1779821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (12713, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p12713 .nil)))) (by decide +kernel)
private theorem p12131259937 : Nat.Prime 12131259937 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 5), (3, 1), (71, 1), (1779821, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1779821 .nil)))) (by decide +kernel)
private theorem p288839533 : Nat.Prime 288839533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (229, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p229 (.cons p1181 .nil))))) (by decide +kernel)
private theorem p12131260387 : Nat.Prime 12131260387 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 1), (3, 1), (7, 1), (288839533, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p288839533 .nil)))) (by decide +kernel)
private theorem row27534 : Covered 27534 27535 :=
  one (certified_pair (j:=27534) (d:=225) p12131259937 p12131260387 (by decide +kernel))
private theorem p577721 : Nat.Prime 577721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p101 .nil))))) (by decide +kernel)
private theorem p173316301 : Nat.Prime 173316301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (577721, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p577721 .nil)))) (by decide +kernel)
private theorem p12132141071 : Nat.Prime 12132141071 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (173316301, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p173316301 .nil)))) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p3033035389 : Nat.Prime 3033035389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (3331, 1), (8431, 1)]) (.cons p2 (.cons p3 (.cons p3331 (.cons p8431 .nil)))) (by decide +kernel)
private theorem p12132141557 : Nat.Prime 12132141557 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3033035389, 1)]) (.cons p2 (.cons p3033035389 .nil)) (by decide +kernel)
private theorem row27535 : Covered 27535 27536 :=
  one (certified_pair (j:=27535) (d:=243) p12132141071 p12132141557 (by decide +kernel))
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p77243 : Nat.Prime 77243 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3511, 1)]) (.cons p2 (.cons p11 (.cons p3511 .nil))) (by decide +kernel)
private theorem p12133021469 : Nat.Prime 12133021469 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (107, 1), (367, 1), (77243, 1)]) (.cons p2 (.cons p107 (.cons p367 (.cons p77243 .nil)))) (by decide +kernel)
private theorem p17987 : Nat.Prime 17987 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 2)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p20289337 : Nat.Prime 20289337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (47, 1), (17987, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p17987 .nil)))) (by decide +kernel)
private theorem p12133023527 : Nat.Prime 12133023527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (20289337, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p20289337 .nil)))) (by decide +kernel)
private theorem row27536 : Covered 27536 27537 :=
  one (certified_pair (j:=27536) (d:=1029) p12133021469 p12133023527 (by decide +kernel))
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p5861789 : Nat.Prime 5861789 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1), (3583, 1)]) (.cons p2 (.cons p409 (.cons p3583 .nil))) (by decide +kernel)
private theorem p12133903231 : Nat.Prime 12133903231 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (5861789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p5861789 .nil))))) (by decide +kernel)
private theorem p12133904197 : Nat.Prime 12133904197 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (79, 1), (383, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 (.cons p383 (.cons p1453 .nil)))))) (by decide +kernel)
private theorem row27537 : Covered 27537 27538 :=
  one (certified_pair (j:=27537) (d:=483) p12133903231 p12133904197 (by decide +kernel))
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p866770349 : Nat.Prime 866770349 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (1733, 1), (6581, 1)]) (.cons p2 (.cons p19 (.cons p1733 (.cons p6581 .nil)))) (by decide +kernel)
private theorem p12134784887 : Nat.Prime 12134784887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (866770349, 1)]) (.cons p2 (.cons p7 (.cons p866770349 .nil))) (by decide +kernel)
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p118061 : Nat.Prime 118061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5903, 1)]) (.cons p2 (.cons p5 (.cons p5903 .nil))) (by decide +kernel)
private theorem p3777953 : Nat.Prime 3777953 :=
  certified_prime (a:=3) (f:=[(2, 5), (118061, 1)]) (.cons p2 (.cons p118061 .nil)) (by decide +kernel)
private theorem p12134785037 : Nat.Prime 12134785037 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (11, 1), (73, 1), (3777953, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p3777953 .nil)))) (by decide +kernel)
private theorem row27538 : Covered 27538 27539 :=
  one (certified_pair (j:=27538) (d:=75) p12134784887 p12134785037 (by decide +kernel))
private theorem p8831 : Nat.Prime 8831 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (883, 1)]) (.cons p2 (.cons p5 (.cons p883 .nil))) (by decide +kernel)
private theorem p12135666173 : Nat.Prime 12135666173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (2887, 1), (8831, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2887 (.cons p8831 .nil))))) (by decide +kernel)
private theorem p209597 : Nat.Prime 209597 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (859, 1)]) (.cons p2 (.cons p61 (.cons p859 .nil))) (by decide +kernel)
private theorem p1213566631 : Nat.Prime 1213566631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (193, 1), (209597, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p209597 .nil))))) (by decide +kernel)
private theorem p12135666311 : Nat.Prime 12135666311 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (1213566631, 1)]) (.cons p2 (.cons p5 (.cons p1213566631 .nil))) (by decide +kernel)
private theorem row27539 : Covered 27539 27540 :=
  one (certified_pair (j:=27539) (d:=69) p12135666173 p12135666311 (by decide +kernel))
private theorem p353629 : Nat.Prime 353629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p47 .nil))))) (by decide +kernel)
private theorem p12136547281 : Nat.Prime 12136547281 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (13, 1), (353629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p353629 .nil)))))) (by decide +kernel)
private theorem p3050917 : Nat.Prime 3050917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p797 .nil))))) (by decide +kernel)
private theorem p12136547827 : Nat.Prime 12136547827 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (17, 1), (3050917, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p3050917 .nil))))) (by decide +kernel)
private theorem row27540 : Covered 27540 27541 :=
  one (certified_pair (j:=27540) (d:=273) p12136547281 p12136547827 (by decide +kernel))
private theorem p6311 : Nat.Prime 6311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (631, 1)]) (.cons p2 (.cons p5 (.cons p631 .nil))) (by decide +kernel)
private theorem p12137428799 : Nat.Prime 12137428799 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 1), (19, 1), (43, 1), (107, 1), (6311, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p43 (.cons p107 (.cons p6311 .nil)))))) (by decide +kernel)
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p10133 : Nat.Prime 10133 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (149, 1)]) (.cons p2 (.cons p17 (.cons p149 .nil))) (by decide +kernel)
private theorem p12137428997 : Nat.Prime 12137428997 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (3889, 1), (10133, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p3889 (.cons p10133 .nil))))) (by decide +kernel)
private theorem row27541 : Covered 27541 27542 :=
  one (certified_pair (j:=27541) (d:=99) p12137428799 p12137428997 (by decide +kernel))
private theorem p6883 : Nat.Prime 6883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p6896767 : Nat.Prime 6896767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (167, 1), (6883, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p6883 .nil)))) (by decide +kernel)
private theorem p1517288741 : Nat.Prime 1517288741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (6896767, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6896767 .nil)))) (by decide +kernel)
private theorem p12138309929 : Nat.Prime 12138309929 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1517288741, 1)]) (.cons p2 (.cons p1517288741 .nil)) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p3819481 : Nat.Prime 3819481 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p4547 .nil))))) (by decide +kernel)
private theorem p12138310619 : Nat.Prime 12138310619 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (227, 1), (3819481, 1)]) (.cons p2 (.cons p7 (.cons p227 (.cons p3819481 .nil)))) (by decide +kernel)
private theorem row27542 : Covered 27542 27543 :=
  one (certified_pair (j:=27542) (d:=345) p12138309929 p12138310619 (by decide +kernel))
private theorem p70289 : Nat.Prime 70289 :=
  certified_prime (a:=3) (f:=[(2, 4), (23, 1), (191, 1)]) (.cons p2 (.cons p23 (.cons p191 .nil))) (by decide +kernel)
private theorem p12139191457 : Nat.Prime 12139191457 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (257, 1), (70289, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p257 (.cons p70289 .nil))))) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p33167191 : Nat.Prime 33167191 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (43, 1), (3673, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 (.cons p3673 .nil)))))) (by decide +kernel)
private theorem p12139191907 : Nat.Prime 12139191907 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (33167191, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p33167191 .nil)))) (by decide +kernel)
private theorem row27543 : Covered 27543 27544 :=
  one (certified_pair (j:=27543) (d:=225) p12139191457 p12139191907 (by decide +kernel))
private theorem p52673 : Nat.Prime 52673 :=
  certified_prime (a:=3) (f:=[(2, 6), (823, 1)]) (.cons p2 (.cons p823 .nil)) (by decide +kernel)
private theorem p12140073041 : Nat.Prime 12140073041 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (43, 1), (67, 1), (52673, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p67 (.cons p52673 .nil))))) (by decide +kernel)
private theorem p33910819 : Nat.Prime 33910819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (311, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p311 (.cons p1069 .nil))))) (by decide +kernel)
private theorem p12140073203 : Nat.Prime 12140073203 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (179, 1), (33910819, 1)]) (.cons p2 (.cons p179 (.cons p33910819 .nil))) (by decide +kernel)
private theorem row27544 : Covered 27544 27545 :=
  one (certified_pair (j:=27544) (d:=81) p12140073041 p12140073203 (by decide +kernel))
private theorem p88799 : Nat.Prime 88799 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (1531, 1)]) (.cons p2 (.cons p29 (.cons p1531 .nil))) (by decide +kernel)
private theorem p12140954477 : Nat.Prime 12140954477 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (257, 1), (88799, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p257 (.cons p88799 .nil))))) (by decide +kernel)
private theorem p1214095471 : Nat.Prime 1214095471 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (31, 1), (283, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 (.cons p283 (.cons p659 .nil))))))) (by decide +kernel)
private theorem p12140954711 : Nat.Prime 12140954711 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 1), (1214095471, 1)]) (.cons p2 (.cons p5 (.cons p1214095471 .nil))) (by decide +kernel)
private theorem row27545 : Covered 27545 27546 :=
  one (certified_pair (j:=27545) (d:=117) p12140954477 p12140954711 (by decide +kernel))
private theorem p1361803 : Nat.Prime 1361803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 2), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p79 .nil))))) (by decide +kernel)
private theorem p12141835549 : Nat.Prime 12141835549 :=
  certified_prime_with_fuel (fuel:=34) (a:=10) (f:=[(2, 2), (3, 1), (743, 1), (1361803, 1)]) (.cons p2 (.cons p3 (.cons p743 (.cons p1361803 .nil)))) (by decide +kernel)
private theorem p40237 : Nat.Prime 40237 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p479 .nil)))) (by decide +kernel)
private theorem p12141836647 : Nat.Prime 12141836647 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (2647, 1), (40237, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2647 (.cons p40237 .nil))))) (by decide +kernel)
private theorem row27546 : Covered 27546 27547 :=
  one (certified_pair (j:=27546) (d:=549) p12141835549 p12141836647 (by decide +kernel))
private theorem p12142717217 : Nat.Prime 12142717217 :=
  certified_prime_with_fuel (fuel:=34) (a:=17) (f:=[(2, 5), (7, 1), (53, 1), (73, 1), (14011, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p73 (.cons p14011 .nil))))) (by decide +kernel)
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p12142718051 : Nat.Prime 12142718051 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 2), (227, 1), (439, 1), (2437, 1)]) (.cons p2 (.cons p5 (.cons p227 (.cons p439 (.cons p2437 .nil))))) (by decide +kernel)
private theorem row27547 : Covered 27547 27548 :=
  one (certified_pair (j:=27547) (d:=417) p12142717217 p12142718051 (by decide +kernel))
private theorem p7901 : Nat.Prime 7901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (79, 1)]) (.cons p2 (.cons p5 (.cons p79 .nil))) (by decide +kernel)
private theorem p15803 : Nat.Prime 15803 :=
  certified_prime (a:=2) (f:=[(2, 1), (7901, 1)]) (.cons p2 (.cons p7901 .nil)) (by decide +kernel)
private theorem p31607 : Nat.Prime 31607 :=
  certified_prime (a:=5) (f:=[(2, 1), (15803, 1)]) (.cons p2 (.cons p15803 .nil)) (by decide +kernel)
private theorem p192103 : Nat.Prime 192103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p317 .nil)))) (by decide +kernel)
private theorem p12143599043 : Nat.Prime 12143599043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (31607, 1), (192103, 1)]) (.cons p2 (.cons p31607 (.cons p192103 .nil))) (by decide +kernel)
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p4743593 : Nat.Prime 4743593 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (12101, 1)]) (.cons p2 (.cons p7 (.cons p12101 .nil))) (by decide +kernel)
private theorem p9487187 : Nat.Prime 9487187 :=
  certified_prime (a:=2) (f:=[(2, 1), (4743593, 1)]) (.cons p2 (.cons p4743593 .nil)) (by decide +kernel)
private theorem p12143599361 : Nat.Prime 12143599361 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 8), (5, 1), (9487187, 1)]) (.cons p2 (.cons p5 (.cons p9487187 .nil))) (by decide +kernel)
private theorem row27548 : Covered 27548 27549 :=
  one (certified_pair (j:=27548) (d:=159) p12143599043 p12143599361 (by decide +kernel))
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p15289 : Nat.Prime 15289 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12144480793 : Nat.Prime 12144480793 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (1439, 1), (15289, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1439 (.cons p15289 .nil))))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p477941 : Nat.Prime 477941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (1039, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p12144480811 : Nat.Prime 12144480811 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 2), (477941, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p477941 .nil)))))) (by decide +kernel)
private theorem row27549 : Covered 27549 27550 :=
  one (certified_pair (j:=27549) (d:=9) p12144480793 p12144480811 (by decide +kernel))
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11239 : Nat.Prime 11239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p1873 .nil))) (by decide +kernel)
private theorem p247259 : Nat.Prime 247259 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (11239, 1)]) (.cons p2 (.cons p11 (.cons p11239 .nil))) (by decide +kernel)
private theorem p151817027 : Nat.Prime 151817027 :=
  certified_prime (a:=2) (f:=[(2, 1), (307, 1), (247259, 1)]) (.cons p2 (.cons p307 (.cons p247259 .nil))) (by decide +kernel)
private theorem p12145362161 : Nat.Prime 12145362161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (151817027, 1)]) (.cons p2 (.cons p5 (.cons p151817027 .nil))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p2122573 : Nat.Prime 2122573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (2239, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2239 .nil)))) (by decide +kernel)
private theorem p12145362707 : Nat.Prime 12145362707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (2861, 1), (2122573, 1)]) (.cons p2 (.cons p2861 (.cons p2122573 .nil))) (by decide +kernel)
private theorem row27550 : Covered 27550 27551 :=
  one (certified_pair (j:=27550) (d:=273) p12145362161 p12145362707 (by decide +kernel))
private theorem p5009 : Nat.Prime 5009 :=
  certified_prime (a:=3) (f:=[(2, 4), (313, 1)]) (.cons p2 (.cons p313 .nil)) (by decide +kernel)
private theorem p7873 : Nat.Prime 7873 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p12146243957 : Nat.Prime 12146243957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (5009, 1), (7873, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p5009 (.cons p7873 .nil))))) (by decide +kernel)
private theorem p99559379 : Nat.Prime 99559379 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (37, 1), (2729, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p37 (.cons p2729 .nil))))) (by decide +kernel)
private theorem p12146244239 : Nat.Prime 12146244239 :=
  certified_prime_with_fuel (fuel:=34) (a:=19) (f:=[(2, 1), (61, 1), (99559379, 1)]) (.cons p2 (.cons p61 (.cons p99559379 .nil))) (by decide +kernel)
private theorem row27551 : Covered 27551 27552 :=
  one (certified_pair (j:=27551) (d:=141) p12146243957 p12146244239 (by decide +kernel))
private theorem p610163 : Nat.Prime 610163 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (1063, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p25626847 : Nat.Prime 25626847 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (610163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p610163 .nil)))) (by decide +kernel)
private theorem p12147125479 : Nat.Prime 12147125479 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (79, 1), (25626847, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p25626847 .nil)))) (by decide +kernel)
private theorem p10267 : Nat.Prime 10267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p61603 : Nat.Prime 61603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (10267, 1)]) (.cons p2 (.cons p3 (.cons p10267 .nil))) (by decide +kernel)
private theorem p77866193 : Nat.Prime 77866193 :=
  certified_prime (a:=3) (f:=[(2, 4), (79, 1), (61603, 1)]) (.cons p2 (.cons p79 (.cons p61603 .nil))) (by decide +kernel)
private theorem p12147126109 : Nat.Prime 12147126109 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (77866193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p77866193 .nil)))) (by decide +kernel)
private theorem row27552 : Covered 27552 27553 :=
  one (certified_pair (j:=27552) (d:=315) p12147125479 p12147126109 (by decide +kernel))
private theorem p162973 : Nat.Prime 162973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p6074003711 : Nat.Prime 6074003711 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (3727, 1), (162973, 1)]) (.cons p2 (.cons p5 (.cons p3727 (.cons p162973 .nil)))) (by decide +kernel)
private theorem p12148007423 : Nat.Prime 12148007423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6074003711, 1)]) (.cons p2 (.cons p6074003711 .nil)) (by decide +kernel)
private theorem p5849 : Nat.Prime 5849 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (43, 1)]) (.cons p2 (.cons p17 (.cons p43 .nil))) (by decide +kernel)
private theorem p11699 : Nat.Prime 11699 :=
  certified_prime (a:=2) (f:=[(2, 1), (5849, 1)]) (.cons p2 (.cons p5849 .nil)) (by decide +kernel)
private theorem p12148007621 : Nat.Prime 12148007621 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (7417, 1), (11699, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p7417 (.cons p11699 .nil))))) (by decide +kernel)
private theorem row27553 : Covered 27553 27554 :=
  one (certified_pair (j:=27553) (d:=99) p12148007423 p12148007621 (by decide +kernel))
private theorem p1471879 : Nat.Prime 1471879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (97, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p281 .nil)))) (by decide +kernel)
private theorem p12148889267 : Nat.Prime 12148889267 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (4127, 1), (1471879, 1)]) (.cons p2 (.cons p4127 (.cons p1471879 .nil))) (by decide +kernel)
private theorem p759305581 : Nat.Prime 759305581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (83, 2), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p12148889297 : Nat.Prime 12148889297 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (759305581, 1)]) (.cons p2 (.cons p759305581 .nil)) (by decide +kernel)
private theorem row27554 : Covered 27554 27555 :=
  one (certified_pair (j:=27554) (d:=15) p12148889267 p12148889297 (by decide +kernel))
private theorem p23275423 : Nat.Prime 23275423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (163, 1), (7933, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p7933 .nil)))) (by decide +kernel)
private theorem p12149770807 : Nat.Prime 12149770807 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (29, 1), (23275423, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p23275423 .nil)))) (by decide +kernel)
private theorem p407437 : Nat.Prime 407437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (1787, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1787 .nil)))) (by decide +kernel)
private theorem p12149771341 : Nat.Prime 12149771341 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (71, 1), (407437, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p71 (.cons p407437 .nil)))))) (by decide +kernel)
private theorem row27555 : Covered 27555 27556 :=
  one (certified_pair (j:=27555) (d:=267) p12149770807 p12149771341 (by decide +kernel))
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p3877043 : Nat.Prime 3877043 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (41, 1), (3637, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p3637 .nil)))) (by decide +kernel)
private theorem p12150652763 : Nat.Prime 12150652763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (1567, 1), (3877043, 1)]) (.cons p2 (.cons p1567 (.cons p3877043 .nil))) (by decide +kernel)
private theorem p425443 : Nat.Prime 425443 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (43, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p43 (.cons p97 .nil))))) (by decide +kernel)
private theorem p12763291 : Nat.Prime 12763291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (425443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p425443 .nil)))) (by decide +kernel)
private theorem p12150653033 : Nat.Prime 12150653033 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 3), (7, 1), (17, 1), (12763291, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p12763291 .nil)))) (by decide +kernel)
private theorem row27556 : Covered 27556 27557 :=
  one (certified_pair (j:=27556) (d:=135) p12150652763 p12150653033 (by decide +kernel))
private theorem p112901 : Nat.Prime 112901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1129, 1)]) (.cons p2 (.cons p5 (.cons p1129 .nil))) (by decide +kernel)
private theorem p12151534631 : Nat.Prime 12151534631 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 1), (47, 1), (229, 1), (112901, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p229 (.cons p112901 .nil))))) (by decide +kernel)
private theorem p8123 : Nat.Prime 8123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p31 (.cons p131 .nil))) (by decide +kernel)
private theorem p259937 : Nat.Prime 259937 :=
  certified_prime (a:=3) (f:=[(2, 5), (8123, 1)]) (.cons p2 (.cons p8123 .nil)) (by decide +kernel)
private theorem p12151534877 : Nat.Prime 12151534877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (29, 1), (31, 1), (259937, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p31 (.cons p259937 .nil))))) (by decide +kernel)
private theorem row27557 : Covered 27557 27558 :=
  one (certified_pair (j:=27557) (d:=123) p12151534631 p12151534877 (by decide +kernel))
private theorem p52627 : Nat.Prime 52627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p179 .nil)))) (by decide +kernel)
private theorem p12152416333 : Nat.Prime 12152416333 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (2749, 1), (52627, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2749 (.cons p52627 .nil))))) (by decide +kernel)
private theorem p14281 : Nat.Prime 14281 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p12152416951 : Nat.Prime 12152416951 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 2), (5, 2), (31, 1), (61, 1), (14281, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p61 (.cons p14281 .nil)))))) (by decide +kernel)
private theorem row27558 : Covered 27558 27559 :=
  one (certified_pair (j:=27558) (d:=309) p12152416333 p12152416951 (by decide +kernel))
private theorem p16823 : Nat.Prime 16823 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (647, 1)]) (.cons p2 (.cons p13 (.cons p647 .nil))) (by decide +kernel)
private theorem p33647 : Nat.Prime 33647 :=
  certified_prime (a:=5) (f:=[(2, 1), (16823, 1)]) (.cons p2 (.cons p16823 .nil)) (by decide +kernel)
private theorem p7065871 : Nat.Prime 7065871 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (33647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p33647 .nil))))) (by decide +kernel)
private theorem p12153298121 : Nat.Prime 12153298121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (43, 1), (7065871, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p7065871 .nil)))) (by decide +kernel)
private theorem p4173523 : Nat.Prime 4173523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (97, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p97 (.cons p101 .nil))))) (by decide +kernel)
private theorem p467434577 : Nat.Prime 467434577 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (4173523, 1)]) (.cons p2 (.cons p7 (.cons p4173523 .nil))) (by decide +kernel)
private theorem p12153299003 : Nat.Prime 12153299003 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (13, 1), (467434577, 1)]) (.cons p2 (.cons p13 (.cons p467434577 .nil))) (by decide +kernel)
private theorem row27559 : Covered 27559 27560 :=
  one (certified_pair (j:=27559) (d:=441) p12153298121 p12153299003 (by decide +kernel))
private theorem p27583 : Nat.Prime 27583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p4597 .nil))) (by decide +kernel)
private theorem p1654981 : Nat.Prime 1654981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (27583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27583 .nil)))) (by decide +kernel)
private theorem p357475897 : Nat.Prime 357475897 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (1654981, 1)]) (.cons p2 (.cons p3 (.cons p1654981 .nil))) (by decide +kernel)
private theorem p12154180499 : Nat.Prime 12154180499 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (357475897, 1)]) (.cons p2 (.cons p17 (.cons p357475897 .nil))) (by decide +kernel)
private theorem p5711551 : Nat.Prime 5711551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (29, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p12154180529 : Nat.Prime 12154180529 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (7, 1), (19, 1), (5711551, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p5711551 .nil)))) (by decide +kernel)
private theorem row27560 : Covered 27560 27561 :=
  one (certified_pair (j:=27560) (d:=15) p12154180499 p12154180529 (by decide +kernel))
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p1353269 : Nat.Prime 1353269 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (2843, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p2843 .nil)))) (by decide +kernel)
private theorem p12155062159 : Nat.Prime 12155062159 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (499, 1), (1353269, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p1353269 .nil)))) (by decide +kernel)
private theorem p31567 : Nat.Prime 31567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5261, 1)]) (.cons p2 (.cons p3 (.cons p5261 .nil))) (by decide +kernel)
private theorem p144703129 : Nat.Prime 144703129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (191, 1), (31567, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p31567 .nil)))) (by decide +kernel)
private theorem p12155062837 : Nat.Prime 12155062837 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (144703129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p144703129 .nil)))) (by decide +kernel)
private theorem row27561 : Covered 27561 27562 :=
  one (certified_pair (j:=27561) (d:=339) p12155062159 p12155062837 (by decide +kernel))
private theorem p13781 : Nat.Prime 13781 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p12155944481 : Nat.Prime 12155944481 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 5), (5, 1), (37, 1), (149, 1), (13781, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p149 (.cons p13781 .nil))))) (by decide +kernel)
private theorem p129318559 : Nat.Prime 129318559 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (199, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p199 (.cons p277 .nil)))))) (by decide +kernel)
private theorem p12155944547 : Nat.Prime 12155944547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (47, 1), (129318559, 1)]) (.cons p2 (.cons p47 (.cons p129318559 .nil))) (by decide +kernel)
private theorem row27562 : Covered 27562 27563 :=
  one (certified_pair (j:=27562) (d:=33) p12155944481 p12155944547 (by decide +kernel))
private theorem p9631 : Nat.Prime 9631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p63113 : Nat.Prime 63113 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 3), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p12156826061 : Nat.Prime 12156826061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (9631, 1), (63113, 1)]) (.cons p2 (.cons p5 (.cons p9631 (.cons p63113 .nil)))) (by decide +kernel)
private theorem p1296037 : Nat.Prime 1296037 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 2), (7, 1), (37, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p139 .nil))))) (by decide +kernel)
private theorem p6078413531 : Nat.Prime 6078413531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (67, 1), (1296037, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p1296037 .nil))))) (by decide +kernel)
private theorem p12156827063 : Nat.Prime 12156827063 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6078413531, 1)]) (.cons p2 (.cons p6078413531 .nil)) (by decide +kernel)
private theorem row27563 : Covered 27563 27564 :=
  one (certified_pair (j:=27563) (d:=501) p12156826061 p12156827063 (by decide +kernel))
private theorem p100981 : Nat.Prime 100981 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p12157708477 : Nat.Prime 12157708477 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 1), (79, 1), (127, 1), (100981, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p127 (.cons p100981 .nil))))) (by decide +kernel)
private theorem p12157708807 : Nat.Prime 12157708807 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (827, 1), (857, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p827 (.cons p857 (.cons p953 .nil))))) (by decide +kernel)
private theorem row27564 : Covered 27564 27565 :=
  one (certified_pair (j:=27564) (d:=165) p12157708477 p12157708807 (by decide +kernel))
private theorem p12158590601 : Nat.Prime 12158590601 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (13, 1), (31, 1), (251, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 (.cons p251 (.cons p601 .nil)))))) (by decide +kernel)
private theorem p10303 : Nat.Prime 10303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 .nil)))) (by decide +kernel)
private theorem p12158590907 : Nat.Prime 12158590907 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (79, 1), (97, 1), (10303, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p79 (.cons p97 (.cons p10303 .nil)))))) (by decide +kernel)
private theorem row27565 : Covered 27565 27566 :=
  one (certified_pair (j:=27565) (d:=153) p12158590601 p12158590907 (by decide +kernel))
private theorem p264336361 : Nat.Prime 264336361 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (191, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p191 (.cons p607 .nil)))))) (by decide +kernel)
private theorem p12159472607 : Nat.Prime 12159472607 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (23, 1), (264336361, 1)]) (.cons p2 (.cons p23 (.cons p264336361 .nil))) (by decide +kernel)
private theorem p42220393 : Nat.Prime 42220393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1021, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p1021 (.cons p1723 .nil)))) (by decide +kernel)
private theorem p3039868297 : Nat.Prime 3039868297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (42220393, 1)]) (.cons p2 (.cons p3 (.cons p42220393 .nil))) (by decide +kernel)
private theorem p12159473189 : Nat.Prime 12159473189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3039868297, 1)]) (.cons p2 (.cons p3039868297 .nil)) (by decide +kernel)
private theorem row27566 : Covered 27566 27567 :=
  one (certified_pair (j:=27566) (d:=291) p12159472607 p12159473189 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p12160354729 : Nat.Prime 12160354729 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (17, 2), (389, 1), (4507, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p389 (.cons p4507 .nil))))) (by decide +kernel)
private theorem p37531961 : Nat.Prime 37531961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (919, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p919 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p225191767 : Nat.Prime 225191767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37531961, 1)]) (.cons p2 (.cons p3 (.cons p37531961 .nil))) (by decide +kernel)
private theorem p12160355419 : Nat.Prime 12160355419 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 3), (225191767, 1)]) (.cons p2 (.cons p3 (.cons p225191767 .nil))) (by decide +kernel)
private theorem row27567 : Covered 27567 27568 :=
  one (certified_pair (j:=27567) (d:=345) p12160354729 p12160355419 (by decide +kernel))
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p16267 : Nat.Prime 16267 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2711, 1)]) (.cons p2 (.cons p3 (.cons p2711 .nil))) (by decide +kernel)
private theorem p488011 : Nat.Prime 488011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (16267, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16267 .nil)))) (by decide +kernel)
private theorem p4880111 : Nat.Prime 4880111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (488011, 1)]) (.cons p2 (.cons p5 (.cons p488011 .nil))) (by decide +kernel)
private theorem p12161236613 : Nat.Prime 12161236613 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (89, 1), (4880111, 1)]) (.cons p2 (.cons p7 (.cons p89 (.cons p4880111 .nil)))) (by decide +kernel)
private theorem p8053 : Nat.Prime 8053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p15101 : Nat.Prime 15101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p30203 : Nat.Prime 30203 :=
  certified_prime (a:=2) (f:=[(2, 1), (15101, 1)]) (.cons p2 (.cons p15101 .nil)) (by decide +kernel)
private theorem p12161237951 : Nat.Prime 12161237951 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (5, 2), (8053, 1), (30203, 1)]) (.cons p2 (.cons p5 (.cons p8053 (.cons p30203 .nil)))) (by decide +kernel)
private theorem row27568 : Covered 27568 27569 :=
  one (certified_pair (j:=27568) (d:=669) p12161236613 p12161237951 (by decide +kernel))
private theorem p22391 : Nat.Prime 22391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2239, 1)]) (.cons p2 (.cons p5 (.cons p2239 .nil))) (by decide +kernel)
private theorem p12162119471 : Nat.Prime 12162119471 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (29, 1), (1873, 1), (22391, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1873 (.cons p22391 .nil))))) (by decide +kernel)
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p45827 : Nat.Prime 45827 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2083, 1)]) (.cons p2 (.cons p11 (.cons p2083 .nil))) (by decide +kernel)
private theorem p31345669 : Nat.Prime 31345669 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (45827, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p45827 .nil)))) (by decide +kernel)
private theorem p12162119573 : Nat.Prime 12162119573 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (97, 1), (31345669, 1)]) (.cons p2 (.cons p97 (.cons p31345669 .nil))) (by decide +kernel)
private theorem row27569 : Covered 27569 27570 :=
  one (certified_pair (j:=27569) (d:=51) p12162119471 p12162119573 (by decide +kernel))
private theorem p614293 : Nat.Prime 614293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (71, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p103 .nil))))) (by decide +kernel)
private theorem p337861151 : Nat.Prime 337861151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (614293, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p614293 .nil)))) (by decide +kernel)
private theorem p12163001437 : Nat.Prime 12163001437 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 2), (3, 2), (337861151, 1)]) (.cons p2 (.cons p3 (.cons p337861151 .nil))) (by decide +kernel)
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p12163002151 : Nat.Prime 12163002151 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (2131, 1), (2927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p2131 (.cons p2927 .nil)))))) (by decide +kernel)
private theorem row27570 : Covered 27570 27571 :=
  one (certified_pair (j:=27570) (d:=357) p12163001437 p12163002151 (by decide +kernel))
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p19991 : Nat.Prime 19991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1999, 1)]) (.cons p2 (.cons p5 (.cons p1999 .nil))) (by decide +kernel)
private theorem p12163883789 : Nat.Prime 12163883789 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (31, 1), (701, 1), (19991, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p701 (.cons p19991 .nil))))) (by decide +kernel)
private theorem p32191 : Nat.Prime 32191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p37 .nil))))) (by decide +kernel)
private theorem p188933 : Nat.Prime 188933 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (317, 1)]) (.cons p2 (.cons p149 (.cons p317 .nil))) (by decide +kernel)
private theorem p12163884407 : Nat.Prime 12163884407 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (32191, 1), (188933, 1)]) (.cons p2 (.cons p32191 (.cons p188933 .nil))) (by decide +kernel)
private theorem row27571 : Covered 27571 27572 :=
  one (certified_pair (j:=27571) (d:=309) p12163883789 p12163884407 (by decide +kernel))
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p234181 : Nat.Prime 234181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1301 .nil)))) (by decide +kernel)
private theorem p12164766227 : Nat.Prime 12164766227 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (1367, 1), (234181, 1)]) (.cons p2 (.cons p19 (.cons p1367 (.cons p234181 .nil)))) (by decide +kernel)
private theorem p11696891 : Nat.Prime 11696891 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (41, 1), (47, 1), (607, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p47 (.cons p607 .nil))))) (by decide +kernel)
private theorem p12164766641 : Nat.Prime 12164766641 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (11696891, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p11696891 .nil)))) (by decide +kernel)
private theorem row27572 : Covered 27572 27573 :=
  one (certified_pair (j:=27572) (d:=207) p12164766227 p12164766641 (by decide +kernel))
private theorem p9187 : Nat.Prime 9187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p4446509 : Nat.Prime 4446509 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (9187, 1)]) (.cons p2 (.cons p11 (.cons p9187 .nil))) (by decide +kernel)
private theorem p168967343 : Nat.Prime 168967343 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (4446509, 1)]) (.cons p2 (.cons p19 (.cons p4446509 .nil))) (by decide +kernel)
private theorem p12165648697 : Nat.Prime 12165648697 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (168967343, 1)]) (.cons p2 (.cons p3 (.cons p168967343 .nil))) (by decide +kernel)
private theorem p20809 : Nat.Prime 20809 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p12165648907 : Nat.Prime 12165648907 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (139, 1), (701, 1), (20809, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p701 (.cons p20809 .nil))))) (by decide +kernel)
private theorem row27573 : Covered 27573 27574 :=
  one (certified_pair (j:=27573) (d:=105) p12165648697 p12165648907 (by decide +kernel))
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p9629 : Nat.Prime 9629 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (83, 1)]) (.cons p2 (.cons p29 (.cons p83 .nil))) (by decide +kernel)
private theorem p12166530371 : Nat.Prime 12166530371 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (4357, 1), (9629, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p4357 (.cons p9629 .nil))))) (by decide +kernel)
private theorem p9791 : Nat.Prime 9791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p31683677 : Nat.Prime 31683677 :=
  certified_prime (a:=2) (f:=[(2, 2), (809, 1), (9791, 1)]) (.cons p2 (.cons p809 (.cons p9791 .nil))) (by decide +kernel)
private theorem p190102063 : Nat.Prime 190102063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31683677, 1)]) (.cons p2 (.cons p3 (.cons p31683677 .nil))) (by decide +kernel)
private theorem p12166532033 : Nat.Prime 12166532033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 6), (190102063, 1)]) (.cons p2 (.cons p190102063 .nil)) (by decide +kernel)
private theorem row27574 : Covered 27574 27575 :=
  one (certified_pair (j:=27574) (d:=831) p12166530371 p12166532033 (by decide +kernel))
private theorem p59879 : Nat.Prime 59879 :=
  certified_prime (a:=14) (f:=[(2, 1), (7, 2), (13, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p1520926601 : Nat.Prime 1520926601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (127, 1), (59879, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p59879 .nil)))) (by decide +kernel)
private theorem p12167412809 : Nat.Prime 12167412809 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1520926601, 1)]) (.cons p2 (.cons p1520926601 .nil)) (by decide +kernel)
private theorem p54251 : Nat.Prime 54251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p68356261 : Nat.Prime 68356261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (54251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p54251 .nil))))) (by decide +kernel)
private theorem p12167414459 : Nat.Prime 12167414459 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (89, 1), (68356261, 1)]) (.cons p2 (.cons p89 (.cons p68356261 .nil))) (by decide +kernel)
private theorem row27575 : Covered 27575 27576 :=
  one (certified_pair (j:=27575) (d:=825) p12167412809 p12167414459 (by decide +kernel))
private theorem p1532917 : Nat.Prime 1532917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p79 .nil))))) (by decide +kernel)
private theorem p12168295147 : Nat.Prime 12168295147 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 4), (7, 2), (1532917, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1532917 .nil)))) (by decide +kernel)
private theorem p819083 : Nat.Prime 819083 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (1201, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p12168297049 : Nat.Prime 12168297049 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (619, 1), (819083, 1)]) (.cons p2 (.cons p3 (.cons p619 (.cons p819083 .nil)))) (by decide +kernel)
private theorem row27576 : Covered 27576 27577 :=
  one (certified_pair (j:=27576) (d:=951) p12168295147 p12168297049 (by decide +kernel))
private theorem p823243 : Nat.Prime 823243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p1153 .nil))))) (by decide +kernel)
private theorem p12169178027 : Nat.Prime 12169178027 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (389, 1), (823243, 1)]) (.cons p2 (.cons p19 (.cons p389 (.cons p823243 .nil)))) (by decide +kernel)
private theorem p304229479 : Nat.Prime 304229479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (271, 1), (26729, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p271 (.cons p26729 .nil))))) (by decide +kernel)
private theorem p12169179161 : Nat.Prime 12169179161 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (304229479, 1)]) (.cons p2 (.cons p5 (.cons p304229479 .nil))) (by decide +kernel)
private theorem row27577 : Covered 27577 27578 :=
  one (certified_pair (j:=27577) (d:=567) p12169178027 p12169179161 (by decide +kernel))
private theorem p10273 : Nat.Prime 10273 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p1602589 : Nat.Prime 1602589 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (10273, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p10273 .nil)))) (by decide +kernel)
private theorem p12170060867 : Nat.Prime 12170060867 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3797, 1), (1602589, 1)]) (.cons p2 (.cons p3797 (.cons p1602589 .nil))) (by decide +kernel)
private theorem p81929 : Nat.Prime 81929 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p12170061377 : Nat.Prime 12170061377 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 6), (11, 1), (211, 1), (81929, 1)]) (.cons p2 (.cons p11 (.cons p211 (.cons p81929 .nil)))) (by decide +kernel)
private theorem row27578 : Covered 27578 27579 :=
  one (certified_pair (j:=27578) (d:=255) p12170060867 p12170061377 (by decide +kernel))
private theorem p12170943541 : Nat.Prime 12170943541 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (37, 1), (71, 1), (3677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p71 (.cons p3677 .nil))))))) (by decide +kernel)
private theorem p3359 : Nat.Prime 3359 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p23 (.cons p73 .nil))) (by decide +kernel)
private theorem p510569 : Nat.Prime 510569 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (3359, 1)]) (.cons p2 (.cons p19 (.cons p3359 .nil))) (by decide +kernel)
private theorem p12170943823 : Nat.Prime 12170943823 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (137, 1), (510569, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p137 (.cons p510569 .nil))))) (by decide +kernel)
private theorem row27579 : Covered 27579 27580 :=
  one (certified_pair (j:=27579) (d:=141) p12170943541 p12170943823 (by decide +kernel))
private theorem p12171826001 : Nat.Prime 12171826001 :=
  certified_prime_with_fuel (fuel:=34) (a:=15) (f:=[(2, 4), (5, 3), (743, 1), (8191, 1)]) (.cons p2 (.cons p5 (.cons p743 (.cons p8191 .nil)))) (by decide +kernel)
private theorem p495757 : Nat.Prime 495757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p293 .nil)))) (by decide +kernel)
private theorem p17847253 : Nat.Prime 17847253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (495757, 1)]) (.cons p2 (.cons p3 (.cons p495757 .nil))) (by decide +kernel)
private theorem p12171826547 : Nat.Prime 12171826547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (31, 1), (17847253, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p17847253 .nil)))) (by decide +kernel)
private theorem row27580 : Covered 27580 27581 :=
  one (certified_pair (j:=27580) (d:=273) p12171826001 p12171826547 (by decide +kernel))
private theorem p75079 : Nat.Prime 75079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (43, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p97 .nil)))) (by decide +kernel)
private theorem p103158547 : Nat.Prime 103158547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (229, 1), (75079, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p75079 .nil)))) (by decide +kernel)
private theorem p12172708547 : Nat.Prime 12172708547 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (59, 1), (103158547, 1)]) (.cons p2 (.cons p59 (.cons p103158547 .nil))) (by decide +kernel)
private theorem p9931 : Nat.Prime 9931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p3396403 : Nat.Prime 3396403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (9931, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p9931 .nil)))) (by decide +kernel)
private theorem p13585613 : Nat.Prime 13585613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3396403, 1)]) (.cons p2 (.cons p3396403 .nil)) (by decide +kernel)
private theorem p12172709249 : Nat.Prime 12172709249 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (7, 1), (13585613, 1)]) (.cons p2 (.cons p7 (.cons p13585613 .nil))) (by decide +kernel)
private theorem row27581 : Covered 27581 27582 :=
  one (certified_pair (j:=27581) (d:=351) p12172708547 p12172709249 (by decide +kernel))
private theorem p6323 : Nat.Prime 6323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (109, 1)]) (.cons p2 (.cons p29 (.cons p109 .nil))) (by decide +kernel)
private theorem p265567 : Nat.Prime 265567 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (6323, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6323 .nil)))) (by decide +kernel)
private theorem p12173591281 : Nat.Prime 12173591281 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (191, 1), (265567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p265567 .nil))))) (by decide +kernel)
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p10247131 : Nat.Prime 10247131 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (41, 1), (2777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p2777 .nil))))) (by decide +kernel)
private theorem p61482787 : Nat.Prime 61482787 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (10247131, 1)]) (.cons p2 (.cons p3 (.cons p10247131 .nil))) (by decide +kernel)
private theorem p12173591827 : Nat.Prime 12173591827 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (61482787, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61482787 .nil)))) (by decide +kernel)
private theorem row27582 : Covered 27582 27583 :=
  one (certified_pair (j:=27582) (d:=273) p12173591281 p12173591827 (by decide +kernel))
private theorem p608723701 : Nat.Prime 608723701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (13, 1), (127, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p127 (.cons p1229 .nil)))))) (by decide +kernel)
private theorem p6087237011 : Nat.Prime 6087237011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (608723701, 1)]) (.cons p2 (.cons p5 (.cons p608723701 .nil))) (by decide +kernel)
private theorem p12174474023 : Nat.Prime 12174474023 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6087237011, 1)]) (.cons p2 (.cons p6087237011 .nil)) (by decide +kernel)
private theorem p561553 : Nat.Prime 561553 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11699, 1)]) (.cons p2 (.cons p3 (.cons p11699 .nil))) (by decide +kernel)
private theorem p2246213 : Nat.Prime 2246213 :=
  certified_prime (a:=2) (f:=[(2, 2), (561553, 1)]) (.cons p2 (.cons p561553 .nil)) (by decide +kernel)
private theorem p12174474461 : Nat.Prime 12174474461 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 1), (271, 1), (2246213, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p2246213 .nil)))) (by decide +kernel)
private theorem row27583 : Covered 27583 27584 :=
  one (certified_pair (j:=27583) (d:=219) p12174474023 p12174474461 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p4450057 : Nat.Prime 4450057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (17, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p839 .nil))))) (by decide +kernel)
private theorem p3043838989 : Nat.Prime 3043838989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (4450057, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4450057 .nil)))) (by decide +kernel)
private theorem p12175355957 : Nat.Prime 12175355957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3043838989, 1)]) (.cons p2 (.cons p3043838989 .nil)) (by decide +kernel)
private theorem p12203 : Nat.Prime 12203 :=
  certified_prime (a:=2) (f:=[(2, 1), (6101, 1)]) (.cons p2 (.cons p6101 .nil)) (by decide +kernel)
private theorem p146437 : Nat.Prime 146437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (12203, 1)]) (.cons p2 (.cons p3 (.cons p12203 .nil))) (by decide +kernel)
private theorem p320404157 : Nat.Prime 320404157 :=
  certified_prime (a:=2) (f:=[(2, 2), (547, 1), (146437, 1)]) (.cons p2 (.cons p547 (.cons p146437 .nil))) (by decide +kernel)
private theorem p12175357967 : Nat.Prime 12175357967 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (19, 1), (320404157, 1)]) (.cons p2 (.cons p19 (.cons p320404157 .nil))) (by decide +kernel)
private theorem row27584 : Covered 27584 27585 :=
  one (certified_pair (j:=27584) (d:=1005) p12175355957 p12175357967 (by decide +kernel))
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p12176239549 : Nat.Prime 12176239549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (151, 1), (257, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p151 (.cons p257 (.cons p2377 .nil)))))) (by decide +kernel)
private theorem p12176239879 : Nat.Prime 12176239879 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (211, 1), (379, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p211 (.cons p379 (.cons p769 .nil)))))) (by decide +kernel)
private theorem row27585 : Covered 27585 27586 :=
  one (certified_pair (j:=27585) (d:=165) p12176239549 p12176239879 (by decide +kernel))
private theorem p599681 : Nat.Prime 599681 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (937, 1)]) (.cons p2 (.cons p5 (.cons p937 .nil))) (by decide +kernel)
private theorem p12177122387 : Nat.Prime 12177122387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (71, 1), (599681, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p71 (.cons p599681 .nil))))) (by decide +kernel)
private theorem p8707 : Nat.Prime 8707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p12487 : Nat.Prime 12487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p2081 .nil))) (by decide +kernel)
private theorem p12177122609 : Nat.Prime 12177122609 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (8707, 1), (12487, 1)]) (.cons p2 (.cons p7 (.cons p8707 (.cons p12487 .nil)))) (by decide +kernel)
private theorem row27586 : Covered 27586 27587 :=
  one (certified_pair (j:=27586) (d:=111) p12177122387 p12177122609 (by decide +kernel))
private theorem p11087 : Nat.Prime 11087 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p23 (.cons p241 .nil))) (by decide +kernel)
private theorem p12178005149 : Nat.Prime 12178005149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (557, 1), (11087, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p557 (.cons p11087 .nil))))) (by decide +kernel)
private theorem p11489 : Nat.Prime 11489 :=
  certified_prime (a:=3) (f:=[(2, 5), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p367649 : Nat.Prime 367649 :=
  certified_prime (a:=3) (f:=[(2, 5), (11489, 1)]) (.cons p2 (.cons p11489 .nil)) (by decide +kernel)
private theorem p6089002739 : Nat.Prime 6089002739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (13, 2), (367649, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p367649 .nil)))) (by decide +kernel)
private theorem p12178005479 : Nat.Prime 12178005479 :=
  certified_prime_with_fuel (fuel:=34) (a:=23) (f:=[(2, 1), (6089002739, 1)]) (.cons p2 (.cons p6089002739 .nil)) (by decide +kernel)
private theorem row27587 : Covered 27587 27588 :=
  one (certified_pair (j:=27587) (d:=165) p12178005149 p12178005479 (by decide +kernel))
private theorem p12178887337 : Nat.Prime 12178887337 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (1367, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1367 (.cons p1607 .nil)))))) (by decide +kernel)
private theorem p184528621 : Nat.Prime 184528621 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (37, 1), (103, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p103 (.cons p269 .nil)))))) (by decide +kernel)
private theorem p12178888987 : Nat.Prime 12178888987 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (184528621, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p184528621 .nil)))) (by decide +kernel)
private theorem row27588 : Covered 27588 27589 :=
  one (certified_pair (j:=27588) (d:=825) p12178887337 p12178888987 (by decide +kernel))
private theorem p33460909 : Nat.Prime 33460909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (191, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p191 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p12179770877 : Nat.Prime 12179770877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (33460909, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p33460909 .nil)))) (by decide +kernel)
private theorem p32491 : Nat.Prime 32491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p187433 : Nat.Prime 187433 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (3347, 1)]) (.cons p2 (.cons p7 (.cons p3347 .nil))) (by decide +kernel)
private theorem p12179771207 : Nat.Prime 12179771207 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (32491, 1), (187433, 1)]) (.cons p2 (.cons p32491 (.cons p187433 .nil))) (by decide +kernel)
private theorem row27589 : Covered 27589 27590 :=
  one (certified_pair (j:=27589) (d:=165) p12179770877 p12179771207 (by decide +kernel))
private theorem p66926669 : Nat.Prime 66926669 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (211, 1), (443, 1)]) (.cons p2 (.cons p179 (.cons p211 (.cons p443 .nil)))) (by decide +kernel)
private theorem p12180653759 : Nat.Prime 12180653759 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 1), (7, 1), (13, 1), (66926669, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p66926669 .nil)))) (by decide +kernel)
private theorem p267401 : Nat.Prime 267401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p191 .nil)))) (by decide +kernel)
private theorem p3208813 : Nat.Prime 3208813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (267401, 1)]) (.cons p2 (.cons p3 (.cons p267401 .nil))) (by decide +kernel)
private theorem p12180654149 : Nat.Prime 12180654149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (73, 1), (3208813, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p3208813 .nil)))) (by decide +kernel)
private theorem row27590 : Covered 27590 27591 :=
  one (certified_pair (j:=27590) (d:=195) p12180653759 p12180654149 (by decide +kernel))
private theorem p174241 : Nat.Prime 174241 :=
  certified_prime (a:=26) (f:=[(2, 5), (3, 2), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p12181536793 : Nat.Prime 12181536793 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (3, 2), (971, 1), (174241, 1)]) (.cons p2 (.cons p3 (.cons p971 (.cons p174241 .nil)))) (by decide +kernel)
private theorem p128987 : Nat.Prime 128987 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (13, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2579741 : Nat.Prime 2579741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (128987, 1)]) (.cons p2 (.cons p5 (.cons p128987 .nil))) (by decide +kernel)
private theorem p12181537003 : Nat.Prime 12181537003 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (787, 1), (2579741, 1)]) (.cons p2 (.cons p3 (.cons p787 (.cons p2579741 .nil)))) (by decide +kernel)
private theorem row27591 : Covered 27591 27592 :=
  one (certified_pair (j:=27591) (d:=105) p12181536793 p12181537003 (by decide +kernel))
private theorem p4369591 : Nat.Prime 4369591 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (47, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p1033 .nil))))) (by decide +kernel)
private theorem p12182419709 : Nat.Prime 12182419709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (17, 1), (41, 1), (4369591, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p4369591 .nil)))) (by decide +kernel)
private theorem p9323 : Nat.Prime 9323 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p59 (.cons p79 .nil))) (by decide +kernel)
private theorem p12182420039 : Nat.Prime 12182420039 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (19, 1), (137, 1), (251, 1), (9323, 1)]) (.cons p2 (.cons p19 (.cons p137 (.cons p251 (.cons p9323 .nil))))) (by decide +kernel)
private theorem row27592 : Covered 27592 27593 :=
  one (certified_pair (j:=27592) (d:=165) p12182419709 p12182420039 (by decide +kernel))
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p38237 : Nat.Prime 38237 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (79, 1)]) (.cons p2 (.cons p11 (.cons p79 .nil))) (by decide +kernel)
private theorem p12183302363 : Nat.Prime 12183302363 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (2069, 1), (38237, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2069 (.cons p38237 .nil))))) (by decide +kernel)
private theorem p8849 : Nat.Prime 8849 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p60916517 : Nat.Prime 60916517 :=
  certified_prime (a:=2) (f:=[(2, 2), (1721, 1), (8849, 1)]) (.cons p2 (.cons p1721 (.cons p8849 .nil))) (by decide +kernel)
private theorem p12183303401 : Nat.Prime 12183303401 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 2), (60916517, 1)]) (.cons p2 (.cons p5 (.cons p60916517 .nil))) (by decide +kernel)
private theorem row27593 : Covered 27593 27594 :=
  one (certified_pair (j:=27593) (d:=519) p12183302363 p12183303401 (by decide +kernel))
private theorem p13729 : Nat.Prime 13729 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p12184185463 : Nat.Prime 12184185463 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 1), (23, 1), (59, 1), (109, 1), (13729, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p59 (.cons p109 (.cons p13729 .nil)))))) (by decide +kernel)
private theorem p31513 : Nat.Prime 31513 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p203069773 : Nat.Prime 203069773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (179, 1), (31513, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p31513 .nil)))) (by decide +kernel)
private theorem p12184186381 : Nat.Prime 12184186381 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (203069773, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p203069773 .nil)))) (by decide +kernel)
private theorem row27594 : Covered 27594 27595 :=
  one (certified_pair (j:=27594) (d:=459) p12184185463 p12184186381 (by decide +kernel))
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p6899 : Nat.Prime 6899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3449, 1)]) (.cons p2 (.cons p3449 .nil)) (by decide +kernel)
private theorem p13799 : Nat.Prime 13799 :=
  certified_prime (a:=7) (f:=[(2, 1), (6899, 1)]) (.cons p2 (.cons p6899 .nil)) (by decide +kernel)
private theorem p761566811 : Nat.Prime 761566811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5519, 1), (13799, 1)]) (.cons p2 (.cons p5 (.cons p5519 (.cons p13799 .nil)))) (by decide +kernel)
private theorem p6092534489 : Nat.Prime 6092534489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (761566811, 1)]) (.cons p2 (.cons p761566811 .nil)) (by decide +kernel)
private theorem p12185068979 : Nat.Prime 12185068979 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6092534489, 1)]) (.cons p2 (.cons p6092534489 .nil)) (by decide +kernel)
private theorem p108795259 : Nat.Prime 108795259 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (11, 1), (13, 1), (73, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p73 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p12185069009 : Nat.Prime 12185069009 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (7, 1), (108795259, 1)]) (.cons p2 (.cons p7 (.cons p108795259 .nil))) (by decide +kernel)
private theorem row27595 : Covered 27595 27596 :=
  one (certified_pair (j:=27595) (d:=15) p12185068979 p12185069009 (by decide +kernel))
private theorem p55201 : Nat.Prime 55201 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12185951957 : Nat.Prime 12185951957 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (229, 1), (241, 1), (55201, 1)]) (.cons p2 (.cons p229 (.cons p241 (.cons p55201 .nil)))) (by decide +kernel)
private theorem p29231 : Nat.Prime 29231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p79 .nil)))) (by decide +kernel)
private theorem p760007 : Nat.Prime 760007 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (29231, 1)]) (.cons p2 (.cons p13 (.cons p29231 .nil))) (by decide +kernel)
private theorem p12185952239 : Nat.Prime 12185952239 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (8017, 1), (760007, 1)]) (.cons p2 (.cons p8017 (.cons p760007 .nil))) (by decide +kernel)
private theorem row27596 : Covered 27596 27597 :=
  one (certified_pair (j:=27596) (d:=141) p12185951957 p12185952239 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p12186835189 : Nat.Prime 12186835189 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (37, 1), (1009, 1), (2473, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p1009 (.cons p2473 .nil)))))) (by decide +kernel)
private theorem p9199 : Nat.Prime 9199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p169261601 : Nat.Prime 169261601 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (23, 1), (9199, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p9199 .nil)))) (by decide +kernel)
private theorem p2031139213 : Nat.Prime 2031139213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (169261601, 1)]) (.cons p2 (.cons p3 (.cons p169261601 .nil))) (by decide +kernel)
private theorem p12186835279 : Nat.Prime 12186835279 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 1), (2031139213, 1)]) (.cons p2 (.cons p3 (.cons p2031139213 .nil))) (by decide +kernel)
private theorem row27597 : Covered 27597 27598 :=
  one (certified_pair (j:=27597) (d:=45) p12186835189 p12186835279 (by decide +kernel))
private theorem p12109 : Nat.Prime 12109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1009, 1)]) (.cons p2 (.cons p3 (.cons p1009 .nil))) (by decide +kernel)
private theorem p48437 : Nat.Prime 48437 :=
  certified_prime (a:=2) (f:=[(2, 2), (12109, 1)]) (.cons p2 (.cons p12109 .nil)) (by decide +kernel)
private theorem p52990079 : Nat.Prime 52990079 :=
  certified_prime (a:=7) (f:=[(2, 1), (547, 1), (48437, 1)]) (.cons p2 (.cons p547 (.cons p48437 .nil))) (by decide +kernel)
private theorem p12187718171 : Nat.Prime 12187718171 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (52990079, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p52990079 .nil)))) (by decide +kernel)
private theorem p1933331 : Nat.Prime 1933331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (71, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p389 .nil))))) (by decide +kernel)
private theorem p1523464829 : Nat.Prime 1523464829 :=
  certified_prime (a:=2) (f:=[(2, 2), (197, 1), (1933331, 1)]) (.cons p2 (.cons p197 (.cons p1933331 .nil))) (by decide +kernel)
private theorem p12187718633 : Nat.Prime 12187718633 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1523464829, 1)]) (.cons p2 (.cons p1523464829 .nil)) (by decide +kernel)
private theorem row27598 : Covered 27598 27599 :=
  one (certified_pair (j:=27598) (d:=231) p12187718171 p12187718633 (by decide +kernel))
private theorem p1218860143 : Nat.Prime 1218860143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (37, 1), (139, 1), (39499, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p139 (.cons p39499 .nil))))) (by decide +kernel)
private theorem p12188601431 : Nat.Prime 12188601431 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (1218860143, 1)]) (.cons p2 (.cons p5 (.cons p1218860143 .nil))) (by decide +kernel)
private theorem p72551201 : Nat.Prime 72551201 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 2), (23, 1), (3943, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p3943 .nil)))) (by decide +kernel)
private theorem p3047150443 : Nat.Prime 3047150443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (72551201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p72551201 .nil)))) (by decide +kernel)
private theorem p12188601773 : Nat.Prime 12188601773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3047150443, 1)]) (.cons p2 (.cons p3047150443 .nil)) (by decide +kernel)
private theorem row27599 : Covered 27599 27600 :=
  one (certified_pair (j:=27599) (d:=171) p12188601431 p12188601773 (by decide +kernel))
private theorem p119504753 : Nat.Prime 119504753 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (479, 1), (503, 1)]) (.cons p2 (.cons p31 (.cons p479 (.cons p503 .nil)))) (by decide +kernel)
private theorem p12189484807 : Nat.Prime 12189484807 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (119504753, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p119504753 .nil)))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p12189484861 : Nat.Prime 12189484861 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (3631, 1), (7993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3631 (.cons p7993 .nil)))))) (by decide +kernel)
private theorem row27600 : Covered 27600 27601 :=
  one (certified_pair (j:=27600) (d:=27) p12189484807 p12189484861 (by decide +kernel))
private theorem p1165873 : Nat.Prime 1165873 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (107, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p227 .nil)))) (by decide +kernel)
private theorem p12190368089 : Nat.Prime 12190368089 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (1307, 1), (1165873, 1)]) (.cons p2 (.cons p1307 (.cons p1165873 .nil))) (by decide +kernel)
private theorem p4488353 : Nat.Prime 4488353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (41, 1), (311, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p311 .nil)))) (by decide +kernel)
private theorem p8976707 : Nat.Prime 8976707 :=
  certified_prime (a:=2) (f:=[(2, 1), (4488353, 1)]) (.cons p2 (.cons p4488353 .nil)) (by decide +kernel)
private theorem p12190368107 : Nat.Prime 12190368107 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (7, 1), (97, 1), (8976707, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p8976707 .nil)))) (by decide +kernel)
private theorem row27601 : Covered 27601 27602 :=
  one (certified_pair (j:=27601) (d:=9) p12190368089 p12190368107 (by decide +kernel))
private theorem p101593759 : Nat.Prime 101593759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 2), (31, 1), (71, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p71 (.cons p157 .nil)))))) (by decide +kernel)
private theorem p1219125109 : Nat.Prime 1219125109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101593759, 1)]) (.cons p2 (.cons p3 (.cons p101593759 .nil))) (by decide +kernel)
private theorem p12191251091 : Nat.Prime 12191251091 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1219125109, 1)]) (.cons p2 (.cons p5 (.cons p1219125109 .nil))) (by decide +kernel)
private theorem p4508599 : Nat.Prime 4508599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (37, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p883 .nil))))) (by decide +kernel)
private theorem p12191251697 : Nat.Prime 12191251697 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (13, 2), (4508599, 1)]) (.cons p2 (.cons p13 (.cons p4508599 .nil))) (by decide +kernel)
private theorem row27602 : Covered 27602 27603 :=
  one (certified_pair (j:=27602) (d:=303) p12191251091 p12191251697 (by decide +kernel))
private theorem p31663 : Nat.Prime 31663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1759, 1)]) (.cons p2 (.cons p3 (.cons p1759 .nil))) (by decide +kernel)
private theorem p126653 : Nat.Prime 126653 :=
  certified_prime (a:=2) (f:=[(2, 2), (31663, 1)]) (.cons p2 (.cons p31663 .nil)) (by decide +kernel)
private theorem p1773143 : Nat.Prime 1773143 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (126653, 1)]) (.cons p2 (.cons p7 (.cons p126653 .nil))) (by decide +kernel)
private theorem p3546287 : Nat.Prime 3546287 :=
  certified_prime (a:=5) (f:=[(2, 1), (1773143, 1)]) (.cons p2 (.cons p1773143 .nil)) (by decide +kernel)
private theorem p12192134707 : Nat.Prime 12192134707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (191, 1), (3546287, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p3546287 .nil)))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p28933 : Nat.Prime 28933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p2411 .nil))) (by decide +kernel)
private theorem p12192134737 : Nat.Prime 12192134737 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 4), (3, 1), (8779, 1), (28933, 1)]) (.cons p2 (.cons p3 (.cons p8779 (.cons p28933 .nil)))) (by decide +kernel)
private theorem row27603 : Covered 27603 27604 :=
  one (certified_pair (j:=27603) (d:=15) p12192134707 p12192134737 (by decide +kernel))
private theorem p4211 : Nat.Prime 4211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p421 .nil))) (by decide +kernel)
private theorem p265065607 : Nat.Prime 265065607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (269, 1), (4211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p269 (.cons p4211 .nil))))) (by decide +kernel)
private theorem p12193017923 : Nat.Prime 12193017923 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (265065607, 1)]) (.cons p2 (.cons p23 (.cons p265065607 .nil))) (by decide +kernel)
private theorem p31181 : Nat.Prime 31181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p1559 .nil))) (by decide +kernel)
private theorem p12193018241 : Nat.Prime 12193018241 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 7), (5, 1), (13, 1), (47, 1), (31181, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p47 (.cons p31181 .nil))))) (by decide +kernel)
private theorem row27604 : Covered 27604 27605 :=
  one (certified_pair (j:=27604) (d:=159) p12193017923 p12193018241 (by decide +kernel))
private theorem p11311 : Nat.Prime 11311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p1221589 : Nat.Prime 1221589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (11311, 1)]) (.cons p2 (.cons p3 (.cons p11311 .nil))) (by decide +kernel)
private theorem p12193901399 : Nat.Prime 12193901399 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (31, 1), (1221589, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p31 (.cons p1221589 .nil))))) (by decide +kernel)
private theorem p160446073 : Nat.Prime 160446073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1), (107, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p107 (.cons p1453 .nil))))) (by decide +kernel)
private theorem p12193901549 : Nat.Prime 12193901549 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (160446073, 1)]) (.cons p2 (.cons p19 (.cons p160446073 .nil))) (by decide +kernel)
private theorem row27605 : Covered 27605 27606 :=
  one (certified_pair (j:=27605) (d:=75) p12193901399 p12193901549 (by decide +kernel))
private theorem p8291 : Nat.Prime 8291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p829 .nil))) (by decide +kernel)
private theorem p12194784187 : Nat.Prime 12194784187 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (109, 1), (173, 1), (8291, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 (.cons p173 (.cons p8291 .nil)))))) (by decide +kernel)
private theorem p65699 : Nat.Prime 65699 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (307, 1)]) (.cons p2 (.cons p107 (.cons p307 .nil))) (by decide +kernel)
private theorem p508116067 : Nat.Prime 508116067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1289, 1), (65699, 1)]) (.cons p2 (.cons p3 (.cons p1289 (.cons p65699 .nil)))) (by decide +kernel)
private theorem p12194785609 : Nat.Prime 12194785609 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (508116067, 1)]) (.cons p2 (.cons p3 (.cons p508116067 .nil))) (by decide +kernel)
private theorem row27606 : Covered 27606 27607 :=
  one (certified_pair (j:=27606) (d:=711) p12194784187 p12194785609 (by decide +kernel))
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p63391 : Nat.Prime 63391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2113 .nil)))) (by decide +kernel)
private theorem p12195667709 : Nat.Prime 12195667709 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (6871, 1), (63391, 1)]) (.cons p2 (.cons p7 (.cons p6871 (.cons p63391 .nil)))) (by decide +kernel)
private theorem p30097 : Nat.Prime 30097 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3551447 : Nat.Prime 3551447 :=
  certified_prime (a:=7) (f:=[(2, 1), (59, 1), (30097, 1)]) (.cons p2 (.cons p59 (.cons p30097 .nil))) (by decide +kernel)
private theorem p12195668999 : Nat.Prime 12195668999 :=
  certified_prime_with_fuel (fuel:=34) (a:=26) (f:=[(2, 1), (17, 1), (101, 1), (3551447, 1)]) (.cons p2 (.cons p17 (.cons p101 (.cons p3551447 .nil)))) (by decide +kernel)
private theorem row27607 : Covered 27607 27608 :=
  one (certified_pair (j:=27607) (d:=645) p12195667709 p12195668999 (by decide +kernel))
private theorem p18880111 : Nat.Prime 18880111 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (61, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p61 (.cons p181 .nil)))))) (by decide +kernel)
private theorem p12196551707 : Nat.Prime 12196551707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (18880111, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p18880111 .nil)))) (by decide +kernel)
private theorem p7778413 : Nat.Prime 7778413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (433, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p499 .nil)))) (by decide +kernel)
private theorem p31113653 : Nat.Prime 31113653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7778413, 1)]) (.cons p2 (.cons p7778413 .nil)) (by decide +kernel)
private theorem p12196551977 : Nat.Prime 12196551977 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (7, 2), (31113653, 1)]) (.cons p2 (.cons p7 (.cons p31113653 .nil))) (by decide +kernel)
private theorem row27608 : Covered 27608 27609 :=
  one (certified_pair (j:=27608) (d:=135) p12196551707 p12196551977 (by decide +kernel))
private theorem p135527059 : Nat.Prime 135527059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41, 1), (409, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p409 (.cons p449 .nil))))) (by decide +kernel)
private theorem p12197435311 : Nat.Prime 12197435311 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (135527059, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p135527059 .nil)))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p250543 : Nat.Prime 250543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (31, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p449 .nil)))) (by decide +kernel)
private theorem p12197435413 : Nat.Prime 12197435413 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (4057, 1), (250543, 1)]) (.cons p2 (.cons p3 (.cons p4057 (.cons p250543 .nil)))) (by decide +kernel)
private theorem row27609 : Covered 27609 27610 :=
  one (certified_pair (j:=27609) (d:=51) p12197435311 p12197435413 (by decide +kernel))
private theorem p60149 : Nat.Prime 60149 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1367, 1)]) (.cons p2 (.cons p11 (.cons p1367 .nil))) (by decide +kernel)
private theorem p120299 : Nat.Prime 120299 :=
  certified_prime (a:=2) (f:=[(2, 1), (60149, 1)]) (.cons p2 (.cons p60149 .nil)) (by decide +kernel)
private theorem p121983187 : Nat.Prime 121983187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 2), (120299, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p120299 .nil)))) (by decide +kernel)
private theorem p12198318701 : Nat.Prime 12198318701 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 2), (5, 2), (121983187, 1)]) (.cons p2 (.cons p5 (.cons p121983187 .nil))) (by decide +kernel)
private theorem p411577 : Nat.Prime 411577 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (1559, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1559 .nil)))) (by decide +kernel)
private theorem p12198319127 : Nat.Prime 12198319127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (73, 1), (411577, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p73 (.cons p411577 .nil))))) (by decide +kernel)
private theorem row27610 : Covered 27610 27611 :=
  one (certified_pair (j:=27610) (d:=213) p12198318701 p12198319127 (by decide +kernel))
private theorem p12297583 : Nat.Prime 12297583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 1), (67, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p103 .nil))))) (by decide +kernel)
private theorem p196761329 : Nat.Prime 196761329 :=
  certified_prime (a:=3) (f:=[(2, 4), (12297583, 1)]) (.cons p2 (.cons p12297583 .nil)) (by decide +kernel)
private theorem p12199202399 : Nat.Prime 12199202399 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (31, 1), (196761329, 1)]) (.cons p2 (.cons p31 (.cons p196761329 .nil))) (by decide +kernel)
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p12102383 : Nat.Prime 12102383 :=
  certified_prime (a:=5) (f:=[(2, 1), (1973, 1), (3067, 1)]) (.cons p2 (.cons p1973 (.cons p3067 .nil))) (by decide +kernel)
private theorem p24204767 : Nat.Prime 24204767 :=
  certified_prime (a:=5) (f:=[(2, 1), (12102383, 1)]) (.cons p2 (.cons p12102383 .nil)) (by decide +kernel)
private theorem p435685807 : Nat.Prime 435685807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (24204767, 1)]) (.cons p2 (.cons p3 (.cons p24204767 .nil))) (by decide +kernel)
private theorem p12199202597 : Nat.Prime 12199202597 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (7, 1), (435685807, 1)]) (.cons p2 (.cons p7 (.cons p435685807 .nil))) (by decide +kernel)
private theorem row27611 : Covered 27611 27612 :=
  one (certified_pair (j:=27611) (d:=99) p12199202399 p12199202597 (by decide +kernel))
private theorem p43913 : Nat.Prime 43913 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (499, 1)]) (.cons p2 (.cons p11 (.cons p499 .nil))) (by decide +kernel)
private theorem p2033347553 : Nat.Prime 2033347553 :=
  certified_prime (a:=3) (f:=[(2, 5), (1447, 1), (43913, 1)]) (.cons p2 (.cons p1447 (.cons p43913 .nil))) (by decide +kernel)
private theorem p12200085319 : Nat.Prime 12200085319 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (2033347553, 1)]) (.cons p2 (.cons p3 (.cons p2033347553 .nil))) (by decide +kernel)
private theorem p16253 : Nat.Prime 16253 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (239, 1)]) (.cons p2 (.cons p17 (.cons p239 .nil))) (by decide +kernel)
private theorem p12200086909 : Nat.Prime 12200086909 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (719, 1), (16253, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p719 (.cons p16253 .nil))))) (by decide +kernel)
private theorem row27612 : Covered 27612 27613 :=
  one (certified_pair (j:=27612) (d:=795) p12200085319 p12200086909 (by decide +kernel))
private theorem p17317 : Nat.Prime 17317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12200969423 : Nat.Prime 12200969423 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (151, 1), (2333, 1), (17317, 1)]) (.cons p2 (.cons p151 (.cons p2333 (.cons p17317 .nil)))) (by decide +kernel)
private theorem p11091791 : Nat.Prime 11091791 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (881, 1), (1259, 1)]) (.cons p2 (.cons p5 (.cons p881 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p12200970101 : Nat.Prime 12200970101 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (11, 1), (11091791, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p11091791 .nil)))) (by decide +kernel)
private theorem row27613 : Covered 27613 27614 :=
  one (certified_pair (j:=27613) (d:=339) p12200969423 p12200970101 (by decide +kernel))
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p42797 : Nat.Prime 42797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (823, 1)]) (.cons p2 (.cons p13 (.cons p823 .nil))) (by decide +kernel)
private theorem p12201852671 : Nat.Prime 12201852671 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (4073, 1), (42797, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4073 (.cons p42797 .nil))))) (by decide +kernel)
private theorem p17011 : Nat.Prime 17011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p12201854213 : Nat.Prime 12201854213 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (103, 1), (1741, 1), (17011, 1)]) (.cons p2 (.cons p103 (.cons p1741 (.cons p17011 .nil)))) (by decide +kernel)
private theorem row27614 : Covered 27614 27615 :=
  one (certified_pair (j:=27614) (d:=771) p12201852671 p12201854213 (by decide +kernel))
private theorem p78222673 : Nat.Prime 78222673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 5), (11, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p31 (.cons p59 .nil))))) (by decide +kernel)
private theorem p12202736989 : Nat.Prime 12202736989 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (78222673, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p78222673 .nil)))) (by decide +kernel)
private theorem p7333 : Nat.Prime 7333 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p47 .nil)))) (by decide +kernel)
private theorem p117329 : Nat.Prime 117329 :=
  certified_prime (a:=3) (f:=[(2, 4), (7333, 1)]) (.cons p2 (.cons p7333 .nil)) (by decide +kernel)
private theorem p234659 : Nat.Prime 234659 :=
  certified_prime (a:=2) (f:=[(2, 1), (117329, 1)]) (.cons p2 (.cons p117329 .nil)) (by decide +kernel)
private theorem p12202737319 : Nat.Prime 12202737319 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (3, 5), (107, 1), (234659, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p234659 .nil)))) (by decide +kernel)
private theorem row27615 : Covered 27615 27616 :=
  one (certified_pair (j:=27615) (d:=165) p12202736989 p12202737319 (by decide +kernel))
private theorem p5749 : Nat.Prime 5749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p24683 : Nat.Prime 24683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p12203620763 : Nat.Prime 12203620763 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (43, 1), (5749, 1), (24683, 1)]) (.cons p2 (.cons p43 (.cons p5749 (.cons p24683 .nil)))) (by decide +kernel)
private theorem p24329 : Nat.Prime 24329 :=
  certified_prime (a:=3) (f:=[(2, 3), (3041, 1)]) (.cons p2 (.cons p3041 .nil)) (by decide +kernel)
private theorem p62701 : Nat.Prime 62701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p12203621033 : Nat.Prime 12203621033 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (24329, 1), (62701, 1)]) (.cons p2 (.cons p24329 (.cons p62701 .nil))) (by decide +kernel)
private theorem row27616 : Covered 27616 27617 :=
  one (certified_pair (j:=27616) (d:=135) p12203620763 p12203621033 (by decide +kernel))
private theorem p101891 : Nat.Prime 101891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p443 .nil)))) (by decide +kernel)
private theorem p12204503981 : Nat.Prime 12204503981 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (113, 1), (101891, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p113 (.cons p101891 .nil))))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p59699 : Nat.Prime 59699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1571, 1)]) (.cons p2 (.cons p19 (.cons p1571 .nil))) (by decide +kernel)
private theorem p4259 : Nat.Prime 4259 :=
  certified_prime (a:=2) (f:=[(2, 1), (2129, 1)]) (.cons p2 (.cons p2129 .nil)) (by decide +kernel)
private theorem p102217 : Nat.Prime 102217 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4259, 1)]) (.cons p2 (.cons p3 (.cons p4259 .nil))) (by decide +kernel)
private theorem p12204505367 : Nat.Prime 12204505367 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (59699, 1), (102217, 1)]) (.cons p2 (.cons p59699 (.cons p102217 .nil))) (by decide +kernel)
private theorem row27617 : Covered 27617 27618 :=
  one (certified_pair (j:=27617) (d:=693) p12204503981 p12204505367 (by decide +kernel))
private theorem p332011 : Nat.Prime 332011 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p12205388383 : Nat.Prime 12205388383 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (557, 1), (332011, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p557 (.cons p332011 .nil))))) (by decide +kernel)
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p10007 : Nat.Prime 10007 :=
  certified_prime (a:=5) (f:=[(2, 1), (5003, 1)]) (.cons p2 (.cons p5003 .nil)) (by decide +kernel)
private theorem p240169 : Nat.Prime 240169 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (10007, 1)]) (.cons p2 (.cons p3 (.cons p10007 .nil))) (by decide +kernel)
private theorem p12205388581 : Nat.Prime 12205388581 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 2), (240169, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p240169 .nil)))))) (by decide +kernel)
private theorem row27618 : Covered 27618 27619 :=
  one (certified_pair (j:=27618) (d:=99) p12205388383 p12205388581 (by decide +kernel))
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p46447 : Nat.Prime 46447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7741, 1)]) (.cons p2 (.cons p3 (.cons p7741 .nil))) (by decide +kernel)
private theorem p20343787 : Nat.Prime 20343787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (46447, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p46447 .nil)))) (by decide +kernel)
private theorem p122062723 : Nat.Prime 122062723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20343787, 1)]) (.cons p2 (.cons p3 (.cons p20343787 .nil))) (by decide +kernel)
private theorem p12206272301 : Nat.Prime 12206272301 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 2), (122062723, 1)]) (.cons p2 (.cons p5 (.cons p122062723 .nil))) (by decide +kernel)
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p554830561 : Nat.Prime 554830561 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 4), (5, 1), (31, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1381 .nil))))) (by decide +kernel)
private theorem p12206272343 : Nat.Prime 12206272343 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (11, 1), (554830561, 1)]) (.cons p2 (.cons p11 (.cons p554830561 .nil))) (by decide +kernel)
private theorem row27619 : Covered 27619 27620 :=
  one (certified_pair (j:=27619) (d:=21) p12206272301 p12206272343 (by decide +kernel))
private theorem p51263 : Nat.Prime 51263 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p25221397 : Nat.Prime 25221397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (51263, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p51263 .nil)))) (by decide +kernel)
private theorem p12207156149 : Nat.Prime 12207156149 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 2), (25221397, 1)]) (.cons p2 (.cons p11 (.cons p25221397 .nil))) (by decide +kernel)
private theorem p12207156239 : Nat.Prime 12207156239 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (17, 1), (29, 1), (41, 1), (71, 1), (4253, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p41 (.cons p71 (.cons p4253 .nil)))))) (by decide +kernel)
private theorem row27620 : Covered 27620 27621 :=
  one (certified_pair (j:=27620) (d:=45) p12207156149 p12207156239 (by decide +kernel))
private theorem p7823 : Nat.Prime 7823 :=
  certified_prime (a:=5) (f:=[(2, 1), (3911, 1)]) (.cons p2 (.cons p3911 .nil)) (by decide +kernel)
private theorem p15647 : Nat.Prime 15647 :=
  certified_prime (a:=5) (f:=[(2, 1), (7823, 1)]) (.cons p2 (.cons p7823 .nil)) (by decide +kernel)
private theorem p70161149 : Nat.Prime 70161149 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (59, 1), (15647, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p15647 .nil)))) (by decide +kernel)
private theorem p12208039927 : Nat.Prime 12208039927 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (70161149, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p70161149 .nil)))) (by decide +kernel)
private theorem p14327 : Nat.Prime 14327 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p200579 : Nat.Prime 200579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (14327, 1)]) (.cons p2 (.cons p7 (.cons p14327 .nil))) (by decide +kernel)
private theorem p1017336689 : Nat.Prime 1017336689 :=
  certified_prime (a:=3) (f:=[(2, 4), (317, 1), (200579, 1)]) (.cons p2 (.cons p317 (.cons p200579 .nil))) (by decide +kernel)
private theorem p12208040269 : Nat.Prime 12208040269 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (1017336689, 1)]) (.cons p2 (.cons p3 (.cons p1017336689 .nil))) (by decide +kernel)
private theorem row27621 : Covered 27621 27622 :=
  one (certified_pair (j:=27621) (d:=171) p12208039927 p12208040269 (by decide +kernel))
private theorem p7177 : Nat.Prime 7177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p18097 : Nat.Prime 18097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p12208923887 : Nat.Prime 12208923887 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (47, 1), (7177, 1), (18097, 1)]) (.cons p2 (.cons p47 (.cons p7177 (.cons p18097 .nil)))) (by decide +kernel)
private theorem p11789 : Nat.Prime 11789 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (421, 1)]) (.cons p2 (.cons p7 (.cons p421 .nil))) (by decide +kernel)
private theorem p12208924181 : Nat.Prime 12208924181 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (977, 1), (11789, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p977 (.cons p11789 .nil))))) (by decide +kernel)
private theorem row27622 : Covered 27622 27623 :=
  one (certified_pair (j:=27622) (d:=147) p12208923887 p12208924181 (by decide +kernel))
private theorem p48371 : Nat.Prime 48371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p691 .nil)))) (by decide +kernel)
private theorem p174425827 : Nat.Prime 174425827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (601, 1), (48371, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p48371 .nil)))) (by decide +kernel)
private theorem p12209807891 : Nat.Prime 12209807891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (174425827, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p174425827 .nil)))) (by decide +kernel)
private theorem p1076323 : Nat.Prime 1076323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (13799, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p13799 .nil)))) (by decide +kernel)
private theorem p12209808113 : Nat.Prime 12209808113 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (709, 1), (1076323, 1)]) (.cons p2 (.cons p709 (.cons p1076323 .nil))) (by decide +kernel)
private theorem row27623 : Covered 27623 27624 :=
  one (certified_pair (j:=27623) (d:=111) p12209807891 p12209808113 (by decide +kernel))
private theorem p25760953 : Nat.Prime 25760953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (79, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p647 .nil))))) (by decide +kernel)
private theorem p12210691723 : Nat.Prime 12210691723 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (25760953, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p25760953 .nil)))) (by decide +kernel)
private theorem p62851 : Nat.Prime 62851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p419 .nil)))) (by decide +kernel)
private theorem p12210692281 : Nat.Prime 12210692281 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (1619, 1), (62851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1619 (.cons p62851 .nil))))) (by decide +kernel)
private theorem row27624 : Covered 27624 27625 :=
  one (certified_pair (j:=27624) (d:=279) p12210691723 p12210692281 (by decide +kernel))
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p82067 : Nat.Prime 82067 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1109, 1)]) (.cons p2 (.cons p37 (.cons p1109 .nil))) (by decide +kernel)
private theorem p1969609 : Nat.Prime 1969609 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (82067, 1)]) (.cons p2 (.cons p3 (.cons p82067 .nil))) (by decide +kernel)
private theorem p244231517 : Nat.Prime 244231517 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (1969609, 1)]) (.cons p2 (.cons p31 (.cons p1969609 .nil))) (by decide +kernel)
private theorem p12211575851 : Nat.Prime 12211575851 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 2), (244231517, 1)]) (.cons p2 (.cons p5 (.cons p244231517 .nil))) (by decide +kernel)
private theorem p14557 : Nat.Prime 14557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1213, 1)]) (.cons p2 (.cons p3 (.cons p1213 .nil))) (by decide +kernel)
private theorem p218063861 : Nat.Prime 218063861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (107, 1), (14557, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 (.cons p14557 .nil))))) (by decide +kernel)
private theorem p12211576217 : Nat.Prime 12211576217 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 3), (7, 1), (218063861, 1)]) (.cons p2 (.cons p7 (.cons p218063861 .nil))) (by decide +kernel)
private theorem row27625 : Covered 27625 27626 :=
  one (certified_pair (j:=27625) (d:=183) p12211575851 p12211576217 (by decide +kernel))
private theorem p13513 : Nat.Prime 13513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p563 .nil))) (by decide +kernel)
private theorem p2351263 : Nat.Prime 2351263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (13513, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p13513 .nil)))) (by decide +kernel)
private theorem p12212460023 : Nat.Prime 12212460023 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 1), (7, 2), (53, 1), (2351263, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p2351263 .nil)))) (by decide +kernel)
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p654613 : Nat.Prime 654613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (7793, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7793 .nil)))) (by decide +kernel)
private theorem p277555913 : Nat.Prime 277555913 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (654613, 1)]) (.cons p2 (.cons p53 (.cons p654613 .nil))) (by decide +kernel)
private theorem p12212460173 : Nat.Prime 12212460173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (11, 1), (277555913, 1)]) (.cons p2 (.cons p11 (.cons p277555913 .nil))) (by decide +kernel)
private theorem row27626 : Covered 27626 27627 :=
  one (certified_pair (j:=27626) (d:=75) p12212460023 p12212460173 (by decide +kernel))
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p80077 : Nat.Prime 80077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6673, 1)]) (.cons p2 (.cons p3 (.cons p6673 .nil))) (by decide +kernel)
private theorem p12213344041 : Nat.Prime 12213344041 :=
  certified_prime_with_fuel (fuel:=34) (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (41, 1), (80077, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p41 (.cons p80077 .nil)))))) (by decide +kernel)
private theorem p10903 : Nat.Prime 10903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p12213344347 : Nat.Prime 12213344347 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (149, 1), (179, 1), (10903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p179 (.cons p10903 .nil)))))) (by decide +kernel)
private theorem row27627 : Covered 27627 27628 :=
  one (certified_pair (j:=27627) (d:=153) p12213344041 p12213344347 (by decide +kernel))
private theorem p6107113763 : Nat.Prime 6107113763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (151, 1), (743, 1), (1601, 1)]) (.cons p2 (.cons p17 (.cons p151 (.cons p743 (.cons p1601 .nil))))) (by decide +kernel)
private theorem p12214227527 : Nat.Prime 12214227527 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6107113763, 1)]) (.cons p2 (.cons p6107113763 .nil)) (by decide +kernel)
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p12214229117 : Nat.Prime 12214229117 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (19, 1), (71, 1), (577, 1), (3923, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p577 (.cons p3923 .nil))))) (by decide +kernel)
private theorem row27628 : Covered 27628 27629 :=
  one (certified_pair (j:=27628) (d:=795) p12214227527 p12214229117 (by decide +kernel))
private theorem p103553 : Nat.Prime 103553 :=
  certified_prime (a:=3) (f:=[(2, 7), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p1221511189 : Nat.Prime 1221511189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (983, 1), (103553, 1)]) (.cons p2 (.cons p3 (.cons p983 (.cons p103553 .nil)))) (by decide +kernel)
private theorem p12215111891 : Nat.Prime 12215111891 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (1221511189, 1)]) (.cons p2 (.cons p5 (.cons p1221511189 .nil))) (by decide +kernel)
private theorem p246511 : Nat.Prime 246511 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83 .nil))))) (by decide +kernel)
private theorem p12215113073 : Nat.Prime 12215113073 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (19, 1), (163, 1), (246511, 1)]) (.cons p2 (.cons p19 (.cons p163 (.cons p246511 .nil)))) (by decide +kernel)
private theorem row27629 : Covered 27629 27630 :=
  one (certified_pair (j:=27629) (d:=591) p12215111891 p12215113073 (by decide +kernel))
private theorem p12215996521 : Nat.Prime 12215996521 :=
  certified_prime_with_fuel (fuel:=34) (a:=29) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13, 1), (563, 1), (1987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p563 (.cons p1987 .nil))))))) (by decide +kernel)
private theorem p47951 : Nat.Prime 47951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p137 .nil)))) (by decide +kernel)
private theorem p185090861 : Nat.Prime 185090861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (193, 1), (47951, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p47951 .nil)))) (by decide +kernel)
private theorem p12215996827 : Nat.Prime 12215996827 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (185090861, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p185090861 .nil)))) (by decide +kernel)
private theorem row27630 : Covered 27630 27631 :=
  one (certified_pair (j:=27630) (d:=153) p12215996521 p12215996827 (by decide +kernel))
private theorem p12553 : Nat.Prime 12553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p3054220219 : Nat.Prime 3054220219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (1931, 1), (12553, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1931 (.cons p12553 .nil))))) (by decide +kernel)
private theorem p12216880877 : Nat.Prime 12216880877 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3054220219, 1)]) (.cons p2 (.cons p3054220219 .nil)) (by decide +kernel)
private theorem p12216880919 : Nat.Prime 12216880919 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (11, 2), (17, 1), (1427, 1), (2081, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p1427 (.cons p2081 .nil))))) (by decide +kernel)
private theorem row27631 : Covered 27631 27632 :=
  one (certified_pair (j:=27631) (d:=21) p12216880877 p12216880919 (by decide +kernel))
private theorem p1016453 : Nat.Prime 1016453 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 2), (73, 1)]) (.cons p2 (.cons p59 (.cons p73 .nil))) (by decide +kernel)
private theorem p12217765061 : Nat.Prime 12217765061 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (601, 1), (1016453, 1)]) (.cons p2 (.cons p5 (.cons p601 (.cons p1016453 .nil)))) (by decide +kernel)
private theorem p570071 : Nat.Prime 570071 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (109, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p523 .nil)))) (by decide +kernel)
private theorem p3420427 : Nat.Prime 3420427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (570071, 1)]) (.cons p2 (.cons p3 (.cons p570071 .nil))) (by decide +kernel)
private theorem p6108882623 : Nat.Prime 6108882623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (47, 1), (3420427, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p3420427 .nil)))) (by decide +kernel)
private theorem p12217765247 : Nat.Prime 12217765247 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (6108882623, 1)]) (.cons p2 (.cons p6108882623 .nil)) (by decide +kernel)
private theorem row27632 : Covered 27632 27633 :=
  one (certified_pair (j:=27632) (d:=93) p12217765061 p12217765247 (by decide +kernel))
private theorem p457319 : Nat.Prime 457319 :=
  certified_prime (a:=7) (f:=[(2, 1), (107, 1), (2137, 1)]) (.cons p2 (.cons p107 (.cons p2137 .nil))) (by decide +kernel)
private theorem p12218649043 : Nat.Prime 12218649043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (73, 1), (457319, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 (.cons p457319 .nil))))) (by decide +kernel)
private theorem p12218649841 : Nat.Prime 12218649841 :=
  certified_prime_with_fuel (fuel:=34) (a:=13) (f:=[(2, 4), (3, 2), (5, 1), (59, 1), (383, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p383 (.cons p751 .nil)))))) (by decide +kernel)
private theorem row27633 : Covered 27633 27634 :=
  one (certified_pair (j:=27633) (d:=399) p12218649043 p12218649841 (by decide +kernel))
private theorem p15823 : Nat.Prime 15823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p12219533273 : Nat.Prime 12219533273 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (37, 1), (2609, 1), (15823, 1)]) (.cons p2 (.cons p37 (.cons p2609 (.cons p15823 .nil)))) (by decide +kernel)
private theorem p12219534251 : Nat.Prime 12219534251 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 1), (5, 3), (7, 2), (11, 1), (29, 1), (53, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p53 (.cons p59 .nil))))))) (by decide +kernel)
private theorem row27634 : Covered 27634 27635 :=
  one (certified_pair (j:=27634) (d:=489) p12219533273 p12219534251 (by decide +kernel))
private theorem p1425953 : Nat.Prime 1425953 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (4051, 1)]) (.cons p2 (.cons p11 (.cons p4051 .nil))) (by decide +kernel)
private theorem p12220417211 : Nat.Prime 12220417211 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 1), (857, 1), (1425953, 1)]) (.cons p2 (.cons p5 (.cons p857 (.cons p1425953 .nil)))) (by decide +kernel)
private theorem p445091 : Nat.Prime 445091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (47, 1), (947, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p947 .nil)))) (by decide +kernel)
private theorem p29376007 : Nat.Prime 29376007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (445091, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p445091 .nil)))) (by decide +kernel)
private theorem p117504029 : Nat.Prime 117504029 :=
  certified_prime (a:=2) (f:=[(2, 2), (29376007, 1)]) (.cons p2 (.cons p29376007 .nil)) (by decide +kernel)
private theorem p12220419017 : Nat.Prime 12220419017 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (13, 1), (117504029, 1)]) (.cons p2 (.cons p13 (.cons p117504029 .nil))) (by decide +kernel)
private theorem row27635 : Covered 27635 27636 :=
  one (certified_pair (j:=27635) (d:=903) p12220417211 p12220419017 (by decide +kernel))
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p13327 : Nat.Prime 13327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p53309 : Nat.Prime 53309 :=
  certified_prime (a:=2) (f:=[(2, 2), (13327, 1)]) (.cons p2 (.cons p13327 .nil)) (by decide +kernel)
private theorem p12221301487 : Nat.Prime 12221301487 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (2011, 1), (53309, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2011 (.cons p53309 .nil))))) (by decide +kernel)
private theorem p95467 : Nat.Prime 95467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (2273, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2273 .nil)))) (by decide +kernel)
private theorem p339480653 : Nat.Prime 339480653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1), (95467, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p95467 .nil)))) (by decide +kernel)
private theorem p12221303509 : Nat.Prime 12221303509 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 2), (3, 2), (339480653, 1)]) (.cons p2 (.cons p3 (.cons p339480653 .nil))) (by decide +kernel)
private theorem row27636 : Covered 27636 27637 :=
  one (certified_pair (j:=27636) (d:=1011) p12221301487 p12221303509 (by decide +kernel))
private theorem p7547 : Nat.Prime 7547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p9162059 : Nat.Prime 9162059 :=
  certified_prime (a:=2) (f:=[(2, 1), (607, 1), (7547, 1)]) (.cons p2 (.cons p607 (.cons p7547 .nil))) (by decide +kernel)
private theorem p12222186707 : Nat.Prime 12222186707 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (23, 1), (29, 1), (9162059, 1)]) (.cons p2 (.cons p23 (.cons p29 (.cons p9162059 .nil)))) (by decide +kernel)
private theorem p46451 : Nat.Prime 46451 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (929, 1)]) (.cons p2 (.cons p5 (.cons p929 .nil))) (by decide +kernel)
private theorem p12222187121 : Nat.Prime 12222187121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (13, 1), (23, 1), (46451, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p23 (.cons p46451 .nil)))))) (by decide +kernel)
private theorem row27637 : Covered 27637 27638 :=
  one (certified_pair (j:=27637) (d:=207) p12222186707 p12222187121 (by decide +kernel))
private theorem p3310691 : Nat.Prime 3310691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (251, 1), (1319, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p12223071173 : Nat.Prime 12223071173 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (13, 1), (71, 1), (3310691, 1)]) (.cons p2 (.cons p13 (.cons p71 (.cons p3310691 .nil)))) (by decide +kernel)
private theorem p6863 : Nat.Prime 6863 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p47 (.cons p73 .nil))) (by decide +kernel)
private theorem p178439 : Nat.Prime 178439 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (6863, 1)]) (.cons p2 (.cons p13 (.cons p6863 .nil))) (by decide +kernel)
private theorem p244461431 : Nat.Prime 244461431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (137, 1), (178439, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p178439 .nil)))) (by decide +kernel)
private theorem p12223071551 : Nat.Prime 12223071551 :=
  certified_prime_with_fuel (fuel:=34) (a:=11) (f:=[(2, 1), (5, 2), (244461431, 1)]) (.cons p2 (.cons p5 (.cons p244461431 .nil))) (by decide +kernel)
private theorem row27638 : Covered 27638 27639 :=
  one (certified_pair (j:=27638) (d:=189) p12223071173 p12223071551 (by decide +kernel))
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p26263 : Nat.Prime 26263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1459, 1)]) (.cons p2 (.cons p3 (.cons p1459 .nil))) (by decide +kernel)
private theorem p12223955773 : Nat.Prime 12223955773 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (1847, 1), (26263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1847 (.cons p26263 .nil))))) (by decide +kernel)
private theorem p24967 : Nat.Prime 24967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 .nil)))) (by decide +kernel)
private theorem p149803 : Nat.Prime 149803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (24967, 1)]) (.cons p2 (.cons p3 (.cons p24967 .nil))) (by decide +kernel)
private theorem p599213 : Nat.Prime 599213 :=
  certified_prime (a:=2) (f:=[(2, 2), (149803, 1)]) (.cons p2 (.cons p149803 .nil)) (by decide +kernel)
private theorem p1198427 : Nat.Prime 1198427 :=
  certified_prime (a:=2) (f:=[(2, 1), (599213, 1)]) (.cons p2 (.cons p599213 .nil)) (by decide +kernel)
private theorem p23968541 : Nat.Prime 23968541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1198427, 1)]) (.cons p2 (.cons p5 (.cons p1198427 .nil))) (by decide +kernel)
private theorem p12223955911 : Nat.Prime 12223955911 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23968541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23968541 .nil))))) (by decide +kernel)
private theorem row27639 : Covered 27639 27640 :=
  one (certified_pair (j:=27639) (d:=69) p12223955773 p12223955911 (by decide +kernel))
private theorem p764052493 : Nat.Prime 764052493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (47, 1), (27647, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p27647 .nil))))) (by decide +kernel)
private theorem p12224839889 : Nat.Prime 12224839889 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 4), (764052493, 1)]) (.cons p2 (.cons p764052493 .nil)) (by decide +kernel)
private theorem p267233 : Nat.Prime 267233 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (1193, 1)]) (.cons p2 (.cons p7 (.cons p1193 .nil))) (by decide +kernel)
private theorem p12224840819 : Nat.Prime 12224840819 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (89, 1), (257, 1), (267233, 1)]) (.cons p2 (.cons p89 (.cons p257 (.cons p267233 .nil)))) (by decide +kernel)
private theorem row27640 : Covered 27640 27641 :=
  one (certified_pair (j:=27640) (d:=465) p12224839889 p12224840819 (by decide +kernel))
private theorem p12225724649 : Nat.Prime 12225724649 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (19, 1), (29, 2), (59, 1), (1621, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p59 (.cons p1621 .nil))))) (by decide +kernel)
private theorem p778907 : Nat.Prime 778907 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (31, 1), (739, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p739 .nil)))) (by decide +kernel)
private theorem p14020327 : Nat.Prime 14020327 :=
  certified_prime (a:=31) (f:=[(2, 1), (3, 2), (778907, 1)]) (.cons p2 (.cons p3 (.cons p778907 .nil))) (by decide +kernel)
private theorem p6112862573 : Nat.Prime 6112862573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (109, 1), (14020327, 1)]) (.cons p2 (.cons p109 (.cons p14020327 .nil))) (by decide +kernel)
private theorem p12225725147 : Nat.Prime 12225725147 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (6112862573, 1)]) (.cons p2 (.cons p6112862573 .nil)) (by decide +kernel)
private theorem row27641 : Covered 27641 27642 :=
  one (certified_pair (j:=27641) (d:=249) p12225724649 p12225725147 (by decide +kernel))
private theorem p9566987 : Nat.Prime 9566987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (13, 1), (3041, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p3041 .nil)))) (by decide +kernel)
private theorem p12226609387 : Nat.Prime 12226609387 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (3, 2), (71, 1), (9566987, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p9566987 .nil)))) (by decide +kernel)
private theorem p12226609561 : Nat.Prime 12226609561 :=
  certified_prime_with_fuel (fuel:=34) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11, 2), (23, 1), (31, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p31 (.cons p1181 .nil))))))) (by decide +kernel)
private theorem row27642 : Covered 27642 27643 :=
  one (certified_pair (j:=27642) (d:=87) p12226609387 p12226609561 (by decide +kernel))
private theorem p128659 : Nat.Prime 128659 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (41, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p523 .nil)))) (by decide +kernel)
private theorem p12227494043 : Nat.Prime 12227494043 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (19, 1), (41, 1), (61, 1), (128659, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p61 (.cons p128659 .nil))))) (by decide +kernel)
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12227494121 : Nat.Prime 12227494121 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (4049, 1), (4441, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p4049 (.cons p4441 .nil))))) (by decide +kernel)
private theorem row27643 : Covered 27643 27644 :=
  one (certified_pair (j:=27643) (d:=39) p12227494043 p12227494121 (by decide +kernel))
private theorem p16111 : Nat.Prime 16111 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p96667 : Nat.Prime 96667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (16111, 1)]) (.cons p2 (.cons p3 (.cons p16111 .nil))) (by decide +kernel)
private theorem p4446683 : Nat.Prime 4446683 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (96667, 1)]) (.cons p2 (.cons p23 (.cons p96667 .nil))) (by decide +kernel)
private theorem p12228378251 : Nat.Prime 12228378251 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (5, 3), (11, 1), (4446683, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4446683 .nil)))) (by decide +kernel)
private theorem p250993 : Nat.Prime 250993 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p52708531 : Nat.Prime 52708531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (250993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p250993 .nil))))) (by decide +kernel)
private theorem p12228379193 : Nat.Prime 12228379193 :=
  certified_prime_with_fuel (fuel:=34) (a:=3) (f:=[(2, 3), (29, 1), (52708531, 1)]) (.cons p2 (.cons p29 (.cons p52708531 .nil))) (by decide +kernel)
private theorem row27644 : Covered 27644 27645 :=
  one (certified_pair (j:=27644) (d:=471) p12228378251 p12228379193 (by decide +kernel))
private theorem p339701753 : Nat.Prime 339701753 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (17, 1), (271, 1), (709, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p271 (.cons p709 .nil))))) (by decide +kernel)
private theorem p679403507 : Nat.Prime 679403507 :=
  certified_prime (a:=2) (f:=[(2, 1), (339701753, 1)]) (.cons p2 (.cons p339701753 .nil)) (by decide +kernel)
private theorem p12229263127 : Nat.Prime 12229263127 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (3, 2), (679403507, 1)]) (.cons p2 (.cons p3 (.cons p679403507 .nil))) (by decide +kernel)
private theorem p6229 : Nat.Prime 6229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p24917 : Nat.Prime 24917 :=
  certified_prime (a:=2) (f:=[(2, 2), (6229, 1)]) (.cons p2 (.cons p6229 .nil)) (by decide +kernel)
private theorem p203821061 : Nat.Prime 203821061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (409, 1), (24917, 1)]) (.cons p2 (.cons p5 (.cons p409 (.cons p24917 .nil)))) (by decide +kernel)
private theorem p12229263661 : Nat.Prime 12229263661 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (203821061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p203821061 .nil)))) (by decide +kernel)
private theorem row27645 : Covered 27645 27646 :=
  one (certified_pair (j:=27645) (d:=267) p12229263127 p12229263661 (by decide +kernel))
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p12230147729 : Nat.Prime 12230147729 :=
  certified_prime_with_fuel (fuel:=34) (a:=6) (f:=[(2, 4), (29, 1), (4733, 1), (5569, 1)]) (.cons p2 (.cons p29 (.cons p4733 (.cons p5569 .nil)))) (by decide +kernel)
private theorem p651649 : Nat.Prime 651649 :=
  certified_prime (a:=14) (f:=[(2, 7), (3, 1), (1697, 1)]) (.cons p2 (.cons p3 (.cons p1697 .nil))) (by decide +kernel)
private theorem p359710249 : Nat.Prime 359710249 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (23, 1), (651649, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p651649 .nil)))) (by decide +kernel)
private theorem p12230148467 : Nat.Prime 12230148467 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 1), (17, 1), (359710249, 1)]) (.cons p2 (.cons p17 (.cons p359710249 .nil))) (by decide +kernel)
private theorem row27646 : Covered 27646 27647 :=
  one (certified_pair (j:=27646) (d:=369) p12230147729 p12230148467 (by decide +kernel))
private theorem p1842023 : Nat.Prime 1842023 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (29, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p349 .nil))))) (by decide +kernel)
private theorem p611551637 : Nat.Prime 611551637 :=
  certified_prime (a:=2) (f:=[(2, 2), (83, 1), (1842023, 1)]) (.cons p2 (.cons p83 (.cons p1842023 .nil))) (by decide +kernel)
private theorem p12231032741 : Nat.Prime 12231032741 :=
  certified_prime_with_fuel (fuel:=34) (a:=2) (f:=[(2, 2), (5, 1), (611551637, 1)]) (.cons p2 (.cons p5 (.cons p611551637 .nil))) (by decide +kernel)
private theorem p218849 : Nat.Prime 218849 :=
  certified_prime (a:=6) (f:=[(2, 5), (7, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p977 .nil))) (by decide +kernel)
private theorem p873645209 : Nat.Prime 873645209 :=
  certified_prime (a:=3) (f:=[(2, 3), (499, 1), (218849, 1)]) (.cons p2 (.cons p499 (.cons p218849 .nil))) (by decide +kernel)
private theorem p12231032927 : Nat.Prime 12231032927 :=
  certified_prime_with_fuel (fuel:=34) (a:=5) (f:=[(2, 1), (7, 1), (873645209, 1)]) (.cons p2 (.cons p7 (.cons p873645209 .nil))) (by decide +kernel)
private theorem row27647 : Covered 27647 27648 :=
  one (certified_pair (j:=27647) (d:=93) p12231032741 p12231032927 (by decide +kernel))

theorem block27136 : Covered 27136 27648 :=
  (join (join (join (join (join (join (join (join (join row27136 row27137) (join row27138 row27139)) (join (join row27140 row27141) (join row27142 row27143))) (join (join (join row27144 row27145) (join row27146 row27147)) (join (join row27148 row27149) (join row27150 row27151)))) (join (join (join (join row27152 row27153) (join row27154 row27155)) (join (join row27156 row27157) (join row27158 row27159))) (join (join (join row27160 row27161) (join row27162 row27163)) (join (join row27164 row27165) (join row27166 row27167))))) (join (join (join (join (join row27168 row27169) (join row27170 row27171)) (join (join row27172 row27173) (join row27174 row27175))) (join (join (join row27176 row27177) (join row27178 row27179)) (join (join row27180 row27181) (join row27182 row27183)))) (join (join (join (join row27184 row27185) (join row27186 row27187)) (join (join row27188 row27189) (join row27190 row27191))) (join (join (join row27192 row27193) (join row27194 row27195)) (join (join row27196 row27197) (join row27198 row27199)))))) (join (join (join (join (join (join row27200 row27201) (join row27202 row27203)) (join (join row27204 row27205) (join row27206 row27207))) (join (join (join row27208 row27209) (join row27210 row27211)) (join (join row27212 row27213) (join row27214 row27215)))) (join (join (join (join row27216 row27217) (join row27218 row27219)) (join (join row27220 row27221) (join row27222 row27223))) (join (join (join row27224 row27225) (join row27226 row27227)) (join (join row27228 row27229) (join row27230 row27231))))) (join (join (join (join (join row27232 row27233) (join row27234 row27235)) (join (join row27236 row27237) (join row27238 row27239))) (join (join (join row27240 row27241) (join row27242 row27243)) (join (join row27244 row27245) (join row27246 row27247)))) (join (join (join (join row27248 row27249) (join row27250 row27251)) (join (join row27252 row27253) (join row27254 row27255))) (join (join (join row27256 row27257) (join row27258 row27259)) (join (join row27260 row27261) (join row27262 row27263))))))) (join (join (join (join (join (join (join row27264 row27265) (join row27266 row27267)) (join (join row27268 row27269) (join row27270 row27271))) (join (join (join row27272 row27273) (join row27274 row27275)) (join (join row27276 row27277) (join row27278 row27279)))) (join (join (join (join row27280 row27281) (join row27282 row27283)) (join (join row27284 row27285) (join row27286 row27287))) (join (join (join row27288 row27289) (join row27290 row27291)) (join (join row27292 row27293) (join row27294 row27295))))) (join (join (join (join (join row27296 row27297) (join row27298 row27299)) (join (join row27300 row27301) (join row27302 row27303))) (join (join (join row27304 row27305) (join row27306 row27307)) (join (join row27308 row27309) (join row27310 row27311)))) (join (join (join (join row27312 row27313) (join row27314 row27315)) (join (join row27316 row27317) (join row27318 row27319))) (join (join (join row27320 row27321) (join row27322 row27323)) (join (join row27324 row27325) (join row27326 row27327)))))) (join (join (join (join (join (join row27328 row27329) (join row27330 row27331)) (join (join row27332 row27333) (join row27334 row27335))) (join (join (join row27336 row27337) (join row27338 row27339)) (join (join row27340 row27341) (join row27342 row27343)))) (join (join (join (join row27344 row27345) (join row27346 row27347)) (join (join row27348 row27349) (join row27350 row27351))) (join (join (join row27352 row27353) (join row27354 row27355)) (join (join row27356 row27357) (join row27358 row27359))))) (join (join (join (join (join row27360 row27361) (join row27362 row27363)) (join (join row27364 row27365) (join row27366 row27367))) (join (join (join row27368 row27369) (join row27370 row27371)) (join (join row27372 row27373) (join row27374 row27375)))) (join (join (join (join row27376 row27377) (join row27378 row27379)) (join (join row27380 row27381) (join row27382 row27383))) (join (join (join row27384 row27385) (join row27386 row27387)) (join (join row27388 row27389) (join row27390 row27391)))))))) (join (join (join (join (join (join (join (join row27392 row27393) (join row27394 row27395)) (join (join row27396 row27397) (join row27398 row27399))) (join (join (join row27400 row27401) (join row27402 row27403)) (join (join row27404 row27405) (join row27406 row27407)))) (join (join (join (join row27408 row27409) (join row27410 row27411)) (join (join row27412 row27413) (join row27414 row27415))) (join (join (join row27416 row27417) (join row27418 row27419)) (join (join row27420 row27421) (join row27422 row27423))))) (join (join (join (join (join row27424 row27425) (join row27426 row27427)) (join (join row27428 row27429) (join row27430 row27431))) (join (join (join row27432 row27433) (join row27434 row27435)) (join (join row27436 row27437) (join row27438 row27439)))) (join (join (join (join row27440 row27441) (join row27442 row27443)) (join (join row27444 row27445) (join row27446 row27447))) (join (join (join row27448 row27449) (join row27450 row27451)) (join (join row27452 row27453) (join row27454 row27455)))))) (join (join (join (join (join (join row27456 row27457) (join row27458 row27459)) (join (join row27460 row27461) (join row27462 row27463))) (join (join (join row27464 row27465) (join row27466 row27467)) (join (join row27468 row27469) (join row27470 row27471)))) (join (join (join (join row27472 row27473) (join row27474 row27475)) (join (join row27476 row27477) (join row27478 row27479))) (join (join (join row27480 row27481) (join row27482 row27483)) (join (join row27484 row27485) (join row27486 row27487))))) (join (join (join (join (join row27488 row27489) (join row27490 row27491)) (join (join row27492 row27493) (join row27494 row27495))) (join (join (join row27496 row27497) (join row27498 row27499)) (join (join row27500 row27501) (join row27502 row27503)))) (join (join (join (join row27504 row27505) (join row27506 row27507)) (join (join row27508 row27509) (join row27510 row27511))) (join (join (join row27512 row27513) (join row27514 row27515)) (join (join row27516 row27517) (join row27518 row27519))))))) (join (join (join (join (join (join (join row27520 row27521) (join row27522 row27523)) (join (join row27524 row27525) (join row27526 row27527))) (join (join (join row27528 row27529) (join row27530 row27531)) (join (join row27532 row27533) (join row27534 row27535)))) (join (join (join (join row27536 row27537) (join row27538 row27539)) (join (join row27540 row27541) (join row27542 row27543))) (join (join (join row27544 row27545) (join row27546 row27547)) (join (join row27548 row27549) (join row27550 row27551))))) (join (join (join (join (join row27552 row27553) (join row27554 row27555)) (join (join row27556 row27557) (join row27558 row27559))) (join (join (join row27560 row27561) (join row27562 row27563)) (join (join row27564 row27565) (join row27566 row27567)))) (join (join (join (join row27568 row27569) (join row27570 row27571)) (join (join row27572 row27573) (join row27574 row27575))) (join (join (join row27576 row27577) (join row27578 row27579)) (join (join row27580 row27581) (join row27582 row27583)))))) (join (join (join (join (join (join row27584 row27585) (join row27586 row27587)) (join (join row27588 row27589) (join row27590 row27591))) (join (join (join row27592 row27593) (join row27594 row27595)) (join (join row27596 row27597) (join row27598 row27599)))) (join (join (join (join row27600 row27601) (join row27602 row27603)) (join (join row27604 row27605) (join row27606 row27607))) (join (join (join row27608 row27609) (join row27610 row27611)) (join (join row27612 row27613) (join row27614 row27615))))) (join (join (join (join (join row27616 row27617) (join row27618 row27619)) (join (join row27620 row27621) (join row27622 row27623))) (join (join (join row27624 row27625) (join row27626 row27627)) (join (join row27628 row27629) (join row27630 row27631)))) (join (join (join (join row27632 row27633) (join row27634 row27635)) (join (join row27636 row27637) (join row27638 row27639))) (join (join (join row27640 row27641) (join row27642 row27643)) (join (join row27644 row27645) (join row27646 row27647)))))))))

end Erdos470PrimePairs.Finite
