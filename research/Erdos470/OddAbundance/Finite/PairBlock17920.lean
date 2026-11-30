module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p17923 : Nat.Prime 17923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p103 .nil)))) (by decide +kernel)
private theorem p5138882561 : Nat.Prime 5138882561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 13), (5, 1), (7, 1), (17923, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17923 .nil)))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p25440013 : Nat.Prime 25440013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (19, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p2861 .nil))))) (by decide +kernel)
private theorem p5138882627 : Nat.Prime 5138882627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (25440013, 1)]) (.cons p2 (.cons p101 (.cons p25440013 .nil))) (by decide +kernel)
private theorem row17920 : Covered 17920 17921 :=
  one (certified_pair (j:=17920) (d:=33) p5138882561 p5138882627 (by decide +kernel))
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p43943 : Nat.Prime 43943 :=
  certified_prime (a:=5) (f:=[(2, 1), (127, 1), (173, 1)]) (.cons p2 (.cons p127 (.cons p173 .nil))) (by decide +kernel)
private theorem p87887 : Nat.Prime 87887 :=
  certified_prime (a:=5) (f:=[(2, 1), (43943, 1)]) (.cons p2 (.cons p43943 .nil)) (by decide +kernel)
private theorem p5139455987 : Nat.Prime 5139455987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (4177, 1), (87887, 1)]) (.cons p2 (.cons p7 (.cons p4177 (.cons p87887 .nil)))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p12301 : Nat.Prime 12301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p26113 : Nat.Prime 26113 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p5139456209 : Nat.Prime 5139456209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (12301, 1), (26113, 1)]) (.cons p2 (.cons p12301 (.cons p26113 .nil))) (by decide +kernel)
private theorem row17921 : Covered 17921 17922 :=
  one (certified_pair (j:=17921) (d:=111) p5139455987 p5139456209 (by decide +kernel))
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p285557201 : Nat.Prime 285557201 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (29, 1), (103, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p103 (.cons p239 .nil))))) (by decide +kernel)
private theorem p5140029619 : Nat.Prime 5140029619 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 2), (285557201, 1)]) (.cons p2 (.cons p3 (.cons p285557201 .nil))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p265717 : Nat.Prime 265717 :=
  certified_prime (a:=17) (f:=[(2, 2), (3, 2), (11, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5140029649 : Nat.Prime 5140029649 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (31, 1), (265717, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p265717 .nil))))) (by decide +kernel)
private theorem row17922 : Covered 17922 17923 :=
  one (certified_pair (j:=17922) (d:=15) p5140029619 p5140029649 (by decide +kernel))
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p209581 : Nat.Prime 209581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p499 .nil))))) (by decide +kernel)
private theorem p1285150693 : Nat.Prime 1285150693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (73, 1), (209581, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p209581 .nil))))) (by decide +kernel)
private theorem p5140602773 : Nat.Prime 5140602773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1285150693, 1)]) (.cons p2 (.cons p1285150693 .nil)) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p229799 : Nat.Prime 229799 :=
  certified_prime (a:=11) (f:=[(2, 1), (89, 1), (1291, 1)]) (.cons p2 (.cons p89 (.cons p1291 .nil))) (by decide +kernel)
private theorem p5140603631 : Nat.Prime 5140603631 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (2237, 1), (229799, 1)]) (.cons p2 (.cons p5 (.cons p2237 (.cons p229799 .nil)))) (by decide +kernel)
private theorem row17923 : Covered 17923 17924 :=
  one (certified_pair (j:=17923) (d:=429) p5140602773 p5140603631 (by decide +kernel))
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p12689 : Nat.Prime 12689 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (61, 1)]) (.cons p2 (.cons p13 (.cons p61 .nil))) (by decide +kernel)
private theorem p1285294189 : Nat.Prime 1285294189 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (23, 1), (367, 1), (12689, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p367 (.cons p12689 .nil))))) (by decide +kernel)
private theorem p5141176757 : Nat.Prime 5141176757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1285294189, 1)]) (.cons p2 (.cons p1285294189 .nil)) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p1024547 : Nat.Prime 1024547 :=
  certified_prime (a:=2) (f:=[(2, 1), (229, 1), (2237, 1)]) (.cons p2 (.cons p229 (.cons p2237 .nil))) (by decide +kernel)
private theorem p5141176847 : Nat.Prime 5141176847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (193, 1), (1024547, 1)]) (.cons p2 (.cons p13 (.cons p193 (.cons p1024547 .nil)))) (by decide +kernel)
private theorem row17924 : Covered 17924 17925 :=
  one (certified_pair (j:=17924) (d:=45) p5141176757 p5141176847 (by decide +kernel))
private theorem p6449 : Nat.Prime 6449 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p12899 : Nat.Prime 12899 :=
  certified_prime (a:=2) (f:=[(2, 1), (6449, 1)]) (.cons p2 (.cons p6449 .nil)) (by decide +kernel)
private theorem p25799 : Nat.Prime 25799 :=
  certified_prime (a:=7) (f:=[(2, 1), (12899, 1)]) (.cons p2 (.cons p12899 .nil)) (by decide +kernel)
private theorem p51599 : Nat.Prime 51599 :=
  certified_prime (a:=7) (f:=[(2, 1), (25799, 1)]) (.cons p2 (.cons p25799 .nil)) (by decide +kernel)
private theorem p412793 : Nat.Prime 412793 :=
  certified_prime (a:=3) (f:=[(2, 3), (51599, 1)]) (.cons p2 (.cons p51599 .nil)) (by decide +kernel)
private theorem p5141749609 : Nat.Prime 5141749609 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 2), (173, 1), (412793, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p412793 .nil)))) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p43691 : Nat.Prime 43691 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p257 .nil)))) (by decide +kernel)
private theorem p262147 : Nat.Prime 262147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43691, 1)]) (.cons p2 (.cons p3 (.cons p43691 .nil))) (by decide +kernel)
private theorem p5141751259 : Nat.Prime 5141751259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (467, 1), (262147, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p467 (.cons p262147 .nil))))) (by decide +kernel)
private theorem row17925 : Covered 17925 17926 :=
  one (certified_pair (j:=17925) (d:=825) p5141749609 p5141751259 (by decide +kernel))
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p5142324059 : Nat.Prime 5142324059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (89, 1), (149, 1), (4729, 1)]) (.cons p2 (.cons p41 (.cons p89 (.cons p149 (.cons p4729 .nil))))) (by decide +kernel)
private theorem p11821 : Nat.Prime 11821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 .nil)))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p54377 : Nat.Prime 54377 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (971, 1)]) (.cons p2 (.cons p7 (.cons p971 .nil))) (by decide +kernel)
private theorem p5142324137 : Nat.Prime 5142324137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11821, 1), (54377, 1)]) (.cons p2 (.cons p11821 (.cons p54377 .nil))) (by decide +kernel)
private theorem row17926 : Covered 17926 17927 :=
  one (certified_pair (j:=17926) (d:=39) p5142324059 p5142324137 (by decide +kernel))
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p6931129 : Nat.Prime 6931129 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (53, 1), (5449, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p5449 .nil)))) (by decide +kernel)
private theorem p5142897719 : Nat.Prime 5142897719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (53, 1), (6931129, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p6931129 .nil)))) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p1758857 : Nat.Prime 1758857 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (23, 1), (79, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5142897869 : Nat.Prime 5142897869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (43, 1), (1758857, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p1758857 .nil)))) (by decide +kernel)
private theorem row17927 : Covered 17927 17928 :=
  one (certified_pair (j:=17927) (d:=75) p5142897719 p5142897869 (by decide +kernel))
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p117883 : Nat.Prime 117883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (37, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 .nil)))) (by decide +kernel)
private theorem p142874197 : Nat.Prime 142874197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (101, 1), (117883, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p117883 .nil)))) (by decide +kernel)
private theorem p5143471093 : Nat.Prime 5143471093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (142874197, 1)]) (.cons p2 (.cons p3 (.cons p142874197 .nil))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p58217 : Nat.Prime 58217 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (383, 1)]) (.cons p2 (.cons p19 (.cons p383 .nil))) (by decide +kernel)
private theorem p5143471951 : Nat.Prime 5143471951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (19, 1), (31, 1), (58217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p31 (.cons p58217 .nil)))))) (by decide +kernel)
private theorem row17928 : Covered 17928 17929 :=
  one (certified_pair (j:=17928) (d:=429) p5143471093 p5143471951 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p73486351 : Nat.Prime 73486351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (41, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p569 .nil)))))) (by decide +kernel)
private theorem p5144044571 : Nat.Prime 5144044571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (73486351, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73486351 .nil)))) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p9056419 : Nat.Prime 9056419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (383, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p383 (.cons p563 .nil))))) (by decide +kernel)
private theorem p5144045993 : Nat.Prime 5144045993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (71, 1), (9056419, 1)]) (.cons p2 (.cons p71 (.cons p9056419 .nil))) (by decide +kernel)
private theorem row17929 : Covered 17929 17930 :=
  one (certified_pair (j:=17929) (d:=711) p5144044571 p5144045993 (by decide +kernel))
private theorem p80384669 : Nat.Prime 80384669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (19, 1), (59, 1), (197, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p19 (.cons p59 (.cons p197 .nil)))))) (by decide +kernel)
private theorem p160769339 : Nat.Prime 160769339 :=
  certified_prime (a:=2) (f:=[(2, 1), (80384669, 1)]) (.cons p2 (.cons p80384669 .nil)) (by decide +kernel)
private theorem p5144618849 : Nat.Prime 5144618849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (160769339, 1)]) (.cons p2 (.cons p160769339 .nil)) (by decide +kernel)
private theorem p4877 : Nat.Prime 4877 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p23 (.cons p53 .nil))) (by decide +kernel)
private theorem p614503 : Nat.Prime 614503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (4877, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4877 .nil)))) (by decide +kernel)
private theorem p28267139 : Nat.Prime 28267139 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (614503, 1)]) (.cons p2 (.cons p23 (.cons p614503 .nil))) (by decide +kernel)
private theorem p5144619299 : Nat.Prime 5144619299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (28267139, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p28267139 .nil)))) (by decide +kernel)
private theorem row17930 : Covered 17930 17931 :=
  one (certified_pair (j:=17930) (d:=225) p5144618849 p5144619299 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p4787 : Nat.Prime 4787 :=
  certified_prime (a:=2) (f:=[(2, 1), (2393, 1)]) (.cons p2 (.cons p2393 .nil)) (by decide +kernel)
private theorem p114889 : Nat.Prime 114889 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (4787, 1)]) (.cons p2 (.cons p3 (.cons p4787 .nil))) (by decide +kernel)
private theorem p1378669 : Nat.Prime 1378669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (114889, 1)]) (.cons p2 (.cons p3 (.cons p114889 .nil))) (by decide +kernel)
private theorem p5145192709 : Nat.Prime 5145192709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (311, 1), (1378669, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p1378669 .nil)))) (by decide +kernel)
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p17827 : Nat.Prime 17827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p5145193087 : Nat.Prime 5145193087 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (4373, 1), (17827, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4373 (.cons p17827 .nil))))) (by decide +kernel)
private theorem row17931 : Covered 17931 17932 :=
  one (certified_pair (j:=17931) (d:=189) p5145192709 p5145193087 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p2303387 : Nat.Prime 2303387 :=
  certified_prime (a:=2) (f:=[(2, 1), (347, 1), (3319, 1)]) (.cons p2 (.cons p347 (.cons p3319 .nil))) (by decide +kernel)
private theorem p5145766559 : Nat.Prime 5145766559 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (1117, 1), (2303387, 1)]) (.cons p2 (.cons p1117 (.cons p2303387 .nil))) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p12757 : Nat.Prime 12757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p3750559 : Nat.Prime 3750559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 2), (12757, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12757 .nil)))) (by decide +kernel)
private theorem p5145766949 : Nat.Prime 5145766949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 3), (3750559, 1)]) (.cons p2 (.cons p7 (.cons p3750559 .nil))) (by decide +kernel)
private theorem row17932 : Covered 17932 17933 :=
  one (certified_pair (j:=17932) (d:=195) p5145766559 p5145766949 (by decide +kernel))
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p62760241 : Nat.Prime 62760241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (67, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 (.cons p1301 .nil))))) (by decide +kernel)
private theorem p5146339763 : Nat.Prime 5146339763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (62760241, 1)]) (.cons p2 (.cons p41 (.cons p62760241 .nil))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5233 : Nat.Prime 5233 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p5146341521 : Nat.Prime 5146341521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (19, 1), (647, 1), (5233, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p647 (.cons p5233 .nil))))) (by decide +kernel)
private theorem row17933 : Covered 17933 17934 :=
  one (certified_pair (j:=17933) (d:=879) p5146339763 p5146341521 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p18481 : Nat.Prime 18481 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p221773 : Nat.Prime 221773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (18481, 1)]) (.cons p2 (.cons p3 (.cons p18481 .nil))) (by decide +kernel)
private theorem p887093 : Nat.Prime 887093 :=
  certified_prime (a:=2) (f:=[(2, 2), (221773, 1)]) (.cons p2 (.cons p221773 .nil)) (by decide +kernel)
private theorem p5146913587 : Nat.Prime 5146913587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (967, 1), (887093, 1)]) (.cons p2 (.cons p3 (.cons p967 (.cons p887093 .nil)))) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p21187 : Nat.Prime 21187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 .nil)))) (by decide +kernel)
private theorem p5146915537 : Nat.Prime 5146915537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (241, 1), (21187, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 (.cons p21187 .nil))))) (by decide +kernel)
private theorem row17934 : Covered 17934 17935 :=
  one (certified_pair (j:=17934) (d:=975) p5146913587 p5146915537 (by decide +kernel))
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p183289 : Nat.Prime 183289 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p5147488277 : Nat.Prime 5147488277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (59, 1), (183289, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p59 (.cons p183289 .nil))))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p68633 : Nat.Prime 68633 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (373, 1)]) (.cons p2 (.cons p23 (.cons p373 .nil))) (by decide +kernel)
private theorem p411799 : Nat.Prime 411799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (68633, 1)]) (.cons p2 (.cons p3 (.cons p68633 .nil))) (by decide +kernel)
private theorem p4117991 : Nat.Prime 4117991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (411799, 1)]) (.cons p2 (.cons p5 (.cons p411799 .nil))) (by decide +kernel)
private theorem p5147488751 : Nat.Prime 5147488751 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 4), (4117991, 1)]) (.cons p2 (.cons p5 (.cons p4117991 .nil))) (by decide +kernel)
private theorem row17935 : Covered 17935 17936 :=
  one (certified_pair (j:=17935) (d:=237) p5147488277 p5147488751 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p191977 : Nat.Prime 191977 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (19, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p421 .nil)))) (by decide +kernel)
private theorem p767909 : Nat.Prime 767909 :=
  certified_prime (a:=2) (f:=[(2, 2), (191977, 1)]) (.cons p2 (.cons p191977 .nil)) (by decide +kernel)
private theorem p5148061937 : Nat.Prime 5148061937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (419, 1), (767909, 1)]) (.cons p2 (.cons p419 (.cons p767909 .nil))) (by decide +kernel)
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p8543 : Nat.Prime 8543 :=
  certified_prime (a:=5) (f:=[(2, 1), (4271, 1)]) (.cons p2 (.cons p4271 .nil)) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p301303 : Nat.Prime 301303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (881, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p881 .nil)))) (by decide +kernel)
private theorem p5148063059 : Nat.Prime 5148063059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (8543, 1), (301303, 1)]) (.cons p2 (.cons p8543 (.cons p301303 .nil))) (by decide +kernel)
private theorem row17936 : Covered 17936 17937 :=
  one (certified_pair (j:=17936) (d:=561) p5148061937 p5148063059 (by decide +kernel))
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p10733 : Nat.Prime 10733 :=
  certified_prime (a:=2) (f:=[(2, 2), (2683, 1)]) (.cons p2 (.cons p2683 .nil)) (by decide +kernel)
private theorem p321991 : Nat.Prime 321991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (10733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10733 .nil)))) (by decide +kernel)
private theorem p5148636091 : Nat.Prime 5148636091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1), (321991, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 (.cons p321991 .nil)))))) (by decide +kernel)
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p8563 : Nat.Prime 8563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p1427 .nil))) (by decide +kernel)
private theorem p34253 : Nat.Prime 34253 :=
  certified_prime (a:=2) (f:=[(2, 2), (8563, 1)]) (.cons p2 (.cons p8563 .nil)) (by decide +kernel)
private theorem p5148636937 : Nat.Prime 5148636937 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (6263, 1), (34253, 1)]) (.cons p2 (.cons p3 (.cons p6263 (.cons p34253 .nil)))) (by decide +kernel)
private theorem row17937 : Covered 17937 17938 :=
  one (certified_pair (j:=17937) (d:=423) p5148636091 p5148636937 (by decide +kernel))
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p306209 : Nat.Prime 306209 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (1367, 1)]) (.cons p2 (.cons p7 (.cons p1367 .nil))) (by decide +kernel)
private theorem p643651319 : Nat.Prime 643651319 :=
  certified_prime (a:=11) (f:=[(2, 1), (1051, 1), (306209, 1)]) (.cons p2 (.cons p1051 (.cons p306209 .nil))) (by decide +kernel)
private theorem p5149210553 : Nat.Prime 5149210553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (643651319, 1)]) (.cons p2 (.cons p643651319 .nil)) (by decide +kernel)
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p52807 : Nat.Prime 52807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p677 .nil)))) (by decide +kernel)
private theorem p5149210571 : Nat.Prime 5149210571 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (7, 2), (199, 1), (52807, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p199 (.cons p52807 .nil))))) (by decide +kernel)
private theorem row17938 : Covered 17938 17939 :=
  one (certified_pair (j:=17938) (d:=9) p5149210553 p5149210571 (by decide +kernel))
private theorem p20233 : Nat.Prime 20233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p5149784093 : Nat.Prime 5149784093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (197, 1), (20233, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p197 (.cons p20233 .nil))))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p11311 : Nat.Prime 11311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p5149785191 : Nat.Prime 5149785191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (4139, 1), (11311, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4139 (.cons p11311 .nil))))) (by decide +kernel)
private theorem row17939 : Covered 17939 17940 :=
  one (certified_pair (j:=17939) (d:=549) p5149784093 p5149785191 (by decide +kernel))
private theorem p2043793 : Nat.Prime 2043793 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (19, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p83 .nil)))) (by decide +kernel)
private theorem p5150358361 : Nat.Prime 5150358361 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (2043793, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2043793 .nil))))) (by decide +kernel)
private theorem p45178589 : Nat.Prime 45178589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (13, 1), (17, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p17 (.cons p149 .nil))))) (by decide +kernel)
private theorem p5150359147 : Nat.Prime 5150359147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (45178589, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p45178589 .nil)))) (by decide +kernel)
private theorem row17940 : Covered 17940 17941 :=
  one (certified_pair (j:=17940) (d:=393) p5150358361 p5150359147 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p68791 : Nat.Prime 68791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2293 .nil)))) (by decide +kernel)
private theorem p5150932499 : Nat.Prime 5150932499 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (29, 1), (1291, 1), (68791, 1)]) (.cons p2 (.cons p29 (.cons p1291 (.cons p68791 .nil)))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p35023 : Nat.Prime 35023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p449 .nil)))) (by decide +kernel)
private theorem p210139 : Nat.Prime 210139 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (35023, 1)]) (.cons p2 (.cons p3 (.cons p35023 .nil))) (by decide +kernel)
private theorem p840557 : Nat.Prime 840557 :=
  certified_prime (a:=2) (f:=[(2, 2), (210139, 1)]) (.cons p2 (.cons p210139 .nil)) (by decide +kernel)
private theorem p5150933297 : Nat.Prime 5150933297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (383, 1), (840557, 1)]) (.cons p2 (.cons p383 (.cons p840557 .nil))) (by decide +kernel)
private theorem row17941 : Covered 17941 17942 :=
  one (certified_pair (j:=17941) (d:=399) p5150932499 p5150933297 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p4283 : Nat.Prime 4283 :=
  certified_prime (a:=2) (f:=[(2, 1), (2141, 1)]) (.cons p2 (.cons p2141 .nil)) (by decide +kernel)
private theorem p60139 : Nat.Prime 60139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p5151506741 : Nat.Prime 5151506741 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (5, 1), (4283, 1), (60139, 1)]) (.cons p2 (.cons p5 (.cons p4283 (.cons p60139 .nil)))) (by decide +kernel)
private theorem p37313 : Nat.Prime 37313 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p69031 : Nat.Prime 69031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p59 .nil))))) (by decide +kernel)
private theorem p5151507407 : Nat.Prime 5151507407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37313, 1), (69031, 1)]) (.cons p2 (.cons p37313 (.cons p69031 .nil))) (by decide +kernel)
private theorem row17942 : Covered 17942 17943 :=
  one (certified_pair (j:=17942) (d:=333) p5151506741 p5151507407 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p171736039 : Nat.Prime 171736039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (443, 1), (2393, 1)]) (.cons p2 (.cons p3 (.cons p443 (.cons p2393 .nil)))) (by decide +kernel)
private theorem p5152081171 : Nat.Prime 5152081171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (171736039, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p171736039 .nil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p160441 : Nat.Prime 160441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p191 .nil))))) (by decide +kernel)
private theorem p5152081393 : Nat.Prime 5152081393 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 2), (223, 1), (160441, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p160441 .nil)))) (by decide +kernel)
private theorem row17943 : Covered 17943 17944 :=
  one (certified_pair (j:=17943) (d:=111) p5152081171 p5152081393 (by decide +kernel))
private theorem p2357 : Nat.Prime 2357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p31 .nil))) (by decide +kernel)
private theorem p296983 : Nat.Prime 296983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2357 .nil)))) (by decide +kernel)
private theorem p5152655051 : Nat.Prime 5152655051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (347, 1), (296983, 1)]) (.cons p2 (.cons p5 (.cons p347 (.cons p296983 .nil)))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p3833 : Nat.Prime 3833 :=
  certified_prime (a:=3) (f:=[(2, 3), (479, 1)]) (.cons p2 (.cons p479 .nil)) (by decide +kernel)
private theorem p58552909 : Nat.Prime 58552909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (67, 1), (3833, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 (.cons p3833 .nil))))) (by decide +kernel)
private theorem p5152655993 : Nat.Prime 5152655993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (58552909, 1)]) (.cons p2 (.cons p11 (.cons p58552909 .nil))) (by decide +kernel)
private theorem row17944 : Covered 17944 17945 :=
  one (certified_pair (j:=17944) (d:=471) p5152655051 p5152655993 (by decide +kernel))
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p11202673 : Nat.Prime 11202673 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 2), (1381, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1381 .nil)))) (by decide +kernel)
private theorem p5153229581 : Nat.Prime 5153229581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (11202673, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p11202673 .nil)))) (by decide +kernel)
private theorem p3041 : Nat.Prime 3041 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p83116613 : Nat.Prime 83116613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3041, 1), (6833, 1)]) (.cons p2 (.cons p3041 (.cons p6833 .nil))) (by decide +kernel)
private theorem p5153230007 : Nat.Prime 5153230007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (83116613, 1)]) (.cons p2 (.cons p31 (.cons p83116613 .nil))) (by decide +kernel)
private theorem row17945 : Covered 17945 17946 :=
  one (certified_pair (j:=17945) (d:=213) p5153229581 p5153230007 (by decide +kernel))
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p4451 : Nat.Prime 4451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p5153803999 : Nat.Prime 5153803999 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (1451, 1), (4451, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1451 (.cons p4451 .nil)))))) (by decide +kernel)
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p12631873 : Nat.Prime 12631873 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (11, 1), (5981, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5981 .nil)))) (by decide +kernel)
private theorem p429483683 : Nat.Prime 429483683 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (12631873, 1)]) (.cons p2 (.cons p17 (.cons p12631873 .nil))) (by decide +kernel)
private theorem p5153804197 : Nat.Prime 5153804197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (429483683, 1)]) (.cons p2 (.cons p3 (.cons p429483683 .nil))) (by decide +kernel)
private theorem row17946 : Covered 17946 17947 :=
  one (certified_pair (j:=17946) (d:=99) p5153803999 p5153804197 (by decide +kernel))
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p3205459 : Nat.Prime 3205459 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (37, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p4813 .nil)))) (by decide +kernel)
private theorem p1288594519 : Nat.Prime 1288594519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (3205459, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p3205459 .nil)))) (by decide +kernel)
private theorem p5154378077 : Nat.Prime 5154378077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1288594519, 1)]) (.cons p2 (.cons p1288594519 .nil)) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p5154378791 : Nat.Prime 5154378791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (53, 1), (317, 1), (2789, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p53 (.cons p317 (.cons p2789 .nil)))))) (by decide +kernel)
private theorem row17947 : Covered 17947 17948 :=
  one (certified_pair (j:=17947) (d:=357) p5154378077 p5154378791 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p715171 : Nat.Prime 715171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p769 .nil))))) (by decide +kernel)
private theorem p75808127 : Nat.Prime 75808127 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (715171, 1)]) (.cons p2 (.cons p53 (.cons p715171 .nil))) (by decide +kernel)
private theorem p5154952637 : Nat.Prime 5154952637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (75808127, 1)]) (.cons p2 (.cons p17 (.cons p75808127 .nil))) (by decide +kernel)
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p1035547 : Nat.Prime 1035547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (1613, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p5154952967 : Nat.Prime 5154952967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (131, 1), (1035547, 1)]) (.cons p2 (.cons p19 (.cons p131 (.cons p1035547 .nil)))) (by decide +kernel)
private theorem row17948 : Covered 17948 17949 :=
  one (certified_pair (j:=17948) (d:=165) p5154952637 p5154952967 (by decide +kernel))
private theorem p198259 : Nat.Prime 198259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (173, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p191 .nil)))) (by decide +kernel)
private theorem p5155527037 : Nat.Prime 5155527037 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (197, 1), (198259, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p197 (.cons p198259 .nil))))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p5155527367 : Nat.Prime 5155527367 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 6), (11, 1), (521, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p521 (.cons p617 .nil))))) (by decide +kernel)
private theorem row17949 : Covered 17949 17950 :=
  one (certified_pair (j:=17949) (d:=165) p5155527037 p5155527367 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p28591 : Nat.Prime 28591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p953 .nil)))) (by decide +kernel)
private theorem p5156100941 : Nat.Prime 5156100941 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (71, 1), (127, 1), (28591, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p127 (.cons p28591 .nil))))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p18521 : Nat.Prime 18521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p463 .nil))) (by decide +kernel)
private theorem p1259429 : Nat.Prime 1259429 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (18521, 1)]) (.cons p2 (.cons p17 (.cons p18521 .nil))) (by decide +kernel)
private theorem p5156102327 : Nat.Prime 5156102327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (89, 1), (1259429, 1)]) (.cons p2 (.cons p23 (.cons p89 (.cons p1259429 .nil)))) (by decide +kernel)
private theorem row17950 : Covered 17950 17951 :=
  one (certified_pair (j:=17950) (d:=693) p5156100941 p5156102327 (by decide +kernel))
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p4476281 : Nat.Prime 4476281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (47, 1), (2381, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p2381 .nil)))) (by decide +kernel)
private theorem p322292233 : Nat.Prime 322292233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (4476281, 1)]) (.cons p2 (.cons p3 (.cons p4476281 .nil))) (by decide +kernel)
private theorem p5156675729 : Nat.Prime 5156675729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (322292233, 1)]) (.cons p2 (.cons p322292233 .nil)) (by decide +kernel)
private theorem p339389 : Nat.Prime 339389 :=
  certified_prime (a:=10) (f:=[(2, 2), (7, 1), (17, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p5156676467 : Nat.Prime 5156676467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (107, 1), (339389, 1)]) (.cons p2 (.cons p71 (.cons p107 (.cons p339389 .nil)))) (by decide +kernel)
private theorem row17951 : Covered 17951 17952 :=
  one (certified_pair (j:=17951) (d:=369) p5156675729 p5156676467 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p5157249841 : Nat.Prime 5157249841 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (47, 1), (257, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p257 (.cons p593 .nil)))))) (by decide +kernel)
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p33427 : Nat.Prime 33427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (619, 1)]) (.cons p2 (.cons p3 (.cons p619 .nil))) (by decide +kernel)
private theorem p66118607 : Nat.Prime 66118607 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (43, 1), (33427, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p33427 .nil)))) (by decide +kernel)
private theorem p5157251347 : Nat.Prime 5157251347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (66118607, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p66118607 .nil)))) (by decide +kernel)
private theorem row17952 : Covered 17952 17953 :=
  one (certified_pair (j:=17952) (d:=753) p5157249841 p5157251347 (by decide +kernel))
private theorem p710053 : Nat.Prime 710053 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 1), (7, 1), (79, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p107 .nil))))) (by decide +kernel)
private theorem p5157824993 : Nat.Prime 5157824993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (227, 1), (710053, 1)]) (.cons p2 (.cons p227 (.cons p710053 .nil))) (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p73421 : Nat.Prime 73421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3671, 1)]) (.cons p2 (.cons p5 (.cons p3671 .nil))) (by decide +kernel)
private theorem p5157825251 : Nat.Prime 5157825251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (281, 1), (73421, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p73421 .nil)))) (by decide +kernel)
private theorem row17953 : Covered 17953 17954 :=
  one (certified_pair (j:=17953) (d:=129) p5157824993 p5157825251 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p40283 : Nat.Prime 40283 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1831, 1)]) (.cons p2 (.cons p11 (.cons p1831 .nil))) (by decide +kernel)
private theorem p5158399283 : Nat.Prime 5158399283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (1489, 1), (40283, 1)]) (.cons p2 (.cons p43 (.cons p1489 (.cons p40283 .nil)))) (by decide +kernel)
private theorem p64480001 : Nat.Prime 64480001 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 4), (13, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5158400081 : Nat.Prime 5158400081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (64480001, 1)]) (.cons p2 (.cons p5 (.cons p64480001 .nil))) (by decide +kernel)
private theorem row17954 : Covered 17954 17955 :=
  one (certified_pair (j:=17954) (d:=399) p5158399283 p5158400081 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5158973929 : Nat.Prime 5158973929 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (137, 1), (617, 1), (2543, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p617 (.cons p2543 .nil))))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p7759 : Nat.Prime 7759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p5158974619 : Nat.Prime 5158974619 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (1759, 1), (7759, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1759 (.cons p7759 .nil))))) (by decide +kernel)
private theorem row17955 : Covered 17955 17956 :=
  one (certified_pair (j:=17955) (d:=345) p5158973929 p5158974619 (by decide +kernel))
private theorem p41381 : Nat.Prime 41381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2069, 1)]) (.cons p2 (.cons p5 (.cons p2069 .nil))) (by decide +kernel)
private theorem p42291383 : Nat.Prime 42291383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (73, 1), (41381, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p41381 .nil)))) (by decide +kernel)
private theorem p5159548727 : Nat.Prime 5159548727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (42291383, 1)]) (.cons p2 (.cons p61 (.cons p42291383 .nil))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p2905151 : Nat.Prime 2905151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (97, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p599 .nil)))) (by decide +kernel)
private theorem p5810303 : Nat.Prime 5810303 :=
  certified_prime (a:=5) (f:=[(2, 1), (2905151, 1)]) (.cons p2 (.cons p2905151 .nil)) (by decide +kernel)
private theorem p1289887267 : Nat.Prime 1289887267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (5810303, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p5810303 .nil)))) (by decide +kernel)
private theorem p5159549069 : Nat.Prime 5159549069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1289887267, 1)]) (.cons p2 (.cons p1289887267 .nil)) (by decide +kernel)
private theorem row17956 : Covered 17956 17957 :=
  one (certified_pair (j:=17956) (d:=171) p5159548727 p5159549069 (by decide +kernel))
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p516012313 : Nat.Prime 516012313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (263, 1), (2819, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p263 (.cons p2819 .nil))))) (by decide +kernel)
private theorem p5160123131 : Nat.Prime 5160123131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (516012313, 1)]) (.cons p2 (.cons p5 (.cons p516012313 .nil))) (by decide +kernel)
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p36551 : Nat.Prime 36551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5160123977 : Nat.Prime 5160123977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (2521, 1), (36551, 1)]) (.cons p2 (.cons p7 (.cons p2521 (.cons p36551 .nil)))) (by decide +kernel)
private theorem row17957 : Covered 17957 17958 :=
  one (certified_pair (j:=17957) (d:=423) p5160123131 p5160123977 (by decide +kernel))
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p403621 : Nat.Prime 403621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (31, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p5160698107 : Nat.Prime 5160698107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (2131, 1), (403621, 1)]) (.cons p2 (.cons p3 (.cons p2131 (.cons p403621 .nil)))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5160698377 : Nat.Prime 5160698377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (59, 1), (433, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p59 (.cons p433 (.cons p443 .nil)))))) (by decide +kernel)
private theorem row17958 : Covered 17958 17959 :=
  one (certified_pair (j:=17958) (d:=135) p5160698107 p5160698377 (by decide +kernel))
private theorem p193451 : Nat.Prime 193451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (53, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p73 .nil)))) (by decide +kernel)
private theorem p44493731 : Nat.Prime 44493731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (193451, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p193451 .nil)))) (by decide +kernel)
private theorem p5161272797 : Nat.Prime 5161272797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (44493731, 1)]) (.cons p2 (.cons p29 (.cons p44493731 .nil))) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p37897 : Nat.Prime 37897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p1579 .nil))) (by decide +kernel)
private theorem p1061117 : Nat.Prime 1061117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37897, 1)]) (.cons p2 (.cons p7 (.cons p37897 .nil))) (by decide +kernel)
private theorem p135822977 : Nat.Prime 135822977 :=
  certified_prime (a:=3) (f:=[(2, 7), (1061117, 1)]) (.cons p2 (.cons p1061117 .nil)) (by decide +kernel)
private theorem p5161273127 : Nat.Prime 5161273127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (135822977, 1)]) (.cons p2 (.cons p19 (.cons p135822977 .nil))) (by decide +kernel)
private theorem row17959 : Covered 17959 17960 :=
  one (certified_pair (j:=17959) (d:=165) p5161272797 p5161273127 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p29429 : Nat.Prime 29429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1051, 1)]) (.cons p2 (.cons p7 (.cons p1051 .nil))) (by decide +kernel)
private theorem p5161846601 : Nat.Prime 5161846601 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 2), (877, 1), (29429, 1)]) (.cons p2 (.cons p5 (.cons p877 (.cons p29429 .nil)))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p865211 : Nat.Prime 865211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (2791, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p5161848827 : Nat.Prime 5161848827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (157, 1), (865211, 1)]) (.cons p2 (.cons p19 (.cons p157 (.cons p865211 .nil)))) (by decide +kernel)
private theorem row17960 : Covered 17960 17961 :=
  one (certified_pair (j:=17960) (d:=1113) p5161846601 p5161848827 (by decide +kernel))
private theorem p60017 : Nat.Prime 60017 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p5162422273 : Nat.Prime 5162422273 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 12), (3, 1), (7, 1), (60017, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p60017 .nil)))) (by decide +kernel)
private theorem p3181 : Nat.Prime 3181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p19087 : Nat.Prime 19087 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 1), (3181, 1)]) (.cons p2 (.cons p3 (.cons p3181 .nil))) (by decide +kernel)
private theorem p860403787 : Nat.Prime 860403787 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (11, 1), (683, 1), (19087, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p683 (.cons p19087 .nil))))) (by decide +kernel)
private theorem p5162422723 : Nat.Prime 5162422723 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (860403787, 1)]) (.cons p2 (.cons p3 (.cons p860403787 .nil))) (by decide +kernel)
private theorem row17961 : Covered 17961 17962 :=
  one (certified_pair (j:=17961) (d:=225) p5162422273 p5162422723 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p167521 : Nat.Prime 167521 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 .nil)))) (by decide +kernel)
private theorem p5162997221 : Nat.Prime 5162997221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (67, 1), (167521, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p67 (.cons p167521 .nil))))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p5099 : Nat.Prime 5099 :=
  certified_prime (a:=2) (f:=[(2, 1), (2549, 1)]) (.cons p2 (.cons p2549 .nil)) (by decide +kernel)
private theorem p71387 : Nat.Prime 71387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (5099, 1)]) (.cons p2 (.cons p7 (.cons p5099 .nil))) (by decide +kernel)
private theorem p1284967 : Nat.Prime 1284967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71387, 1)]) (.cons p2 (.cons p3 (.cons p71387 .nil))) (by decide +kernel)
private theorem p5162997407 : Nat.Prime 5162997407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (41, 1), (1284967, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p1284967 .nil)))) (by decide +kernel)
private theorem row17962 : Covered 17962 17963 :=
  one (certified_pair (j:=17962) (d:=93) p5162997221 p5162997407 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p42961 : Nat.Prime 42961 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p2062129 : Nat.Prime 2062129 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (42961, 1)]) (.cons p2 (.cons p3 (.cons p42961 .nil))) (by decide +kernel)
private theorem p8248517 : Nat.Prime 8248517 :=
  certified_prime (a:=2) (f:=[(2, 2), (2062129, 1)]) (.cons p2 (.cons p2062129 .nil)) (by decide +kernel)
private theorem p5163571643 : Nat.Prime 5163571643 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (313, 1), (8248517, 1)]) (.cons p2 (.cons p313 (.cons p8248517 .nil))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p4919 : Nat.Prime 4919 :=
  certified_prime (a:=13) (f:=[(2, 1), (2459, 1)]) (.cons p2 (.cons p2459 .nil)) (by decide +kernel)
private theorem p5163572681 : Nat.Prime 5163572681 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (5, 1), (7, 1), (23, 1), (163, 1), (4919, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p163 (.cons p4919 .nil)))))) (by decide +kernel)
private theorem row17963 : Covered 17963 17964 :=
  one (certified_pair (j:=17963) (d:=519) p5163571643 p5163572681 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p17627 : Nat.Prime 17627 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1259, 1)]) (.cons p2 (.cons p7 (.cons p1259 .nil))) (by decide +kernel)
private theorem p5164146937 : Nat.Prime 5164146937 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (13, 1), (313, 1), (17627, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p313 (.cons p17627 .nil))))) (by decide +kernel)
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p14344853 : Nat.Prime 14344853 :=
  certified_prime (a:=2) (f:=[(2, 2), (599, 1), (5987, 1)]) (.cons p2 (.cons p599 (.cons p5987 .nil))) (by decide +kernel)
private theorem p86069119 : Nat.Prime 86069119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (14344853, 1)]) (.cons p2 (.cons p3 (.cons p14344853 .nil))) (by decide +kernel)
private theorem p860691191 : Nat.Prime 860691191 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (86069119, 1)]) (.cons p2 (.cons p5 (.cons p86069119 .nil))) (by decide +kernel)
private theorem p5164147147 : Nat.Prime 5164147147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (860691191, 1)]) (.cons p2 (.cons p3 (.cons p860691191 .nil))) (by decide +kernel)
private theorem row17964 : Covered 17964 17965 :=
  one (certified_pair (j:=17964) (d:=105) p5164146937 p5164147147 (by decide +kernel))
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p33978433 : Nat.Prime 33978433 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (37, 1), (4783, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p4783 .nil)))) (by decide +kernel)
private theorem p2582360909 : Nat.Prime 2582360909 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (33978433, 1)]) (.cons p2 (.cons p19 (.cons p33978433 .nil))) (by decide +kernel)
private theorem p5164721819 : Nat.Prime 5164721819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2582360909, 1)]) (.cons p2 (.cons p2582360909 .nil)) (by decide +kernel)
private theorem p319441 : Nat.Prime 319441 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5164722089 : Nat.Prime 5164722089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (47, 1), (319441, 1)]) (.cons p2 (.cons p43 (.cons p47 (.cons p319441 .nil)))) (by decide +kernel)
private theorem row17965 : Covered 17965 17966 :=
  one (certified_pair (j:=17965) (d:=135) p5164721819 p5164722089 (by decide +kernel))
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p2582648429 : Nat.Prime 2582648429 :=
  certified_prime (a:=2) (f:=[(2, 2), (263, 1), (271, 1), (9059, 1)]) (.cons p2 (.cons p263 (.cons p271 (.cons p9059 .nil)))) (by decide +kernel)
private theorem p5165296859 : Nat.Prime 5165296859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2582648429, 1)]) (.cons p2 (.cons p2582648429 .nil)) (by decide +kernel)
private theorem p3911 : Nat.Prime 3911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p219017 : Nat.Prime 219017 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (3911, 1)]) (.cons p2 (.cons p7 (.cons p3911 .nil))) (by decide +kernel)
private theorem p645662117 : Nat.Prime 645662117 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (67, 1), (219017, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p219017 .nil)))) (by decide +kernel)
private theorem p5165296937 : Nat.Prime 5165296937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (645662117, 1)]) (.cons p2 (.cons p645662117 .nil)) (by decide +kernel)
private theorem row17966 : Covered 17966 17967 :=
  one (certified_pair (j:=17966) (d:=39) p5165296859 p5165296937 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p230393 : Nat.Prime 230393 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (929, 1)]) (.cons p2 (.cons p31 (.cons p929 .nil))) (by decide +kernel)
private theorem p5165871847 : Nat.Prime 5165871847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (101, 1), (230393, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p101 (.cons p230393 .nil))))) (by decide +kernel)
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p12487 : Nat.Prime 12487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2081, 1)]) (.cons p2 (.cons p3 (.cons p2081 .nil))) (by decide +kernel)
private theorem p5165871901 : Nat.Prime 5165871901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (197, 1), (12487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p197 (.cons p12487 .nil)))))) (by decide +kernel)
private theorem row17967 : Covered 17967 17968 :=
  one (certified_pair (j:=17967) (d:=27) p5165871847 p5165871901 (by decide +kernel))
private theorem p84913 : Nat.Prime 84913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5166446573 : Nat.Prime 5166446573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (53, 1), (84913, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p53 (.cons p84913 .nil))))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p134333 : Nat.Prime 134333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (43, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p71 .nil)))) (by decide +kernel)
private theorem p516644719 : Nat.Prime 516644719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (641, 1), (134333, 1)]) (.cons p2 (.cons p3 (.cons p641 (.cons p134333 .nil)))) (by decide +kernel)
private theorem p5166447191 : Nat.Prime 5166447191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (516644719, 1)]) (.cons p2 (.cons p5 (.cons p516644719 .nil))) (by decide +kernel)
private theorem row17968 : Covered 17968 17969 :=
  one (certified_pair (j:=17968) (d:=309) p5166446573 p5166447191 (by decide +kernel))
private theorem p1927993 : Nat.Prime 1927993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (67, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 (.cons p109 .nil))))) (by decide +kernel)
private theorem p5167021241 : Nat.Prime 5167021241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (67, 1), (1927993, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p1927993 .nil)))) (by decide +kernel)
private theorem p5167022603 : Nat.Prime 5167022603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (19, 2), (60139, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p60139 .nil))))) (by decide +kernel)
private theorem row17969 : Covered 17969 17970 :=
  one (certified_pair (j:=17969) (d:=681) p5167021241 p5167022603 (by decide +kernel))
private theorem p22193 : Nat.Prime 22193 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (73, 1)]) (.cons p2 (.cons p19 (.cons p73 .nil))) (by decide +kernel)
private theorem p5858953 : Nat.Prime 5858953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (22193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p22193 .nil)))) (by decide +kernel)
private theorem p5167596547 : Nat.Prime 5167596547 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (5858953, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5858953 .nil)))) (by decide +kernel)
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p5167597441 : Nat.Prime 5167597441 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 7), (3, 1), (5, 1), (17, 2), (67, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 (.cons p139 .nil)))))) (by decide +kernel)
private theorem row17970 : Covered 17970 17971 :=
  one (certified_pair (j:=17970) (d:=447) p5167596547 p5167597441 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p6451 : Nat.Prime 6451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p38707 : Nat.Prime 38707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6451, 1)]) (.cons p2 (.cons p3 (.cons p6451 .nil))) (by decide +kernel)
private theorem p387071 : Nat.Prime 387071 :=
  certified_prime (a:=22) (f:=[(2, 1), (5, 1), (38707, 1)]) (.cons p2 (.cons p5 (.cons p38707 .nil))) (by decide +kernel)
private theorem p5168171993 : Nat.Prime 5168171993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1669, 1), (387071, 1)]) (.cons p2 (.cons p1669 (.cons p387071 .nil))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p6509033 : Nat.Prime 6509033 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1), (2029, 1)]) (.cons p2 (.cons p401 (.cons p2029 .nil))) (by decide +kernel)
private theorem p5168172203 : Nat.Prime 5168172203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (397, 1), (6509033, 1)]) (.cons p2 (.cons p397 (.cons p6509033 .nil))) (by decide +kernel)
private theorem row17971 : Covered 17971 17972 :=
  one (certified_pair (j:=17971) (d:=105) p5168171993 p5168172203 (by decide +kernel))
private theorem p123601 : Nat.Prime 123601 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p5168746619 : Nat.Prime 5168746619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (103, 1), (123601, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p103 (.cons p123601 .nil))))) (by decide +kernel)
private theorem p188861 : Nat.Prime 188861 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 (.cons p71 .nil))))) (by decide +kernel)
private theorem p5168747849 : Nat.Prime 5168747849 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (11, 1), (311, 1), (188861, 1)]) (.cons p2 (.cons p11 (.cons p311 (.cons p188861 .nil)))) (by decide +kernel)
private theorem row17972 : Covered 17972 17973 :=
  one (certified_pair (j:=17972) (d:=615) p5168746619 p5168747849 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p2322247 : Nat.Prime 2322247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (349, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p1109 .nil)))) (by decide +kernel)
private theorem p5169321823 : Nat.Prime 5169321823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (2322247, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p2322247 .nil))))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p21101 : Nat.Prime 21101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p5169322981 : Nat.Prime 5169322981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1361, 1), (21101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1361 (.cons p21101 .nil))))) (by decide +kernel)
private theorem row17973 : Covered 17973 17974 :=
  one (certified_pair (j:=17973) (d:=579) p5169321823 p5169322981 (by decide +kernel))
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p35509 : Nat.Prime 35509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p269 .nil)))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p18199 : Nat.Prime 18199 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p72797 : Nat.Prime 72797 :=
  certified_prime (a:=2) (f:=[(2, 2), (18199, 1)]) (.cons p2 (.cons p18199 .nil)) (by decide +kernel)
private theorem p5169897347 : Nat.Prime 5169897347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (35509, 1), (72797, 1)]) (.cons p2 (.cons p35509 (.cons p72797 .nil))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p34729 : Nat.Prime 34729 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p1447 .nil))) (by decide +kernel)
private theorem p5169897857 : Nat.Prime 5169897857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (1163, 1), (34729, 1)]) (.cons p2 (.cons p1163 (.cons p34729 .nil))) (by decide +kernel)
private theorem row17974 : Covered 17974 17975 :=
  one (certified_pair (j:=17974) (d:=255) p5169897347 p5169897857 (by decide +kernel))
private theorem p9232987 : Nat.Prime 9232987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (367, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 (.cons p599 .nil))))) (by decide +kernel)
private theorem p92329871 : Nat.Prime 92329871 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (9232987, 1)]) (.cons p2 (.cons p5 (.cons p9232987 .nil))) (by decide +kernel)
private theorem p5170472777 : Nat.Prime 5170472777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (92329871, 1)]) (.cons p2 (.cons p7 (.cons p92329871 .nil))) (by decide +kernel)
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p13049 : Nat.Prime 13049 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (233, 1)]) (.cons p2 (.cons p7 (.cons p233 .nil))) (by decide +kernel)
private theorem p26099 : Nat.Prime 26099 :=
  certified_prime (a:=2) (f:=[(2, 1), (13049, 1)]) (.cons p2 (.cons p13049 .nil)) (by decide +kernel)
private theorem p5170472891 : Nat.Prime 5170472891 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (11, 1), (1801, 1), (26099, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1801 (.cons p26099 .nil))))) (by decide +kernel)
private theorem row17975 : Covered 17975 17976 :=
  one (certified_pair (j:=17975) (d:=57) p5170472777 p5170472891 (by decide +kernel))
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p5171048059 : Nat.Prime 5171048059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (1129, 1), (2393, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p1129 (.cons p2393 .nil)))))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p76649 : Nat.Prime 76649 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p5171048137 : Nat.Prime 5171048137 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (937, 1), (76649, 1)]) (.cons p2 (.cons p3 (.cons p937 (.cons p76649 .nil)))) (by decide +kernel)
private theorem row17976 : Covered 17976 17977 :=
  one (certified_pair (j:=17976) (d:=39) p5171048059 p5171048137 (by decide +kernel))
private theorem p806051 : Nat.Prime 806051 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (7, 3), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5171623217 : Nat.Prime 5171623217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (401, 1), (806051, 1)]) (.cons p2 (.cons p401 (.cons p806051 .nil))) (by decide +kernel)
private theorem p157049 : Nat.Prime 157049 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (293, 1)]) (.cons p2 (.cons p67 (.cons p293 .nil))) (by decide +kernel)
private theorem p5171623571 : Nat.Prime 5171623571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (89, 1), (157049, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p89 (.cons p157049 .nil))))) (by decide +kernel)
private theorem row17977 : Covered 17977 17978 :=
  one (certified_pair (j:=17977) (d:=177) p5171623217 p5171623571 (by decide +kernel))
private theorem p33223 : Nat.Prime 33223 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7, 2), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 .nil)))) (by decide +kernel)
private theorem p132893 : Nat.Prime 132893 :=
  certified_prime (a:=2) (f:=[(2, 2), (33223, 1)]) (.cons p2 (.cons p33223 .nil)) (by decide +kernel)
private theorem p1860503 : Nat.Prime 1860503 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (132893, 1)]) (.cons p2 (.cons p7 (.cons p132893 .nil))) (by decide +kernel)
private theorem p5172198341 : Nat.Prime 5172198341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (139, 1), (1860503, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p1860503 .nil)))) (by decide +kernel)
private theorem p905497 : Nat.Prime 905497 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (29, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1301 .nil)))) (by decide +kernel)
private theorem p21731929 : Nat.Prime 21731929 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (905497, 1)]) (.cons p2 (.cons p3 (.cons p905497 .nil))) (by decide +kernel)
private theorem p5172199103 : Nat.Prime 5172199103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (21731929, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p21731929 .nil)))) (by decide +kernel)
private theorem row17978 : Covered 17978 17979 :=
  one (certified_pair (j:=17978) (d:=381) p5172198341 p5172199103 (by decide +kernel))
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p19861 : Nat.Prime 19861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p317777 : Nat.Prime 317777 :=
  certified_prime (a:=3) (f:=[(2, 4), (19861, 1)]) (.cons p2 (.cons p19861 .nil)) (by decide +kernel)
private theorem p5172774007 : Nat.Prime 5172774007 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (2713, 1), (317777, 1)]) (.cons p2 (.cons p3 (.cons p2713 (.cons p317777 .nil)))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p5172774157 : Nat.Prime 5172774157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (1019, 1), (4273, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1019 (.cons p4273 .nil))))) (by decide +kernel)
private theorem row17979 : Covered 17979 17980 :=
  one (certified_pair (j:=17979) (d:=75) p5172774007 p5172774157 (by decide +kernel))
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p13542799 : Nat.Prime 13542799 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (1009, 1), (2237, 1)]) (.cons p2 (.cons p3 (.cons p1009 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p5173349219 : Nat.Prime 5173349219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (191, 1), (13542799, 1)]) (.cons p2 (.cons p191 (.cons p13542799 .nil))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1430683 : Nat.Prime 1430683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p409 .nil))))) (by decide +kernel)
private theorem p5173349729 : Nat.Prime 5173349729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (113, 1), (1430683, 1)]) (.cons p2 (.cons p113 (.cons p1430683 .nil))) (by decide +kernel)
private theorem row17980 : Covered 17980 17981 :=
  one (certified_pair (j:=17980) (d:=255) p5173349219 p5173349729 (by decide +kernel))
private theorem p4936951 : Nat.Prime 4936951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (5, 2), (23, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p5173924649 : Nat.Prime 5173924649 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (131, 1), (4936951, 1)]) (.cons p2 (.cons p131 (.cons p4936951 .nil))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p11705713 : Nat.Prime 11705713 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (23, 2), (461, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p461 .nil)))) (by decide +kernel)
private theorem p5173925147 : Nat.Prime 5173925147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (11705713, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p11705713 .nil)))) (by decide +kernel)
private theorem row17981 : Covered 17981 17982 :=
  one (certified_pair (j:=17981) (d:=249) p5173924649 p5173925147 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p11987 : Nat.Prime 11987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p13 (.cons p461 .nil))) (by decide +kernel)
private theorem p41067463 : Nat.Prime 41067463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (571, 1), (11987, 1)]) (.cons p2 (.cons p3 (.cons p571 (.cons p11987 .nil)))) (by decide +kernel)
private theorem p5174500339 : Nat.Prime 5174500339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (41067463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41067463 .nil)))) (by decide +kernel)
private theorem p107802091 : Nat.Prime 107802091 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 5), (5, 1), (11, 1), (37, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p109 .nil)))))) (by decide +kernel)
private theorem p5174500369 : Nat.Prime 5174500369 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (107802091, 1)]) (.cons p2 (.cons p3 (.cons p107802091 .nil))) (by decide +kernel)
private theorem row17982 : Covered 17982 17983 :=
  one (certified_pair (j:=17982) (d:=15) p5174500339 p5174500369 (by decide +kernel))
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p47143 : Nat.Prime 47143 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p5175075683 : Nat.Prime 5175075683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (7841, 1), (47143, 1)]) (.cons p2 (.cons p7 (.cons p7841 (.cons p47143 .nil)))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p13763 : Nat.Prime 13763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (983, 1)]) (.cons p2 (.cons p7 (.cons p983 .nil))) (by decide +kernel)
private theorem p27527 : Nat.Prime 27527 :=
  certified_prime (a:=5) (f:=[(2, 1), (13763, 1)]) (.cons p2 (.cons p13763 .nil)) (by decide +kernel)
private theorem p5175076001 : Nat.Prime 5175076001 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 3), (47, 1), (27527, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p27527 .nil)))) (by decide +kernel)
private theorem row17983 : Covered 17983 17984 :=
  one (certified_pair (j:=17983) (d:=159) p5175075683 p5175076001 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p92422331 : Nat.Prime 92422331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (11, 1), (13, 1), (1319, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p1319 .nil)))))) (by decide +kernel)
private theorem p5175650537 : Nat.Prime 5175650537 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (92422331, 1)]) (.cons p2 (.cons p7 (.cons p92422331 .nil))) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p3449 : Nat.Prime 3449 :=
  certified_prime (a:=3) (f:=[(2, 3), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p646956523 : Nat.Prime 646956523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (613, 1), (3449, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p613 (.cons p3449 .nil))))) (by decide +kernel)
private theorem p2587826093 : Nat.Prime 2587826093 :=
  certified_prime (a:=2) (f:=[(2, 2), (646956523, 1)]) (.cons p2 (.cons p646956523 .nil)) (by decide +kernel)
private theorem p5175652187 : Nat.Prime 5175652187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2587826093, 1)]) (.cons p2 (.cons p2587826093 .nil)) (by decide +kernel)
private theorem row17984 : Covered 17984 17985 :=
  one (certified_pair (j:=17984) (d:=825) p5175650537 p5175652187 (by decide +kernel))
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p5176226719 : Nat.Prime 5176226719 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 2), (13, 1), (3541, 1), (6247, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3541 (.cons p6247 .nil))))) (by decide +kernel)
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p5176227109 : Nat.Prime 5176227109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (31, 1), (409, 1), (2617, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p409 (.cons p2617 .nil)))))) (by decide +kernel)
private theorem row17985 : Covered 17985 17986 :=
  one (certified_pair (j:=17985) (d:=195) p5176226719 p5176227109 (by decide +kernel))
private theorem p33049 : Nat.Prime 33049 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 5), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p727079 : Nat.Prime 727079 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (33049, 1)]) (.cons p2 (.cons p11 (.cons p33049 .nil))) (by decide +kernel)
private theorem p2588401241 : Nat.Prime 2588401241 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (89, 1), (727079, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p727079 .nil)))) (by decide +kernel)
private theorem p5176802483 : Nat.Prime 5176802483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2588401241, 1)]) (.cons p2 (.cons p2588401241 .nil)) (by decide +kernel)
private theorem p17791 : Nat.Prime 17791 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p593 .nil)))) (by decide +kernel)
private theorem p106747 : Nat.Prime 106747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17791, 1)]) (.cons p2 (.cons p3 (.cons p17791 .nil))) (by decide +kernel)
private theorem p5176802513 : Nat.Prime 5176802513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (433, 1), (106747, 1)]) (.cons p2 (.cons p7 (.cons p433 (.cons p106747 .nil)))) (by decide +kernel)
private theorem row17986 : Covered 17986 17987 :=
  one (certified_pair (j:=17986) (d:=15) p5176802483 p5176802513 (by decide +kernel))
private theorem p12037 : Nat.Prime 12037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p72223 : Nat.Prime 72223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12037, 1)]) (.cons p2 (.cons p3 (.cons p12037 .nil))) (by decide +kernel)
private theorem p5177377979 : Nat.Prime 5177377979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (73, 1), (491, 1), (72223, 1)]) (.cons p2 (.cons p73 (.cons p491 (.cons p72223 .nil)))) (by decide +kernel)
private theorem p5177378249 : Nat.Prime 5177378249 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (7, 1), (19, 2), (47, 1), (5449, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p47 (.cons p5449 .nil))))) (by decide +kernel)
private theorem row17987 : Covered 17987 17988 :=
  one (certified_pair (j:=17987) (d:=135) p5177377979 p5177378249 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p5177953621 : Nat.Prime 5177953621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (571, 1), (2399, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p571 (.cons p2399 .nil)))))) (by decide +kernel)
private theorem p484283 : Nat.Prime 484283 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (73, 1), (107, 1)]) (.cons p2 (.cons p31 (.cons p73 (.cons p107 .nil)))) (by decide +kernel)
private theorem p78453847 : Nat.Prime 78453847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (484283, 1)]) (.cons p2 (.cons p3 (.cons p484283 .nil))) (by decide +kernel)
private theorem p5177953903 : Nat.Prime 5177953903 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (78453847, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p78453847 .nil)))) (by decide +kernel)
private theorem row17988 : Covered 17988 17989 :=
  one (certified_pair (j:=17988) (d:=141) p5177953621 p5177953903 (by decide +kernel))
private theorem p49877 : Nat.Prime 49877 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (337, 1)]) (.cons p2 (.cons p37 (.cons p337 .nil))) (by decide +kernel)
private theorem p51913 : Nat.Prime 51913 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p5178529403 : Nat.Prime 5178529403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (49877, 1), (51913, 1)]) (.cons p2 (.cons p49877 (.cons p51913 .nil))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p16421 : Nat.Prime 16421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p821 .nil))) (by decide +kernel)
private theorem p1773469 : Nat.Prime 1773469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (16421, 1)]) (.cons p2 (.cons p3 (.cons p16421 .nil))) (by decide +kernel)
private theorem p5178529481 : Nat.Prime 5178529481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (73, 1), (1773469, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p1773469 .nil)))) (by decide +kernel)
private theorem row17989 : Covered 17989 17990 :=
  one (certified_pair (j:=17989) (d:=39) p5178529403 p5178529481 (by decide +kernel))
private theorem p46153 : Nat.Prime 46153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p5179105049 : Nat.Prime 5179105049 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 2), (83, 1), (46153, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p46153 .nil)))) (by decide +kernel)
private theorem p6491 : Nat.Prime 6491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p59 .nil)))) (by decide +kernel)
private theorem p363497 : Nat.Prime 363497 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (6491, 1)]) (.cons p2 (.cons p7 (.cons p6491 .nil))) (by decide +kernel)
private theorem p2589552629 : Nat.Prime 2589552629 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (137, 1), (363497, 1)]) (.cons p2 (.cons p13 (.cons p137 (.cons p363497 .nil)))) (by decide +kernel)
private theorem p5179105259 : Nat.Prime 5179105259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2589552629, 1)]) (.cons p2 (.cons p2589552629 .nil)) (by decide +kernel)
private theorem row17990 : Covered 17990 17991 :=
  one (certified_pair (j:=17990) (d:=105) p5179105049 p5179105259 (by decide +kernel))
private theorem p5179680769 : Nat.Prime 5179680769 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 11), (3, 1), (17, 1), (101, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p101 (.cons p491 .nil))))) (by decide +kernel)
private theorem p7378463 : Nat.Prime 7378463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (71, 1), (571, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71 (.cons p571 .nil))))) (by decide +kernel)
private theorem p5179681027 : Nat.Prime 5179681027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (7378463, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p7378463 .nil)))) (by decide +kernel)
private theorem row17991 : Covered 17991 17992 :=
  one (certified_pair (j:=17991) (d:=129) p5179680769 p5179681027 (by decide +kernel))
private theorem p12497 : Nat.Prime 12497 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p60235541 : Nat.Prime 60235541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (241, 1), (12497, 1)]) (.cons p2 (.cons p5 (.cons p241 (.cons p12497 .nil)))) (by decide +kernel)
private theorem p5180256527 : Nat.Prime 5180256527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (60235541, 1)]) (.cons p2 (.cons p43 (.cons p60235541 .nil))) (by decide +kernel)
private theorem p17987 : Nat.Prime 17987 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (23, 2)]) (.cons p2 (.cons p17 (.cons p23 .nil))) (by decide +kernel)
private theorem p6475321 : Nat.Prime 6475321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17987, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17987 .nil)))) (by decide +kernel)
private theorem p259012841 : Nat.Prime 259012841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (6475321, 1)]) (.cons p2 (.cons p5 (.cons p6475321 .nil))) (by decide +kernel)
private theorem p5180256821 : Nat.Prime 5180256821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (259012841, 1)]) (.cons p2 (.cons p5 (.cons p259012841 .nil))) (by decide +kernel)
private theorem row17992 : Covered 17992 17993 :=
  one (certified_pair (j:=17992) (d:=147) p5180256527 p5180256821 (by decide +kernel))
private theorem p25149671 : Nat.Prime 25149671 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (29, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p29 (.cons p953 .nil)))))) (by decide +kernel)
private theorem p5180832227 : Nat.Prime 5180832227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (103, 1), (25149671, 1)]) (.cons p2 (.cons p103 (.cons p25149671 .nil))) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p5180832737 : Nat.Prime 5180832737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (373, 1), (421, 1), (1031, 1)]) (.cons p2 (.cons p373 (.cons p421 (.cons p1031 .nil)))) (by decide +kernel)
private theorem row17993 : Covered 17993 17994 :=
  one (certified_pair (j:=17993) (d:=255) p5180832227 p5180832737 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2467337 : Nat.Prime 2467337 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1), (1723, 1)]) (.cons p2 (.cons p179 (.cons p1723 .nil))) (by decide +kernel)
private theorem p123366851 : Nat.Prime 123366851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (2467337, 1)]) (.cons p2 (.cons p5 (.cons p2467337 .nil))) (by decide +kernel)
private theorem p5181407743 : Nat.Prime 5181407743 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (123366851, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p123366851 .nil)))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p5757121 : Nat.Prime 5757121 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (5, 1), (1999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1999 .nil)))) (by decide +kernel)
private theorem p5181408901 : Nat.Prime 5181408901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (5757121, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5757121 .nil)))) (by decide +kernel)
private theorem row17994 : Covered 17994 17995 :=
  one (certified_pair (j:=17994) (d:=579) p5181407743 p5181408901 (by decide +kernel))
private theorem p2321677 : Nat.Prime 2321677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p83 .nil))))) (by decide +kernel)
private theorem p41790187 : Nat.Prime 41790187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2321677, 1)]) (.cons p2 (.cons p3 (.cons p2321677 .nil))) (by decide +kernel)
private theorem p5181983189 : Nat.Prime 5181983189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (41790187, 1)]) (.cons p2 (.cons p31 (.cons p41790187 .nil))) (by decide +kernel)
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5181985199 : Nat.Prime 5181985199 :=
  certified_prime_with_fuel (fuel:=33) (a:=53) (f:=[(2, 1), (13, 1), (37, 1), (1789, 1), (3011, 1)]) (.cons p2 (.cons p13 (.cons p37 (.cons p1789 (.cons p3011 .nil))))) (by decide +kernel)
private theorem row17995 : Covered 17995 17996 :=
  one (certified_pair (j:=17995) (d:=1005) p5181983189 p5181985199 (by decide +kernel))
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p5182559357 : Nat.Prime 5182559357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (89, 1), (641, 1), (1747, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p641 (.cons p1747 .nil))))) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p21787 : Nat.Prime 21787 :=
  certified_prime (a:=23) (f:=[(2, 1), (3, 1), (3631, 1)]) (.cons p2 (.cons p3 (.cons p3631 .nil))) (by decide +kernel)
private theorem p5182560839 : Nat.Prime 5182560839 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (1307, 1), (21787, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1307 (.cons p21787 .nil))))) (by decide +kernel)
private theorem row17996 : Covered 17996 17997 :=
  one (certified_pair (j:=17996) (d:=741) p5182559357 p5182560839 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p3675983 : Nat.Prime 3675983 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (61, 1), (1039, 1)]) (.cons p2 (.cons p29 (.cons p61 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p5183136031 : Nat.Prime 5183136031 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (3675983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p3675983 .nil))))) (by decide +kernel)
private theorem p5183136037 : Nat.Prime 5183136037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (13, 4), (71, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem row17997 : Covered 17997 17998 :=
  one (certified_pair (j:=17997) (d:=3) p5183136031 p5183136037 (by decide +kernel))
private theorem p32233 : Nat.Prime 32233 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p79 .nil)))) (by decide +kernel)
private theorem p30492419 : Nat.Prime 30492419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1), (32233, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p32233 .nil)))) (by decide +kernel)
private theorem p5183711231 : Nat.Prime 5183711231 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 1), (17, 1), (30492419, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p30492419 .nil)))) (by decide +kernel)
private theorem p5183712773 : Nat.Prime 5183712773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (73, 1), (127, 1), (1051, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p73 (.cons p127 (.cons p1051 .nil)))))) (by decide +kernel)
private theorem row17998 : Covered 17998 17999 :=
  one (certified_pair (j:=17998) (d:=771) p5183711231 p5183712773 (by decide +kernel))
private theorem p10580179 : Nat.Prime 10580179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 3), (53, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p97 .nil))))) (by decide +kernel)
private theorem p5184287711 : Nat.Prime 5184287711 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (10580179, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p10580179 .nil)))) (by decide +kernel)
private theorem p30141211 : Nat.Prime 30141211 :=
  certified_prime (a:=31) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (149, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p149 (.cons p613 .nil)))))) (by decide +kernel)
private theorem p5184288293 : Nat.Prime 5184288293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (30141211, 1)]) (.cons p2 (.cons p43 (.cons p30141211 .nil))) (by decide +kernel)
private theorem row17999 : Covered 17999 18000 :=
  one (certified_pair (j:=17999) (d:=291) p5184287711 p5184288293 (by decide +kernel))
private theorem p3931 : Nat.Prime 3931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p5184863209 : Nat.Prime 5184863209 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (7, 1), (2617, 1), (3931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2617 (.cons p3931 .nil))))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4073 : Nat.Prime 4073 :=
  certified_prime (a:=3) (f:=[(2, 3), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p8147 : Nat.Prime 8147 :=
  certified_prime (a:=2) (f:=[(2, 1), (4073, 1)]) (.cons p2 (.cons p4073 .nil)) (by decide +kernel)
private theorem p5184864859 : Nat.Prime 5184864859 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (1453, 1), (8147, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1453 (.cons p8147 .nil))))) (by decide +kernel)
private theorem row18000 : Covered 18000 18001 :=
  one (certified_pair (j:=18000) (d:=825) p5184863209 p5184864859 (by decide +kernel))
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p5974009 : Nat.Prime 5974009 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (83, 1), (2999, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p2999 .nil)))) (by decide +kernel)
private theorem p5185439813 : Nat.Prime 5185439813 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (7, 1), (31, 1), (5974009, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p5974009 .nil)))) (by decide +kernel)
private theorem p4394441 : Nat.Prime 4394441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (61, 1), (1801, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p1801 .nil)))) (by decide +kernel)
private theorem p2592720191 : Nat.Prime 2592720191 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (59, 1), (4394441, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p4394441 .nil)))) (by decide +kernel)
private theorem p5185440383 : Nat.Prime 5185440383 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2592720191, 1)]) (.cons p2 (.cons p2592720191 .nil)) (by decide +kernel)
private theorem row18001 : Covered 18001 18002 :=
  one (certified_pair (j:=18001) (d:=285) p5185439813 p5185440383 (by decide +kernel))
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p68237053 : Nat.Prime 68237053 :=
  certified_prime (a:=22) (f:=[(2, 2), (3, 1), (13, 1), (109, 1), (4013, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 (.cons p4013 .nil))))) (by decide +kernel)
private theorem p5186016029 : Nat.Prime 5186016029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (68237053, 1)]) (.cons p2 (.cons p19 (.cons p68237053 .nil))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p315451 : Nat.Prime 315451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p701 .nil)))) (by decide +kernel)
private theorem p3154511 : Nat.Prime 3154511 :=
  certified_prime (a:=37) (f:=[(2, 1), (5, 1), (315451, 1)]) (.cons p2 (.cons p5 (.cons p315451 .nil))) (by decide +kernel)
private theorem p18927067 : Nat.Prime 18927067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3154511, 1)]) (.cons p2 (.cons p3 (.cons p3154511 .nil))) (by decide +kernel)
private theorem p5186016359 : Nat.Prime 5186016359 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (137, 1), (18927067, 1)]) (.cons p2 (.cons p137 (.cons p18927067 .nil))) (by decide +kernel)
private theorem row18002 : Covered 18002 18003 :=
  one (certified_pair (j:=18002) (d:=165) p5186016029 p5186016359 (by decide +kernel))
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p216107989 : Nat.Prime 216107989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (157, 1), (251, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p251 (.cons p457 .nil))))) (by decide +kernel)
private theorem p5186591737 : Nat.Prime 5186591737 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (216107989, 1)]) (.cons p2 (.cons p3 (.cons p216107989 .nil))) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p5186592907 : Nat.Prime 5186592907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (41, 1), (281, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p41 (.cons p281 (.cons p359 .nil))))))) (by decide +kernel)
private theorem row18003 : Covered 18003 18004 :=
  one (certified_pair (j:=18003) (d:=585) p5186591737 p5186592907 (by decide +kernel))
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p6011 : Nat.Prime 6011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p601 .nil))) (by decide +kernel)
private theorem p5187168407 : Nat.Prime 5187168407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (53, 1), (1163, 1), (6011, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p1163 (.cons p6011 .nil))))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p63419 : Nat.Prime 63419 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (857, 1)]) (.cons p2 (.cons p37 (.cons p857 .nil))) (by decide +kernel)
private theorem p3044113 : Nat.Prime 3044113 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (63419, 1)]) (.cons p2 (.cons p3 (.cons p63419 .nil))) (by decide +kernel)
private theorem p1296792139 : Nat.Prime 1296792139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (3044113, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p3044113 .nil)))) (by decide +kernel)
private theorem p5187168557 : Nat.Prime 5187168557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1296792139, 1)]) (.cons p2 (.cons p1296792139 .nil)) (by decide +kernel)
private theorem row18004 : Covered 18004 18005 :=
  one (certified_pair (j:=18004) (d:=75) p5187168407 p5187168557 (by decide +kernel))
private theorem p48779 : Nat.Prime 48779 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 3)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p5187744209 : Nat.Prime 5187744209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17, 2), (23, 1), (48779, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p48779 .nil)))) (by decide +kernel)
private theorem p8693 : Nat.Prime 8693 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (53, 1)]) (.cons p2 (.cons p41 (.cons p53 .nil))) (by decide +kernel)
private theorem p17387 : Nat.Prime 17387 :=
  certified_prime (a:=2) (f:=[(2, 1), (8693, 1)]) (.cons p2 (.cons p8693 .nil)) (by decide +kernel)
private theorem p312967 : Nat.Prime 312967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17387, 1)]) (.cons p2 (.cons p3 (.cons p17387 .nil))) (by decide +kernel)
private theorem p1251869 : Nat.Prime 1251869 :=
  certified_prime (a:=2) (f:=[(2, 2), (312967, 1)]) (.cons p2 (.cons p312967 .nil)) (by decide +kernel)
private theorem p2593872569 : Nat.Prime 2593872569 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (37, 1), (1251869, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p1251869 .nil)))) (by decide +kernel)
private theorem p5187745139 : Nat.Prime 5187745139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2593872569, 1)]) (.cons p2 (.cons p2593872569 .nil)) (by decide +kernel)
private theorem row18005 : Covered 18005 18006 :=
  one (certified_pair (j:=18005) (d:=465) p5187744209 p5187745139 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p1851649 : Nat.Prime 1851649 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p2411 .nil))) (by decide +kernel)
private theorem p5188320499 : Nat.Prime 5188320499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (467, 1), (1851649, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p1851649 .nil)))) (by decide +kernel)
private theorem p73681 : Nat.Prime 73681 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (5, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p307 .nil)))) (by decide +kernel)
private theorem p5188321297 : Nat.Prime 5188321297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 3), (163, 1), (73681, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p73681 .nil)))) (by decide +kernel)
private theorem row18006 : Covered 18006 18007 :=
  one (certified_pair (j:=18006) (d:=399) p5188320499 p5188321297 (by decide +kernel))
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p5188896749 : Nat.Prime 5188896749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (3853, 1), (6871, 1)]) (.cons p2 (.cons p7 (.cons p3853 (.cons p6871 .nil)))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p12791 : Nat.Prime 12791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1279, 1)]) (.cons p2 (.cons p5 (.cons p1279 .nil))) (by decide +kernel)
private theorem p25583 : Nat.Prime 25583 :=
  certified_prime (a:=5) (f:=[(2, 1), (12791, 1)]) (.cons p2 (.cons p12791 .nil)) (by decide +kernel)
private theorem p5188897559 : Nat.Prime 5188897559 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 1), (13, 1), (29, 1), (269, 1), (25583, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p269 (.cons p25583 .nil))))) (by decide +kernel)
private theorem row18007 : Covered 18007 18008 :=
  one (certified_pair (j:=18007) (d:=405) p5188896749 p5188897559 (by decide +kernel))
private theorem p41617 : Nat.Prime 41617 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p5189473433 : Nat.Prime 5189473433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (109, 1), (41617, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p109 (.cons p41617 .nil))))) (by decide +kernel)
private theorem p264769 : Nat.Prime 264769 :=
  certified_prime (a:=22) (f:=[(2, 6), (3, 1), (7, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p197 .nil)))) (by decide +kernel)
private theorem p7413533 : Nat.Prime 7413533 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (264769, 1)]) (.cons p2 (.cons p7 (.cons p264769 .nil))) (by decide +kernel)
private theorem p14827067 : Nat.Prime 14827067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7413533, 1)]) (.cons p2 (.cons p7413533 .nil)) (by decide +kernel)
private theorem p5189473451 : Nat.Prime 5189473451 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (14827067, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p14827067 .nil)))) (by decide +kernel)
private theorem row18008 : Covered 18008 18009 :=
  one (certified_pair (j:=18008) (d:=9) p5189473433 p5189473451 (by decide +kernel))
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p6197 : Nat.Prime 6197 :=
  certified_prime (a:=2) (f:=[(2, 2), (1549, 1)]) (.cons p2 (.cons p1549 .nil)) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p27917 : Nat.Prime 27917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (997, 1)]) (.cons p2 (.cons p7 (.cons p997 .nil))) (by decide +kernel)
private theorem p5190049471 : Nat.Prime 5190049471 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6197, 1), (27917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6197 (.cons p27917 .nil))))) (by decide +kernel)
private theorem p1456243 : Nat.Prime 1456243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p5190050053 : Nat.Prime 5190050053 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 4), (11, 1), (1456243, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1456243 .nil)))) (by decide +kernel)
private theorem row18009 : Covered 18009 18010 :=
  one (certified_pair (j:=18009) (d:=291) p5190049471 p5190050053 (by decide +kernel))
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p17137 : Nat.Prime 17137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5190625931 : Nat.Prime 5190625931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (4327, 1), (17137, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4327 (.cons p17137 .nil))))) (by decide +kernel)
private theorem p22123 : Nat.Prime 22123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1229, 1)]) (.cons p2 (.cons p3 (.cons p1229 .nil))) (by decide +kernel)
private theorem p132739 : Nat.Prime 132739 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (22123, 1)]) (.cons p2 (.cons p3 (.cons p22123 .nil))) (by decide +kernel)
private theorem p12477467 : Nat.Prime 12477467 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (132739, 1)]) (.cons p2 (.cons p47 (.cons p132739 .nil))) (by decide +kernel)
private theorem p324414143 : Nat.Prime 324414143 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (12477467, 1)]) (.cons p2 (.cons p13 (.cons p12477467 .nil))) (by decide +kernel)
private theorem p648828287 : Nat.Prime 648828287 :=
  certified_prime (a:=5) (f:=[(2, 1), (324414143, 1)]) (.cons p2 (.cons p324414143 .nil)) (by decide +kernel)
private theorem p5190626297 : Nat.Prime 5190626297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (648828287, 1)]) (.cons p2 (.cons p648828287 .nil)) (by decide +kernel)
private theorem row18010 : Covered 18010 18011 :=
  one (certified_pair (j:=18010) (d:=183) p5190625931 p5190626297 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p25200011 : Nat.Prime 25200011 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (193, 1), (1187, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p193 (.cons p1187 .nil))))) (by decide +kernel)
private theorem p5191202267 : Nat.Prime 5191202267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (103, 1), (25200011, 1)]) (.cons p2 (.cons p103 (.cons p25200011 .nil))) (by decide +kernel)
private theorem p2557 : Nat.Prime 2557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p2909867 : Nat.Prime 2909867 :=
  certified_prime (a:=2) (f:=[(2, 1), (569, 1), (2557, 1)]) (.cons p2 (.cons p569 (.cons p2557 .nil))) (by decide +kernel)
private theorem p5191202729 : Nat.Prime 5191202729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (223, 1), (2909867, 1)]) (.cons p2 (.cons p223 (.cons p2909867 .nil))) (by decide +kernel)
private theorem row18011 : Covered 18011 18012 :=
  one (certified_pair (j:=18011) (d:=231) p5191202267 p5191202729 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p5191778881 : Nat.Prime 5191778881 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 6), (3, 2), (5, 1), (19, 1), (79, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p79 (.cons p1201 .nil)))))) (by decide +kernel)
private theorem p86677 : Nat.Prime 86677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p233 .nil)))) (by decide +kernel)
private theorem p5191778947 : Nat.Prime 5191778947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (149, 1), (86677, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p149 (.cons p86677 .nil))))) (by decide +kernel)
private theorem row18012 : Covered 18012 18013 :=
  one (certified_pair (j:=18012) (d:=33) p5191778881 p5191778947 (by decide +kernel))
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p9239 : Nat.Prime 9239 :=
  certified_prime (a:=19) (f:=[(2, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p31 (.cons p149 .nil))) (by decide +kernel)
private theorem p5192354957 : Nat.Prime 5192354957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (109, 1), (1289, 1), (9239, 1)]) (.cons p2 (.cons p109 (.cons p1289 (.cons p9239 .nil)))) (by decide +kernel)
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p100003 : Nat.Prime 100003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (2381, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2381 .nil)))) (by decide +kernel)
private theorem p5192355767 : Nat.Prime 5192355767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (1997, 1), (100003, 1)]) (.cons p2 (.cons p13 (.cons p1997 (.cons p100003 .nil)))) (by decide +kernel)
private theorem row18013 : Covered 18013 18014 :=
  one (certified_pair (j:=18013) (d:=405) p5192354957 p5192355767 (by decide +kernel))
private theorem p27883 : Nat.Prime 27883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1549, 1)]) (.cons p2 (.cons p3 (.cons p1549 .nil))) (by decide +kernel)
private theorem p3345961 : Nat.Prime 3345961 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (27883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p27883 .nil)))) (by decide +kernel)
private theorem p5192931473 : Nat.Prime 5192931473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (97, 1), (3345961, 1)]) (.cons p2 (.cons p97 (.cons p3345961 .nil))) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p681487 : Nat.Prime 681487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (8737, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p8737 .nil)))) (by decide +kernel)
private theorem p4088923 : Nat.Prime 4088923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (681487, 1)]) (.cons p2 (.cons p3 (.cons p681487 .nil))) (by decide +kernel)
private theorem p5192932211 : Nat.Prime 5192932211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (4088923, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p4088923 .nil)))) (by decide +kernel)
private theorem row18014 : Covered 18014 18015 :=
  one (certified_pair (j:=18014) (d:=369) p5192931473 p5192932211 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p72132059 : Nat.Prime 72132059 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (409, 1), (809, 1)]) (.cons p2 (.cons p109 (.cons p409 (.cons p809 .nil)))) (by decide +kernel)
private theorem p5193508249 : Nat.Prime 5193508249 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (72132059, 1)]) (.cons p2 (.cons p3 (.cons p72132059 .nil))) (by decide +kernel)
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p21111823 : Nat.Prime 21111823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (293, 1), (4003, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p4003 .nil)))) (by decide +kernel)
private theorem p5193508459 : Nat.Prime 5193508459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (21111823, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p21111823 .nil)))) (by decide +kernel)
private theorem row18015 : Covered 18015 18016 :=
  one (certified_pair (j:=18015) (d:=105) p5193508249 p5193508459 (by decide +kernel))
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p101009 : Nat.Prime 101009 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (107, 1)]) (.cons p2 (.cons p59 (.cons p107 .nil))) (by decide +kernel)
private theorem p5194084799 : Nat.Prime 5194084799 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (3673, 1), (101009, 1)]) (.cons p2 (.cons p7 (.cons p3673 (.cons p101009 .nil)))) (by decide +kernel)
private theorem p13386817 : Nat.Prime 13386817 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 3), (61, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p127 .nil)))) (by decide +kernel)
private theorem p5194084997 : Nat.Prime 5194084997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (13386817, 1)]) (.cons p2 (.cons p97 (.cons p13386817 .nil))) (by decide +kernel)
private theorem row18016 : Covered 18016 18017 :=
  one (certified_pair (j:=18016) (d:=99) p5194084799 p5194084997 (by decide +kernel))
private theorem p8377 : Nat.Prime 8377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p349 .nil))) (by decide +kernel)
private theorem p62011 : Nat.Prime 62011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p53 .nil))))) (by decide +kernel)
private theorem p5194661471 : Nat.Prime 5194661471 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (8377, 1), (62011, 1)]) (.cons p2 (.cons p5 (.cons p8377 (.cons p62011 .nil)))) (by decide +kernel)
private theorem p36037 : Nat.Prime 36037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p5194661477 : Nat.Prime 5194661477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (36037, 2)]) (.cons p2 (.cons p36037 .nil)) (by decide +kernel)
private theorem row18017 : Covered 18017 18018 :=
  one (certified_pair (j:=18017) (d:=3) p5194661471 p5194661477 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5195237977 : Nat.Prime 5195237977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (23, 1), (1033, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1033 (.cons p3037 .nil))))) (by decide +kernel)
private theorem p16337227 : Nat.Prime 16337227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (139, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p139 (.cons p1031 .nil))))) (by decide +kernel)
private theorem p5195238187 : Nat.Prime 5195238187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (16337227, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p16337227 .nil)))) (by decide +kernel)
private theorem row18018 : Covered 18018 18019 :=
  one (certified_pair (j:=18018) (d:=105) p5195237977 p5195238187 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p389083 : Nat.Prime 389083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (3413, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3413 .nil)))) (by decide +kernel)
private theorem p5195814383 : Nat.Prime 5195814383 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (11, 1), (607, 1), (389083, 1)]) (.cons p2 (.cons p11 (.cons p607 (.cons p389083 .nil)))) (by decide +kernel)
private theorem p6007 : Nat.Prime 6007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p15281809 : Nat.Prime 15281809 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (53, 1), (6007, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p6007 .nil)))) (by decide +kernel)
private theorem p5195815061 : Nat.Prime 5195815061 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (5, 1), (17, 1), (15281809, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p15281809 .nil)))) (by decide +kernel)
private theorem row18019 : Covered 18019 18020 :=
  one (certified_pair (j:=18019) (d:=339) p5195814383 p5195815061 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p22133 : Nat.Prime 22133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (503, 1)]) (.cons p2 (.cons p11 (.cons p503 .nil))) (by decide +kernel)
private theorem p929587 : Nat.Prime 929587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (22133, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p22133 .nil)))) (by decide +kernel)
private theorem p5196391331 : Nat.Prime 5196391331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (43, 1), (929587, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 (.cons p929587 .nil))))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p57259 : Nat.Prime 57259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3181, 1)]) (.cons p2 (.cons p3 (.cons p3181 .nil))) (by decide +kernel)
private theorem p229037 : Nat.Prime 229037 :=
  certified_prime (a:=2) (f:=[(2, 2), (57259, 1)]) (.cons p2 (.cons p57259 .nil)) (by decide +kernel)
private theorem p5196391457 : Nat.Prime 5196391457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (709, 1), (229037, 1)]) (.cons p2 (.cons p709 (.cons p229037 .nil))) (by decide +kernel)
private theorem row18020 : Covered 18020 18021 :=
  one (certified_pair (j:=18020) (d:=63) p5196391331 p5196391457 (by decide +kernel))
private theorem p117797 : Nat.Prime 117797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (601, 1)]) (.cons p2 (.cons p7 (.cons p601 .nil))) (by decide +kernel)
private theorem p5196968047 : Nat.Prime 5196968047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (43, 1), (117797, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 (.cons p117797 .nil))))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p231223 : Nat.Prime 231223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p433 .nil)))) (by decide +kernel)
private theorem p5196968149 : Nat.Prime 5196968149 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (1873, 1), (231223, 1)]) (.cons p2 (.cons p3 (.cons p1873 (.cons p231223 .nil)))) (by decide +kernel)
private theorem row18021 : Covered 18021 18022 :=
  one (certified_pair (j:=18021) (d:=51) p5196968047 p5196968149 (by decide +kernel))
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p22598021 : Nat.Prime 22598021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (281, 1), (4021, 1)]) (.cons p2 (.cons p5 (.cons p281 (.cons p4021 .nil)))) (by decide +kernel)
private theorem p5197544831 : Nat.Prime 5197544831 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (22598021, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p22598021 .nil)))) (by decide +kernel)
private theorem p5197544837 : Nat.Prime 5197544837 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 2), (29, 2), (113, 2)]) (.cons p2 (.cons p11 (.cons p29 (.cons p113 .nil)))) (by decide +kernel)
private theorem row18022 : Covered 18022 18023 :=
  one (certified_pair (j:=18022) (d:=3) p5197544831 p5197544837 (by decide +kernel))
private theorem p5198121347 : Nat.Prime 5198121347 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (953, 1), (13049, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p953 (.cons p13049 .nil))))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p96233 : Nat.Prime 96233 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (523, 1)]) (.cons p2 (.cons p23 (.cons p523 .nil))) (by decide +kernel)
private theorem p40610327 : Nat.Prime 40610327 :=
  certified_prime (a:=5) (f:=[(2, 1), (211, 1), (96233, 1)]) (.cons p2 (.cons p211 (.cons p96233 .nil))) (by decide +kernel)
private theorem p5198121857 : Nat.Prime 5198121857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (40610327, 1)]) (.cons p2 (.cons p40610327 .nil)) (by decide +kernel)
private theorem row18023 : Covered 18023 18024 :=
  one (certified_pair (j:=18023) (d:=255) p5198121347 p5198121857 (by decide +kernel))
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p8689 : Nat.Prime 8689 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p5198698213 : Nat.Prime 5198698213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (73, 1), (683, 1), (8689, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p683 (.cons p8689 .nil))))) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p11483 : Nat.Prime 11483 :=
  certified_prime (a:=2) (f:=[(2, 1), (5741, 1)]) (.cons p2 (.cons p5741 .nil)) (by decide +kernel)
private theorem p15091 : Nat.Prime 15091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p5198698591 : Nat.Prime 5198698591 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11483, 1), (15091, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11483 (.cons p15091 .nil))))) (by decide +kernel)
private theorem row18024 : Covered 18024 18025 :=
  one (certified_pair (j:=18024) (d:=189) p5198698213 p5198698591 (by decide +kernel))
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p3891673 : Nat.Prime 3891673 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (43, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p419 .nil)))) (by decide +kernel)
private theorem p5199275129 : Nat.Prime 5199275129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (167, 1), (3891673, 1)]) (.cons p2 (.cons p167 (.cons p3891673 .nil))) (by decide +kernel)
private theorem p13417 : Nat.Prime 13417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p193757 : Nat.Prime 193757 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (821, 1)]) (.cons p2 (.cons p59 (.cons p821 .nil))) (by decide +kernel)
private theorem p5199275339 : Nat.Prime 5199275339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13417, 1), (193757, 1)]) (.cons p2 (.cons p13417 (.cons p193757 .nil))) (by decide +kernel)
private theorem row18025 : Covered 18025 18026 :=
  one (certified_pair (j:=18025) (d:=105) p5199275129 p5199275339 (by decide +kernel))
private theorem p185708993 : Nat.Prime 185708993 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (23, 1), (67, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p67 (.cons p269 .nil))))) (by decide +kernel)
private theorem p371417987 : Nat.Prime 371417987 :=
  certified_prime (a:=2) (f:=[(2, 1), (185708993, 1)]) (.cons p2 (.cons p185708993 .nil)) (by decide +kernel)
private theorem p5199851819 : Nat.Prime 5199851819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (371417987, 1)]) (.cons p2 (.cons p7 (.cons p371417987 .nil))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p15959 : Nat.Prime 15959 :=
  certified_prime (a:=11) (f:=[(2, 1), (79, 1), (101, 1)]) (.cons p2 (.cons p79 (.cons p101 .nil))) (by decide +kernel)
private theorem p191509 : Nat.Prime 191509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (15959, 1)]) (.cons p2 (.cons p3 (.cons p15959 .nil))) (by decide +kernel)
private theorem p649981547 : Nat.Prime 649981547 :=
  certified_prime (a:=2) (f:=[(2, 1), (1697, 1), (191509, 1)]) (.cons p2 (.cons p1697 (.cons p191509 .nil))) (by decide +kernel)
private theorem p5199852377 : Nat.Prime 5199852377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (649981547, 1)]) (.cons p2 (.cons p649981547 .nil)) (by decide +kernel)
private theorem row18026 : Covered 18026 18027 :=
  one (certified_pair (j:=18026) (d:=279) p5199851819 p5199852377 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p866738113 : Nat.Prime 866738113 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (751, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p751 (.cons p6011 .nil)))) (by decide +kernel)
private theorem p5200428679 : Nat.Prime 5200428679 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (866738113, 1)]) (.cons p2 (.cons p3 (.cons p866738113 .nil))) (by decide +kernel)
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p84991 : Nat.Prime 84991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2833 .nil)))) (by decide +kernel)
private theorem p5200429309 : Nat.Prime 5200429309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5099, 1), (84991, 1)]) (.cons p2 (.cons p3 (.cons p5099 (.cons p84991 .nil)))) (by decide +kernel)
private theorem row18027 : Covered 18027 18028 :=
  one (certified_pair (j:=18027) (d:=315) p5200428679 p5200429309 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4906609 : Nat.Prime 4906609 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (7, 1), (17, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p859 .nil))))) (by decide +kernel)
private theorem p5201005541 : Nat.Prime 5201005541 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (4906609, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p4906609 .nil)))) (by decide +kernel)
private theorem p17239 : Nat.Prime 17239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2600503151 : Nat.Prime 2600503151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (431, 1), (17239, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p431 (.cons p17239 .nil))))) (by decide +kernel)
private theorem p5201006303 : Nat.Prime 5201006303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2600503151, 1)]) (.cons p2 (.cons p2600503151 .nil)) (by decide +kernel)
private theorem row18028 : Covered 18028 18029 :=
  one (certified_pair (j:=18028) (d:=381) p5201005541 p5201006303 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p5201582753 : Nat.Prime 5201582753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (17, 1), (31, 1), (41, 1), (7523, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p41 (.cons p7523 .nil))))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p27017 : Nat.Prime 27017 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (307, 1)]) (.cons p2 (.cons p11 (.cons p307 .nil))) (by decide +kernel)
private theorem p5201583011 : Nat.Prime 5201583011 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (1481, 1), (27017, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1481 (.cons p27017 .nil))))) (by decide +kernel)
private theorem row18029 : Covered 18029 18030 :=
  one (certified_pair (j:=18029) (d:=129) p5201582753 p5201583011 (by decide +kernel))
private theorem p173405329 : Nat.Prime 173405329 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (601, 1), (6011, 1)]) (.cons p2 (.cons p3 (.cons p601 (.cons p6011 .nil)))) (by decide +kernel)
private theorem p5202159871 : Nat.Prime 5202159871 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (173405329, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p173405329 .nil)))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p5202159877 : Nat.Prime 5202159877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (4007, 2)]) (.cons p2 (.cons p3 (.cons p4007 .nil))) (by decide +kernel)
private theorem row18030 : Covered 18030 18031 :=
  one (certified_pair (j:=18030) (d:=3) p5202159871 p5202159877 (by decide +kernel))
private theorem p5153 : Nat.Prime 5153 :=
  certified_prime (a:=5) (f:=[(2, 5), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p5202736757 : Nat.Prime 5202736757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (107, 1), (337, 1), (5153, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p337 (.cons p5153 .nil))))) (by decide +kernel)
private theorem p50087 : Nat.Prime 50087 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (317, 1)]) (.cons p2 (.cons p79 (.cons p317 .nil))) (by decide +kernel)
private theorem p5202737039 : Nat.Prime 5202737039 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (167, 1), (311, 1), (50087, 1)]) (.cons p2 (.cons p167 (.cons p311 (.cons p50087 .nil)))) (by decide +kernel)
private theorem row18031 : Covered 18031 18032 :=
  one (certified_pair (j:=18031) (d:=141) p5202736757 p5202737039 (by decide +kernel))
private theorem p4861 : Nat.Prime 4861 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2906879 : Nat.Prime 2906879 :=
  certified_prime (a:=31) (f:=[(2, 1), (13, 1), (23, 1), (4861, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p4861 .nil)))) (by decide +kernel)
private theorem p5203313411 : Nat.Prime 5203313411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (179, 1), (2906879, 1)]) (.cons p2 (.cons p5 (.cons p179 (.cons p2906879 .nil)))) (by decide +kernel)
private theorem p4261 : Nat.Prime 4261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p42611 : Nat.Prime 42611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4261, 1)]) (.cons p2 (.cons p5 (.cons p4261 .nil))) (by decide +kernel)
private theorem p81301789 : Nat.Prime 81301789 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (53, 1), (42611, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p42611 .nil)))) (by decide +kernel)
private theorem p5203314497 : Nat.Prime 5203314497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (81301789, 1)]) (.cons p2 (.cons p81301789 .nil)) (by decide +kernel)
private theorem row18032 : Covered 18032 18033 :=
  one (certified_pair (j:=18032) (d:=543) p5203313411 p5203314497 (by decide +kernel))
private theorem p48313 : Nat.Prime 48313 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p54207187 : Nat.Prime 54207187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (48313, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p48313 .nil))))) (by decide +kernel)
private theorem p5203889953 : Nat.Prime 5203889953 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (54207187, 1)]) (.cons p2 (.cons p3 (.cons p54207187 .nil))) (by decide +kernel)
private theorem p14369 : Nat.Prime 14369 :=
  certified_prime (a:=3) (f:=[(2, 5), (449, 1)]) (.cons p2 (.cons p449 .nil)) (by decide +kernel)
private theorem p344857 : Nat.Prime 344857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (14369, 1)]) (.cons p2 (.cons p3 (.cons p14369 .nil))) (by decide +kernel)
private theorem p5203892131 : Nat.Prime 5203892131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (503, 1), (344857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 (.cons p344857 .nil))))) (by decide +kernel)
private theorem row18033 : Covered 18033 18034 :=
  one (certified_pair (j:=18033) (d:=1089) p5203889953 p5203892131 (by decide +kernel))
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p7213 : Nat.Prime 7213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p5204468021 : Nat.Prime 5204468021 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (43, 1), (839, 1), (7213, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p839 (.cons p7213 .nil))))) (by decide +kernel)
private theorem p7121 : Nat.Prime 7121 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p89 .nil))) (by decide +kernel)
private theorem p5204468303 : Nat.Prime 5204468303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (139, 1), (239, 1), (7121, 1)]) (.cons p2 (.cons p11 (.cons p139 (.cons p239 (.cons p7121 .nil))))) (by decide +kernel)
private theorem row18034 : Covered 18034 18035 :=
  one (certified_pair (j:=18034) (d:=141) p5204468021 p5204468303 (by decide +kernel))
private theorem p290201 : Nat.Prime 290201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (1451, 1)]) (.cons p2 (.cons p5 (.cons p1451 .nil))) (by decide +kernel)
private theorem p5205045137 : Nat.Prime 5205045137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (59, 1), (290201, 1)]) (.cons p2 (.cons p19 (.cons p59 (.cons p290201 .nil)))) (by decide +kernel)
private theorem p8822111 : Nat.Prime 8822111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 2), (23, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p317 .nil))))) (by decide +kernel)
private theorem p5205045491 : Nat.Prime 5205045491 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (59, 1), (8822111, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p8822111 .nil)))) (by decide +kernel)
private theorem row18035 : Covered 18035 18036 :=
  one (certified_pair (j:=18035) (d:=177) p5205045137 p5205045491 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p5205622159 : Nat.Prime 5205622159 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (53, 1), (233, 1), (2129, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p233 (.cons p2129 .nil)))))) (by decide +kernel)
private theorem p183581 : Nat.Prime 183581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p137 .nil)))) (by decide +kernel)
private theorem p5205622837 : Nat.Prime 5205622837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (139, 1), (183581, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p139 (.cons p183581 .nil))))) (by decide +kernel)
private theorem row18036 : Covered 18036 18037 :=
  one (certified_pair (j:=18036) (d:=339) p5205622159 p5205622837 (by decide +kernel))
private theorem p520619971 : Nat.Prime 520619971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (37, 1), (109, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p37 (.cons p109 (.cons p331 .nil))))))) (by decide +kernel)
private theorem p5206199711 : Nat.Prime 5206199711 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (520619971, 1)]) (.cons p2 (.cons p5 (.cons p520619971 .nil))) (by decide +kernel)
private theorem p5206199717 : Nat.Prime 5206199717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 2), (839, 2)]) (.cons p2 (.cons p43 (.cons p839 .nil))) (by decide +kernel)
private theorem row18037 : Covered 18037 18038 :=
  one (certified_pair (j:=18037) (d:=3) p5206199711 p5206199717 (by decide +kernel))
private theorem p2451401 : Nat.Prime 2451401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (17, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p103 .nil))))) (by decide +kernel)
private theorem p44125219 : Nat.Prime 44125219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2451401, 1)]) (.cons p2 (.cons p3 (.cons p2451401 .nil))) (by decide +kernel)
private theorem p5206775843 : Nat.Prime 5206775843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (44125219, 1)]) (.cons p2 (.cons p59 (.cons p44125219 .nil))) (by decide +kernel)
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p5206778081 : Nat.Prime 5206778081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (1831, 1), (2539, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1831 (.cons p2539 .nil))))) (by decide +kernel)
private theorem row18038 : Covered 18038 18039 :=
  one (certified_pair (j:=18038) (d:=1119) p5206775843 p5206778081 (by decide +kernel))
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p5207354083 : Nat.Prime 5207354083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (17, 1), (313, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p313 (.cons p863 .nil)))))) (by decide +kernel)
private theorem p24379 : Nat.Prime 24379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p239 .nil)))) (by decide +kernel)
private theorem p5207354401 : Nat.Prime 5207354401 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 5), (3, 1), (5, 2), (89, 1), (24379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p24379 .nil))))) (by decide +kernel)
private theorem row18039 : Covered 18039 18040 :=
  one (certified_pair (j:=18039) (d:=159) p5207354083 p5207354401 (by decide +kernel))
private theorem p968017 : Nat.Prime 968017 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (43, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p67 .nil))))) (by decide +kernel)
private theorem p5207931461 : Nat.Prime 5207931461 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (269, 1), (968017, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p968017 .nil)))) (by decide +kernel)
private theorem p21517 : Nat.Prime 21517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163 .nil)))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p60509 : Nat.Prime 60509 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2161, 1)]) (.cons p2 (.cons p7 (.cons p2161 .nil))) (by decide +kernel)
private theorem p121019 : Nat.Prime 121019 :=
  certified_prime (a:=2) (f:=[(2, 1), (60509, 1)]) (.cons p2 (.cons p60509 .nil)) (by decide +kernel)
private theorem p5207931647 : Nat.Prime 5207931647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (21517, 1), (121019, 1)]) (.cons p2 (.cons p21517 (.cons p121019 .nil))) (by decide +kernel)
private theorem row18040 : Covered 18040 18041 :=
  one (certified_pair (j:=18040) (d:=93) p5207931461 p5207931647 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p7019 : Nat.Prime 7019 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p294799 : Nat.Prime 294799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (7019, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7019 .nil)))) (by decide +kernel)
private theorem p5208508733 : Nat.Prime 5208508733 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (631, 1), (294799, 1)]) (.cons p2 (.cons p7 (.cons p631 (.cons p294799 .nil)))) (by decide +kernel)
private theorem p76481 : Nat.Prime 76481 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (239, 1)]) (.cons p2 (.cons p5 (.cons p239 .nil))) (by decide +kernel)
private theorem p5208509063 : Nat.Prime 5208509063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (2003, 1), (76481, 1)]) (.cons p2 (.cons p17 (.cons p2003 (.cons p76481 .nil)))) (by decide +kernel)
private theorem row18041 : Covered 18041 18042 :=
  one (certified_pair (j:=18041) (d:=165) p5208508733 p5208509063 (by decide +kernel))
private theorem p144696833 : Nat.Prime 144696833 :=
  certified_prime (a:=3) (f:=[(2, 9), (7, 1), (47, 1), (859, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p859 .nil)))) (by decide +kernel)
private theorem p289393667 : Nat.Prime 289393667 :=
  certified_prime (a:=2) (f:=[(2, 1), (144696833, 1)]) (.cons p2 (.cons p144696833 .nil)) (by decide +kernel)
private theorem p5209086007 : Nat.Prime 5209086007 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (289393667, 1)]) (.cons p2 (.cons p3 (.cons p289393667 .nil))) (by decide +kernel)
private theorem p12402587 : Nat.Prime 12402587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (271, 1), (467, 1)]) (.cons p2 (.cons p7 (.cons p271 (.cons p467 .nil)))) (by decide +kernel)
private theorem p5209086541 : Nat.Prime 5209086541 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (12402587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p12402587 .nil))))) (by decide +kernel)
private theorem row18042 : Covered 18042 18043 :=
  one (certified_pair (j:=18042) (d:=267) p5209086007 p5209086541 (by decide +kernel))
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p3200039 : Nat.Prime 3200039 :=
  certified_prime (a:=13) (f:=[(2, 1), (857, 1), (1867, 1)]) (.cons p2 (.cons p857 (.cons p1867 .nil))) (by decide +kernel)
private theorem p5209663493 : Nat.Prime 5209663493 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (37, 1), (3200039, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p3200039 .nil)))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p332461 : Nat.Prime 332461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1847 .nil)))) (by decide +kernel)
private theorem p5209663871 : Nat.Prime 5209663871 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (1567, 1), (332461, 1)]) (.cons p2 (.cons p5 (.cons p1567 (.cons p332461 .nil)))) (by decide +kernel)
private theorem row18043 : Covered 18043 18044 :=
  one (certified_pair (j:=18043) (d:=189) p5209663493 p5209663871 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p81517 : Nat.Prime 81517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p6793 .nil))) (by decide +kernel)
private theorem p5210240573 : Nat.Prime 5210240573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (29, 2), (81517, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p81517 .nil)))) (by decide +kernel)
private theorem p15749 : Nat.Prime 15749 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (127, 1)]) (.cons p2 (.cons p31 (.cons p127 .nil))) (by decide +kernel)
private theorem p33083 : Nat.Prime 33083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p139 .nil)))) (by decide +kernel)
private theorem p5210241671 : Nat.Prime 5210241671 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (15749, 1), (33083, 1)]) (.cons p2 (.cons p5 (.cons p15749 (.cons p33083 .nil)))) (by decide +kernel)
private theorem row18044 : Covered 18044 18045 :=
  one (certified_pair (j:=18044) (d:=549) p5210240573 p5210241671 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p869339 : Nat.Prime 869339 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1), (733, 1)]) (.cons p2 (.cons p593 (.cons p733 .nil))) (by decide +kernel)
private theorem p5210817967 : Nat.Prime 5210817967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 4), (37, 1), (869339, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p869339 .nil)))) (by decide +kernel)
private theorem p1223197 : Nat.Prime 1223197 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (7841, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p7841 .nil)))) (by decide +kernel)
private theorem p5210819221 : Nat.Prime 5210819221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (71, 1), (1223197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p1223197 .nil))))) (by decide +kernel)
private theorem row18045 : Covered 18045 18046 :=
  one (certified_pair (j:=18045) (d:=627) p5210817967 p5210819221 (by decide +kernel))
private theorem p52901 : Nat.Prime 52901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (23, 2)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p423209 : Nat.Prime 423209 :=
  certified_prime (a:=3) (f:=[(2, 3), (52901, 1)]) (.cons p2 (.cons p52901 .nil)) (by decide +kernel)
private theorem p5211395627 : Nat.Prime 5211395627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (131, 1), (423209, 1)]) (.cons p2 (.cons p47 (.cons p131 (.cons p423209 .nil)))) (by decide +kernel)
private theorem p36523 : Nat.Prime 36523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2029, 1)]) (.cons p2 (.cons p3 (.cons p2029 .nil))) (by decide +kernel)
private theorem p1899197 : Nat.Prime 1899197 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (36523, 1)]) (.cons p2 (.cons p13 (.cons p36523 .nil))) (by decide +kernel)
private theorem p5211396569 : Nat.Prime 5211396569 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 3), (1899197, 1)]) (.cons p2 (.cons p7 (.cons p1899197 .nil))) (by decide +kernel)
private theorem row18046 : Covered 18046 18047 :=
  one (certified_pair (j:=18046) (d:=471) p5211395627 p5211396569 (by decide +kernel))
private theorem p600043 : Nat.Prime 600043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1031 .nil)))) (by decide +kernel)
private theorem p5211973499 : Nat.Prime 5211973499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (43, 1), (101, 1), (600043, 1)]) (.cons p2 (.cons p43 (.cons p101 (.cons p600043 .nil)))) (by decide +kernel)
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p5211973769 : Nat.Prime 5211973769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (173, 1), (557, 1), (6761, 1)]) (.cons p2 (.cons p173 (.cons p557 (.cons p6761 .nil)))) (by decide +kernel)
private theorem row18047 : Covered 18047 18048 :=
  one (certified_pair (j:=18047) (d:=135) p5211973499 p5211973769 (by decide +kernel))
private theorem p3604807 : Nat.Prime 3604807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (47, 1), (4261, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p4261 .nil)))) (by decide +kernel)
private theorem p5212550923 : Nat.Prime 5212550923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (241, 1), (3604807, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p3604807 .nil)))) (by decide +kernel)
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p5429741 : Nat.Prime 5429741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (3719, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p3719 .nil)))) (by decide +kernel)
private theorem p43437929 : Nat.Prime 43437929 :=
  certified_prime (a:=3) (f:=[(2, 3), (5429741, 1)]) (.cons p2 (.cons p5429741 .nil)) (by decide +kernel)
private theorem p5212551481 : Nat.Prime 5212551481 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (43437929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43437929 .nil)))) (by decide +kernel)
private theorem row18048 : Covered 18048 18049 :=
  one (certified_pair (j:=18048) (d:=279) p5212550923 p5212551481 (by decide +kernel))
private theorem p65099 : Nat.Prime 65099 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 2), (269, 1)]) (.cons p2 (.cons p11 (.cons p269 .nil))) (by decide +kernel)
private theorem p9113861 : Nat.Prime 9113861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (65099, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p65099 .nil)))) (by decide +kernel)
private theorem p5213128493 : Nat.Prime 5213128493 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (9113861, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p9113861 .nil)))) (by decide +kernel)
private theorem p443293 : Nat.Prime 443293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p53 .nil))))) (by decide +kernel)
private theorem p1773173 : Nat.Prime 1773173 :=
  certified_prime (a:=2) (f:=[(2, 2), (443293, 1)]) (.cons p2 (.cons p443293 .nil)) (by decide +kernel)
private theorem p10639039 : Nat.Prime 10639039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1773173, 1)]) (.cons p2 (.cons p3 (.cons p1773173 .nil))) (by decide +kernel)
private theorem p5213129111 : Nat.Prime 5213129111 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (10639039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p10639039 .nil)))) (by decide +kernel)
private theorem row18049 : Covered 18049 18050 :=
  one (certified_pair (j:=18049) (d:=309) p5213128493 p5213129111 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p196181 : Nat.Prime 196181 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (577, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p577 .nil)))) (by decide +kernel)
private theorem p5213706257 : Nat.Prime 5213706257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (151, 1), (196181, 1)]) (.cons p2 (.cons p11 (.cons p151 (.cons p196181 .nil)))) (by decide +kernel)
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p5213706611 : Nat.Prime 5213706611 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (107, 1), (211, 1), (3299, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p107 (.cons p211 (.cons p3299 .nil)))))) (by decide +kernel)
private theorem row18050 : Covered 18050 18051 :=
  one (certified_pair (j:=18050) (d:=177) p5213706257 p5213706611 (by decide +kernel))
private theorem p144841217 : Nat.Prime 144841217 :=
  certified_prime (a:=5) (f:=[(2, 9), (13, 1), (47, 1), (463, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p463 .nil)))) (by decide +kernel)
private theorem p869047303 : Nat.Prime 869047303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (144841217, 1)]) (.cons p2 (.cons p3 (.cons p144841217 .nil))) (by decide +kernel)
private theorem p5214283819 : Nat.Prime 5214283819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (869047303, 1)]) (.cons p2 (.cons p3 (.cons p869047303 .nil))) (by decide +kernel)
private theorem p53791 : Nat.Prime 53791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p163 .nil))))) (by decide +kernel)
private theorem p5214284377 : Nat.Prime 5214284377 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (577, 1), (53791, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p577 (.cons p53791 .nil))))) (by decide +kernel)
private theorem row18051 : Covered 18051 18052 :=
  one (certified_pair (j:=18051) (d:=279) p5214283819 p5214284377 (by decide +kernel))
private theorem p51307 : Nat.Prime 51307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p503 .nil)))) (by decide +kernel)
private theorem p307843 : Nat.Prime 307843 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (51307, 1)]) (.cons p2 (.cons p3 (.cons p51307 .nil))) (by decide +kernel)
private theorem p6772547 : Nat.Prime 6772547 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (307843, 1)]) (.cons p2 (.cons p11 (.cons p307843 .nil))) (by decide +kernel)
private theorem p5214861191 : Nat.Prime 5214861191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (6772547, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p6772547 .nil))))) (by decide +kernel)
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p130489 : Nat.Prime 130489 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5437, 1)]) (.cons p2 (.cons p3 (.cons p5437 .nil))) (by decide +kernel)
private theorem p5214862397 : Nat.Prime 5214862397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (103, 1), (130489, 1)]) (.cons p2 (.cons p97 (.cons p103 (.cons p130489 .nil)))) (by decide +kernel)
private theorem row18052 : Covered 18052 18053 :=
  one (certified_pair (j:=18052) (d:=603) p5214861191 p5214862397 (by decide +kernel))
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p12073 : Nat.Prime 12073 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p5215439417 : Nat.Prime 5215439417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (4909, 1), (12073, 1)]) (.cons p2 (.cons p11 (.cons p4909 (.cons p12073 .nil)))) (by decide +kernel)
private theorem p31418311 : Nat.Prime 31418311 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (11, 1), (29, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p67 .nil))))))) (by decide +kernel)
private theorem p5215439627 : Nat.Prime 5215439627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (83, 1), (31418311, 1)]) (.cons p2 (.cons p83 (.cons p31418311 .nil))) (by decide +kernel)
private theorem row18053 : Covered 18053 18054 :=
  one (certified_pair (j:=18053) (d:=105) p5215439417 p5215439627 (by decide +kernel))
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p289778707 : Nat.Prime 289778707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (191, 1), (12041, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p191 (.cons p12041 .nil))))) (by decide +kernel)
private theorem p5216016727 : Nat.Prime 5216016727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (289778707, 1)]) (.cons p2 (.cons p3 (.cons p289778707 .nil))) (by decide +kernel)
private theorem p340649 : Nat.Prime 340649 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 2), (11, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p79 .nil)))) (by decide +kernel)
private theorem p14988557 : Nat.Prime 14988557 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (340649, 1)]) (.cons p2 (.cons p11 (.cons p340649 .nil))) (by decide +kernel)
private theorem p5216017837 : Nat.Prime 5216017837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (14988557, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p14988557 .nil)))) (by decide +kernel)
private theorem row18054 : Covered 18054 18055 :=
  one (certified_pair (j:=18054) (d:=555) p5216016727 p5216017837 (by decide +kernel))
private theorem p40127641 : Nat.Prime 40127641 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (23, 1), (31, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p31 (.cons p67 .nil))))))) (by decide +kernel)
private theorem p5216593331 : Nat.Prime 5216593331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (40127641, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p40127641 .nil)))) (by decide +kernel)
private theorem p16319 : Nat.Prime 16319 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (199, 1)]) (.cons p2 (.cons p41 (.cons p199 .nil))) (by decide +kernel)
private theorem p19979 : Nat.Prime 19979 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1427, 1)]) (.cons p2 (.cons p7 (.cons p1427 .nil))) (by decide +kernel)
private theorem p5216596817 : Nat.Prime 5216596817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (16319, 1), (19979, 1)]) (.cons p2 (.cons p16319 (.cons p19979 .nil))) (by decide +kernel)
private theorem row18055 : Covered 18055 18056 :=
  one (certified_pair (j:=18055) (d:=1743) p5216593331 p5216596817 (by decide +kernel))
private theorem p36563 : Nat.Prime 36563 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (181, 1)]) (.cons p2 (.cons p101 (.cons p181 .nil))) (by decide +kernel)
private theorem p73127 : Nat.Prime 73127 :=
  certified_prime (a:=5) (f:=[(2, 1), (36563, 1)]) (.cons p2 (.cons p36563 .nil)) (by decide +kernel)
private theorem p53236457 : Nat.Prime 53236457 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (73127, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p73127 .nil)))) (by decide +kernel)
private theorem p5217172787 : Nat.Prime 5217172787 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (53236457, 1)]) (.cons p2 (.cons p7 (.cons p53236457 .nil))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p448519 : Nat.Prime 448519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p181 .nil))))) (by decide +kernel)
private theorem p5217173009 : Nat.Prime 5217173009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (727, 1), (448519, 1)]) (.cons p2 (.cons p727 (.cons p448519 .nil))) (by decide +kernel)
private theorem row18056 : Covered 18056 18057 :=
  one (certified_pair (j:=18056) (d:=111) p5217172787 p5217173009 (by decide +kernel))
private theorem p900233 : Nat.Prime 900233 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1), (859, 1)]) (.cons p2 (.cons p131 (.cons p859 .nil))) (by decide +kernel)
private theorem p5217750469 : Nat.Prime 5217750469 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (900233, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p900233 .nil))))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p5217751039 : Nat.Prime 5217751039 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (1213, 1), (5233, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p1213 (.cons p5233 .nil))))) (by decide +kernel)
private theorem row18057 : Covered 18057 18058 :=
  one (certified_pair (j:=18057) (d:=285) p5217750469 p5217751039 (by decide +kernel))
private theorem p122611 : Nat.Prime 122611 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p67 .nil))))) (by decide +kernel)
private theorem p1226111 : Nat.Prime 1226111 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (122611, 1)]) (.cons p2 (.cons p5 (.cons p122611 .nil))) (by decide +kernel)
private theorem p5218328417 : Nat.Prime 5218328417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (19, 1), (1226111, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p1226111 .nil)))) (by decide +kernel)
private theorem p70381 : Nat.Prime 70381 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p2609164433 : Nat.Prime 2609164433 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (331, 1), (70381, 1)]) (.cons p2 (.cons p7 (.cons p331 (.cons p70381 .nil)))) (by decide +kernel)
private theorem p5218328867 : Nat.Prime 5218328867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2609164433, 1)]) (.cons p2 (.cons p2609164433 .nil)) (by decide +kernel)
private theorem row18058 : Covered 18058 18059 :=
  one (certified_pair (j:=18058) (d:=225) p5218328417 p5218328867 (by decide +kernel))
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4967 : Nat.Prime 4967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p191 .nil))) (by decide +kernel)
private theorem p5218906373 : Nat.Prime 5218906373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (347, 1), (757, 1), (4967, 1)]) (.cons p2 (.cons p347 (.cons p757 (.cons p4967 .nil)))) (by decide +kernel)
private theorem p20875627 : Nat.Prime 20875627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 2), (4013, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p4013 .nil)))) (by decide +kernel)
private theorem p5218906751 : Nat.Prime 5218906751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (20875627, 1)]) (.cons p2 (.cons p5 (.cons p20875627 .nil))) (by decide +kernel)
private theorem row18059 : Covered 18059 18060 :=
  one (certified_pair (j:=18059) (d:=189) p5218906373 p5218906751 (by decide +kernel))
private theorem p6317 : Nat.Prime 6317 :=
  certified_prime (a:=2) (f:=[(2, 2), (1579, 1)]) (.cons p2 (.cons p1579 .nil)) (by decide +kernel)
private theorem p5219484421 : Nat.Prime 5219484421 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (47, 1), (293, 1), (6317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p293 (.cons p6317 .nil)))))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p75869 : Nat.Prime 75869 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1459, 1)]) (.cons p2 (.cons p13 (.cons p1459 .nil))) (by decide +kernel)
private theorem p5917783 : Nat.Prime 5917783 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (75869, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p75869 .nil)))) (by decide +kernel)
private theorem p5219484607 : Nat.Prime 5219484607 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (5917783, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5917783 .nil)))) (by decide +kernel)
private theorem row18060 : Covered 18060 18061 :=
  one (certified_pair (j:=18060) (d:=93) p5219484421 p5219484607 (by decide +kernel))
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p10289 : Nat.Prime 10289 :=
  certified_prime (a:=3) (f:=[(2, 4), (643, 1)]) (.cons p2 (.cons p643 .nil)) (by decide +kernel)
private theorem p5220062417 : Nat.Prime 5220062417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (37, 1), (857, 1), (10289, 1)]) (.cons p2 (.cons p37 (.cons p857 (.cons p10289 .nil)))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p2610031289 : Nat.Prime 2610031289 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1), (389, 1), (2417, 1)]) (.cons p2 (.cons p347 (.cons p389 (.cons p2417 .nil)))) (by decide +kernel)
private theorem p5220062579 : Nat.Prime 5220062579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2610031289, 1)]) (.cons p2 (.cons p2610031289 .nil)) (by decide +kernel)
private theorem row18061 : Covered 18061 18062 :=
  one (certified_pair (j:=18061) (d:=81) p5220062417 p5220062579 (by decide +kernel))
private theorem p9311 : Nat.Prime 9311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5220640457 : Nat.Prime 5220640457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (109, 1), (643, 1), (9311, 1)]) (.cons p2 (.cons p109 (.cons p643 (.cons p9311 .nil)))) (by decide +kernel)
private theorem p3617 : Nat.Prime 3617 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p701699 : Nat.Prime 701699 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (3617, 1)]) (.cons p2 (.cons p97 (.cons p3617 .nil))) (by decide +kernel)
private theorem p522064057 : Nat.Prime 522064057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (31, 1), (701699, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p701699 .nil)))) (by decide +kernel)
private theorem p5220640571 : Nat.Prime 5220640571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (522064057, 1)]) (.cons p2 (.cons p5 (.cons p522064057 .nil))) (by decide +kernel)
private theorem row18062 : Covered 18062 18063 :=
  one (certified_pair (j:=18062) (d:=57) p5220640457 p5220640571 (by decide +kernel))
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p594401 : Nat.Prime 594401 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (743, 1)]) (.cons p2 (.cons p5 (.cons p743 .nil))) (by decide +kernel)
private theorem p435101533 : Nat.Prime 435101533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (594401, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p594401 .nil)))) (by decide +kernel)
private theorem p5221218397 : Nat.Prime 5221218397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (435101533, 1)]) (.cons p2 (.cons p3 (.cons p435101533 .nil))) (by decide +kernel)
private theorem p60913 : Nat.Prime 60913 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 4), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p290067707 : Nat.Prime 290067707 :=
  certified_prime (a:=2) (f:=[(2, 1), (2381, 1), (60913, 1)]) (.cons p2 (.cons p2381 (.cons p60913 .nil))) (by decide +kernel)
private theorem p5221218727 : Nat.Prime 5221218727 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (290067707, 1)]) (.cons p2 (.cons p3 (.cons p290067707 .nil))) (by decide +kernel)
private theorem row18063 : Covered 18063 18064 :=
  one (certified_pair (j:=18063) (d:=165) p5221218397 p5221218727 (by decide +kernel))
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p7724551 : Nat.Prime 7724551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (23, 1), (2239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p2239 .nil))))) (by decide +kernel)
private theorem p5221796477 : Nat.Prime 5221796477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 2), (7724551, 1)]) (.cons p2 (.cons p13 (.cons p7724551 .nil))) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p795763 : Nat.Prime 795763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (4019, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p4019 .nil)))) (by decide +kernel)
private theorem p5221796807 : Nat.Prime 5221796807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (193, 1), (795763, 1)]) (.cons p2 (.cons p17 (.cons p193 (.cons p795763 .nil)))) (by decide +kernel)
private theorem row18064 : Covered 18064 18065 :=
  one (certified_pair (j:=18064) (d:=165) p5221796477 p5221796807 (by decide +kernel))
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p2590463 : Nat.Prime 2590463 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (41, 1), (4513, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p4513 .nil)))) (by decide +kernel)
private theorem p5180927 : Nat.Prime 5180927 :=
  certified_prime (a:=5) (f:=[(2, 1), (2590463, 1)]) (.cons p2 (.cons p2590463 .nil)) (by decide +kernel)
private theorem p31085563 : Nat.Prime 31085563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5180927, 1)]) (.cons p2 (.cons p3 (.cons p5180927 .nil))) (by decide +kernel)
private theorem p1305593647 : Nat.Prime 1305593647 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31085563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31085563 .nil)))) (by decide +kernel)
private theorem p5222374589 : Nat.Prime 5222374589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1305593647, 1)]) (.cons p2 (.cons p1305593647 .nil)) (by decide +kernel)
private theorem p1516369 : Nat.Prime 1516369 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (4513, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4513 .nil)))) (by decide +kernel)
private theorem p63687499 : Nat.Prime 63687499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1516369, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1516369 .nil)))) (by decide +kernel)
private theorem p5222374919 : Nat.Prime 5222374919 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (41, 1), (63687499, 1)]) (.cons p2 (.cons p41 (.cons p63687499 .nil))) (by decide +kernel)
private theorem row18065 : Covered 18065 18066 :=
  one (certified_pair (j:=18065) (d:=165) p5222374589 p5222374919 (by decide +kernel))
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p7135181 : Nat.Prime 7135181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 2), (2111, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2111 .nil)))) (by decide +kernel)
private theorem p14270363 : Nat.Prime 14270363 :=
  certified_prime (a:=2) (f:=[(2, 1), (7135181, 1)]) (.cons p2 (.cons p7135181 .nil)) (by decide +kernel)
private theorem p5222952859 : Nat.Prime 5222952859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (14270363, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p14270363 .nil)))) (by decide +kernel)
private theorem p1769293 : Nat.Prime 1769293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p59 .nil))))) (by decide +kernel)
private theorem p5222952937 : Nat.Prime 5222952937 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (41, 1), (1769293, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p1769293 .nil)))) (by decide +kernel)
private theorem row18066 : Covered 18066 18067 :=
  one (certified_pair (j:=18066) (d:=39) p5222952859 p5222952937 (by decide +kernel))
private theorem p11393 : Nat.Prime 11393 :=
  certified_prime (a:=3) (f:=[(2, 7), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p32749 : Nat.Prime 32749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2729, 1)]) (.cons p2 (.cons p3 (.cons p2729 .nil))) (by decide +kernel)
private theorem p5223530999 : Nat.Prime 5223530999 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11393, 1), (32749, 1)]) (.cons p2 (.cons p7 (.cons p11393 (.cons p32749 .nil)))) (by decide +kernel)
private theorem p3121 : Nat.Prime 3121 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p6248243 : Nat.Prime 6248243 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (3121, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p3121 .nil))))) (by decide +kernel)
private theorem p5223531149 : Nat.Prime 5223531149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (6248243, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p6248243 .nil)))) (by decide +kernel)
private theorem row18067 : Covered 18067 18068 :=
  one (certified_pair (j:=18067) (d:=75) p5223530999 p5223531149 (by decide +kernel))
private theorem p3709 : Nat.Prime 3709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p126107 : Nat.Prime 126107 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (3709, 1)]) (.cons p2 (.cons p17 (.cons p3709 .nil))) (by decide +kernel)
private theorem p5224108583 : Nat.Prime 5224108583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (269, 1), (126107, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p269 (.cons p126107 .nil))))) (by decide +kernel)
private theorem p882451 : Nat.Prime 882451 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 2), (37, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p53 .nil))))) (by decide +kernel)
private theorem p130602749 : Nat.Prime 130602749 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (882451, 1)]) (.cons p2 (.cons p37 (.cons p882451 .nil))) (by decide +kernel)
private theorem p261205499 : Nat.Prime 261205499 :=
  certified_prime (a:=2) (f:=[(2, 1), (130602749, 1)]) (.cons p2 (.cons p130602749 .nil)) (by decide +kernel)
private theorem p5224109981 : Nat.Prime 5224109981 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (261205499, 1)]) (.cons p2 (.cons p5 (.cons p261205499 .nil))) (by decide +kernel)
private theorem row18068 : Covered 18068 18069 :=
  one (certified_pair (j:=18068) (d:=699) p5224108583 p5224109981 (by decide +kernel))
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p174017 : Nat.Prime 174017 :=
  certified_prime (a:=3) (f:=[(2, 6), (2719, 1)]) (.cons p2 (.cons p2719 .nil)) (by decide +kernel)
private theorem p6264613 : Nat.Prime 6264613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (174017, 1)]) (.cons p2 (.cons p3 (.cons p174017 .nil))) (by decide +kernel)
private theorem p5224687243 : Nat.Prime 5224687243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (139, 1), (6264613, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p6264613 .nil)))) (by decide +kernel)
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p48647 : Nat.Prime 48647 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (1871, 1)]) (.cons p2 (.cons p13 (.cons p1871 .nil))) (by decide +kernel)
private theorem p5224687801 : Nat.Prime 5224687801 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (179, 1), (48647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p48647 .nil))))) (by decide +kernel)
private theorem row18069 : Covered 18069 18070 :=
  one (certified_pair (j:=18069) (d:=279) p5224687243 p5224687801 (by decide +kernel))
private theorem p6709 : Nat.Prime 6709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p84278459 : Nat.Prime 84278459 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (571, 1), (6709, 1)]) (.cons p2 (.cons p11 (.cons p571 (.cons p6709 .nil)))) (by decide +kernel)
private theorem p5225264459 : Nat.Prime 5225264459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (84278459, 1)]) (.cons p2 (.cons p31 (.cons p84278459 .nil))) (by decide +kernel)
private theorem p1518973 : Nat.Prime 1518973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p107 .nil))))) (by decide +kernel)
private theorem p653158391 : Nat.Prime 653158391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1), (1518973, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1518973 .nil)))) (by decide +kernel)
private theorem p5225267129 : Nat.Prime 5225267129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (653158391, 1)]) (.cons p2 (.cons p653158391 .nil)) (by decide +kernel)
private theorem row18070 : Covered 18070 18071 :=
  one (certified_pair (j:=18070) (d:=1335) p5225264459 p5225267129 (by decide +kernel))
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3533 : Nat.Prime 3533 :=
  certified_prime (a:=2) (f:=[(2, 2), (883, 1)]) (.cons p2 (.cons p883 .nil)) (by decide +kernel)
private theorem p5225844017 : Nat.Prime 5225844017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (193, 1), (479, 1), (3533, 1)]) (.cons p2 (.cons p193 (.cons p479 (.cons p3533 .nil)))) (by decide +kernel)
private theorem p12739 : Nat.Prime 12739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 .nil)))) (by decide +kernel)
private theorem p50957 : Nat.Prime 50957 :=
  certified_prime (a:=2) (f:=[(2, 2), (12739, 1)]) (.cons p2 (.cons p12739 .nil)) (by decide +kernel)
private theorem p5225844179 : Nat.Prime 5225844179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (1091, 1), (50957, 1)]) (.cons p2 (.cons p47 (.cons p1091 (.cons p50957 .nil)))) (by decide +kernel)
private theorem row18071 : Covered 18071 18072 :=
  one (certified_pair (j:=18071) (d:=81) p5225844017 p5225844179 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p32027 : Nat.Prime 32027 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (239, 1)]) (.cons p2 (.cons p67 (.cons p239 .nil))) (by decide +kernel)
private theorem p5226422077 : Nat.Prime 5226422077 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 3), (1511, 1), (32027, 1)]) (.cons p2 (.cons p3 (.cons p1511 (.cons p32027 .nil)))) (by decide +kernel)
private theorem p8951 : Nat.Prime 8951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p17903 : Nat.Prime 17903 :=
  certified_prime (a:=5) (f:=[(2, 1), (8951, 1)]) (.cons p2 (.cons p8951 .nil)) (by decide +kernel)
private theorem p5226422791 : Nat.Prime 5226422791 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (263, 1), (17903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p263 (.cons p17903 .nil)))))) (by decide +kernel)
private theorem row18072 : Covered 18072 18073 :=
  one (certified_pair (j:=18072) (d:=357) p5226422077 p5226422791 (by decide +kernel))
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p325751 : Nat.Prime 325751 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 3), (1303, 1)]) (.cons p2 (.cons p5 (.cons p1303 .nil))) (by decide +kernel)
private theorem p5227000547 : Nat.Prime 5227000547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (113, 1), (325751, 1)]) (.cons p2 (.cons p71 (.cons p113 (.cons p325751 .nil)))) (by decide +kernel)
private theorem p182711 : Nat.Prime 182711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p151 .nil)))) (by decide +kernel)
private theorem p1096267 : Nat.Prime 1096267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (182711, 1)]) (.cons p2 (.cons p3 (.cons p182711 .nil))) (by decide +kernel)
private theorem p5227001057 : Nat.Prime 5227001057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (149, 1), (1096267, 1)]) (.cons p2 (.cons p149 (.cons p1096267 .nil))) (by decide +kernel)
private theorem row18073 : Covered 18073 18074 :=
  one (certified_pair (j:=18073) (d:=255) p5227000547 p5227001057 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p256279 : Nat.Prime 256279 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 2), (353, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p353 .nil)))) (by decide +kernel)
private theorem p5227579043 : Nat.Prime 5227579043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (47, 1), (256279, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p47 (.cons p256279 .nil))))) (by decide +kernel)
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p69221 : Nat.Prime 69221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3461, 1)]) (.cons p2 (.cons p5 (.cons p3461 .nil))) (by decide +kernel)
private theorem p553769 : Nat.Prime 553769 :=
  certified_prime (a:=3) (f:=[(2, 3), (69221, 1)]) (.cons p2 (.cons p69221 .nil)) (by decide +kernel)
private theorem p5227579361 : Nat.Prime 5227579361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (59, 1), (553769, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p553769 .nil)))) (by decide +kernel)
private theorem row18074 : Covered 18074 18075 :=
  one (certified_pair (j:=18074) (d:=159) p5227579043 p5227579361 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5228157391 : Nat.Prime 5228157391 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 2), (197, 1), (3061, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p197 (.cons p3061 .nil)))))) (by decide +kernel)
private theorem p996979 : Nat.Prime 996979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (89, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1867 .nil)))) (by decide +kernel)
private theorem p5228157877 : Nat.Prime 5228157877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (23, 1), (996979, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p996979 .nil))))) (by decide +kernel)
private theorem row18075 : Covered 18075 18076 :=
  one (certified_pair (j:=18075) (d:=243) p5228157391 p5228157877 (by decide +kernel))
private theorem p150001 : Nat.Prime 150001 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 5)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p5228734859 : Nat.Prime 5228734859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (601, 1), (150001, 1)]) (.cons p2 (.cons p29 (.cons p601 (.cons p150001 .nil)))) (by decide +kernel)
private theorem p136649 : Nat.Prime 136649 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5228737337 : Nat.Prime 5228737337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (4783, 1), (136649, 1)]) (.cons p2 (.cons p4783 (.cons p136649 .nil))) (by decide +kernel)
private theorem row18076 : Covered 18076 18077 :=
  one (certified_pair (j:=18076) (d:=1239) p5228734859 p5228737337 (by decide +kernel))
private theorem p1005637 : Nat.Prime 1005637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (181, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p463 .nil)))) (by decide +kernel)
private theorem p4022549 : Nat.Prime 4022549 :=
  certified_prime (a:=2) (f:=[(2, 2), (1005637, 1)]) (.cons p2 (.cons p1005637 .nil)) (by decide +kernel)
private theorem p8045099 : Nat.Prime 8045099 :=
  certified_prime (a:=2) (f:=[(2, 1), (4022549, 1)]) (.cons p2 (.cons p4022549 .nil)) (by decide +kernel)
private theorem p5229314351 : Nat.Prime 5229314351 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (13, 1), (8045099, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p8045099 .nil)))) (by decide +kernel)
private theorem p9521 : Nat.Prime 9521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p6569491 : Nat.Prime 6569491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (9521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p9521 .nil))))) (by decide +kernel)
private theorem p5229314837 : Nat.Prime 5229314837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (199, 1), (6569491, 1)]) (.cons p2 (.cons p199 (.cons p6569491 .nil))) (by decide +kernel)
private theorem row18077 : Covered 18077 18078 :=
  one (certified_pair (j:=18077) (d:=243) p5229314351 p5229314837 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p5557 : Nat.Prime 5557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p217912199 : Nat.Prime 217912199 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2801, 1), (5557, 1)]) (.cons p2 (.cons p7 (.cons p2801 (.cons p5557 .nil)))) (by decide +kernel)
private theorem p5229892777 : Nat.Prime 5229892777 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (217912199, 1)]) (.cons p2 (.cons p3 (.cons p217912199 .nil))) (by decide +kernel)
private theorem p5229893467 : Nat.Prime 5229893467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (29, 1), (109, 1), (1459, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p109 (.cons p1459 .nil)))))) (by decide +kernel)
private theorem row18078 : Covered 18078 18079 :=
  one (certified_pair (j:=18078) (d:=345) p5229892777 p5229893467 (by decide +kernel))
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p16811 : Nat.Prime 16811 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (41, 2)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p33623 : Nat.Prime 33623 :=
  certified_prime (a:=5) (f:=[(2, 1), (16811, 1)]) (.cons p2 (.cons p16811 .nil)) (by decide +kernel)
private theorem p67247 : Nat.Prime 67247 :=
  certified_prime (a:=5) (f:=[(2, 1), (33623, 1)]) (.cons p2 (.cons p33623 .nil)) (by decide +kernel)
private theorem p5230471661 : Nat.Prime 5230471661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (3889, 1), (67247, 1)]) (.cons p2 (.cons p5 (.cons p3889 (.cons p67247 .nil)))) (by decide +kernel)
private theorem p9049259 : Nat.Prime 9049259 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1), (1549, 1)]) (.cons p2 (.cons p23 (.cons p127 (.cons p1549 .nil)))) (by decide +kernel)
private theorem p5230471703 : Nat.Prime 5230471703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 2), (9049259, 1)]) (.cons p2 (.cons p17 (.cons p9049259 .nil))) (by decide +kernel)
private theorem row18079 : Covered 18079 18080 :=
  one (certified_pair (j:=18079) (d:=21) p5230471661 p5230471703 (by decide +kernel))
private theorem p219019 : Nat.Prime 219019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (173, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p211 .nil)))) (by decide +kernel)
private theorem p5231049797 : Nat.Prime 5231049797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (853, 1), (219019, 1)]) (.cons p2 (.cons p7 (.cons p853 (.cons p219019 .nil)))) (by decide +kernel)
private theorem p23563 : Nat.Prime 23563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p94253 : Nat.Prime 94253 :=
  certified_prime (a:=2) (f:=[(2, 2), (23563, 1)]) (.cons p2 (.cons p23563 .nil)) (by decide +kernel)
private theorem p565519 : Nat.Prime 565519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (94253, 1)]) (.cons p2 (.cons p3 (.cons p94253 .nil))) (by decide +kernel)
private theorem p5231050751 : Nat.Prime 5231050751 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 3), (37, 1), (565519, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p565519 .nil)))) (by decide +kernel)
private theorem row18080 : Covered 18080 18081 :=
  one (certified_pair (j:=18080) (d:=477) p5231049797 p5231050751 (by decide +kernel))
private theorem p12541 : Nat.Prime 12541 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p5231628643 : Nat.Prime 5231628643 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (251, 1), (277, 1), (12541, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p277 (.cons p12541 .nil))))) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p5231629153 : Nat.Prime 5231629153 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 5), (3, 2), (53, 1), (233, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p233 (.cons p1471 .nil))))) (by decide +kernel)
private theorem row18081 : Covered 18081 18082 :=
  one (certified_pair (j:=18081) (d:=255) p5231628643 p5231629153 (by decide +kernel))
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p1348507 : Nat.Prime 1348507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (3943, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p3943 .nil)))) (by decide +kernel)
private theorem p5232207161 : Nat.Prime 5232207161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (97, 1), (1348507, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p1348507 .nil)))) (by decide +kernel)
private theorem p136547 : Nat.Prime 136547 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (1019, 1)]) (.cons p2 (.cons p67 (.cons p1019 .nil))) (by decide +kernel)
private theorem p5232207947 : Nat.Prime 5232207947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (23, 1), (136547, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p136547 .nil))))) (by decide +kernel)
private theorem row18082 : Covered 18082 18083 :=
  one (certified_pair (j:=18082) (d:=393) p5232207161 p5232207947 (by decide +kernel))
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1306237 : Nat.Prime 1306237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p547 .nil)))) (by decide +kernel)
private theorem p5232785423 : Nat.Prime 5232785423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2003, 1), (1306237, 1)]) (.cons p2 (.cons p2003 (.cons p1306237 .nil))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p11579 : Nat.Prime 11579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (827, 1)]) (.cons p2 (.cons p7 (.cons p827 .nil))) (by decide +kernel)
private theorem p972637 : Nat.Prime 972637 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (11579, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11579 .nil)))) (by decide +kernel)
private theorem p5232787061 : Nat.Prime 5232787061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (269, 1), (972637, 1)]) (.cons p2 (.cons p5 (.cons p269 (.cons p972637 .nil)))) (by decide +kernel)
private theorem row18083 : Covered 18083 18084 :=
  one (certified_pair (j:=18083) (d:=819) p5232785423 p5232787061 (by decide +kernel))
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p5233364893 : Nat.Prime 5233364893 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (23, 1), (223, 1), (4049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p223 (.cons p4049 .nil)))))) (by decide +kernel)
private theorem p3792293 : Nat.Prime 3792293 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (31, 1), (257, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p31 (.cons p257 .nil))))) (by decide +kernel)
private theorem p7584587 : Nat.Prime 7584587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3792293, 1)]) (.cons p2 (.cons p3792293 .nil)) (by decide +kernel)
private theorem p5233365031 : Nat.Prime 5233365031 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (7584587, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p7584587 .nil))))) (by decide +kernel)
private theorem row18084 : Covered 18084 18085 :=
  one (certified_pair (j:=18084) (d:=69) p5233364893 p5233365031 (by decide +kernel))
private theorem p2540749 : Nat.Prime 2540749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (29, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p149 .nil))))) (by decide +kernel)
private theorem p25407491 : Nat.Prime 25407491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2540749, 1)]) (.cons p2 (.cons p5 (.cons p2540749 .nil))) (by decide +kernel)
private theorem p5233943147 : Nat.Prime 5233943147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (103, 1), (25407491, 1)]) (.cons p2 (.cons p103 (.cons p25407491 .nil))) (by decide +kernel)
private theorem p13523 : Nat.Prime 13523 :=
  certified_prime (a:=2) (f:=[(2, 1), (6761, 1)]) (.cons p2 (.cons p6761 .nil)) (by decide +kernel)
private theorem p2217773 : Nat.Prime 2217773 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (13523, 1)]) (.cons p2 (.cons p41 (.cons p13523 .nil))) (by decide +kernel)
private theorem p5233944281 : Nat.Prime 5233944281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (59, 1), (2217773, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p2217773 .nil)))) (by decide +kernel)
private theorem row18085 : Covered 18085 18086 :=
  one (certified_pair (j:=18085) (d:=567) p5233943147 p5233944281 (by decide +kernel))
private theorem p44360347 : Nat.Prime 44360347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (281, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p281 (.cons p317 .nil))))) (by decide +kernel)
private theorem p5234520947 : Nat.Prime 5234520947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (44360347, 1)]) (.cons p2 (.cons p59 (.cons p44360347 .nil))) (by decide +kernel)
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p19973 : Nat.Prime 19973 :=
  certified_prime (a:=2) (f:=[(2, 2), (4993, 1)]) (.cons p2 (.cons p4993 .nil)) (by decide +kernel)
private theorem p25165981 : Nat.Prime 25165981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (19973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19973 .nil))))) (by decide +kernel)
private theorem p5234524049 : Nat.Prime 5234524049 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (13, 1), (25165981, 1)]) (.cons p2 (.cons p13 (.cons p25165981 .nil))) (by decide +kernel)
private theorem row18086 : Covered 18086 18087 :=
  one (certified_pair (j:=18086) (d:=1551) p5234520947 p5234524049 (by decide +kernel))
private theorem p1536121 : Nat.Prime 1536121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p251 .nil))))) (by decide +kernel)
private theorem p5235100369 : Nat.Prime 5235100369 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 4), (3, 1), (71, 1), (1536121, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1536121 .nil)))) (by decide +kernel)
private theorem p375761 : Nat.Prime 375761 :=
  certified_prime (a:=12) (f:=[(2, 4), (5, 1), (7, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p61 .nil))))) (by decide +kernel)
private theorem p872517043 : Nat.Prime 872517043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (43, 1), (375761, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p375761 .nil)))) (by decide +kernel)
private theorem p5235102259 : Nat.Prime 5235102259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (872517043, 1)]) (.cons p2 (.cons p3 (.cons p872517043 .nil))) (by decide +kernel)
private theorem row18087 : Covered 18087 18088 :=
  one (certified_pair (j:=18087) (d:=945) p5235100369 p5235102259 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p12491 : Nat.Prime 12491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1249, 1)]) (.cons p2 (.cons p5 (.cons p1249 .nil))) (by decide +kernel)
private theorem p99929 : Nat.Prime 99929 :=
  certified_prime (a:=3) (f:=[(2, 3), (12491, 1)]) (.cons p2 (.cons p12491 .nil)) (by decide +kernel)
private theorem p5235680027 : Nat.Prime 5235680027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (67, 1), (99929, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p67 (.cons p99929 .nil))))) (by decide +kernel)
private theorem p5235680297 : Nat.Prime 5235680297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (59, 1), (71, 1), (2029, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p59 (.cons p71 (.cons p2029 .nil)))))) (by decide +kernel)
private theorem row18088 : Covered 18088 18089 :=
  one (certified_pair (j:=18088) (d:=135) p5235680027 p5235680297 (by decide +kernel))
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p40507 : Nat.Prime 40507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5236258877 : Nat.Prime 5236258877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (1901, 1), (40507, 1)]) (.cons p2 (.cons p17 (.cons p1901 (.cons p40507 .nil)))) (by decide +kernel)
private theorem p9791 : Nat.Prime 9791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p19583 : Nat.Prime 19583 :=
  certified_prime (a:=5) (f:=[(2, 1), (9791, 1)]) (.cons p2 (.cons p9791 .nil)) (by decide +kernel)
private theorem p2618129603 : Nat.Prime 2618129603 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (59, 1), (103, 1), (19583, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p103 (.cons p19583 .nil))))) (by decide +kernel)
private theorem p5236259207 : Nat.Prime 5236259207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2618129603, 1)]) (.cons p2 (.cons p2618129603 .nil)) (by decide +kernel)
private theorem row18089 : Covered 18089 18090 :=
  one (certified_pair (j:=18089) (d:=165) p5236258877 p5236259207 (by decide +kernel))
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p6612169 : Nat.Prime 6612169 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (137, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p2011 .nil)))) (by decide +kernel)
private theorem p5236837849 : Nat.Prime 5236837849 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (11, 1), (6612169, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6612169 .nil)))) (by decide +kernel)
private theorem p9029 : Nat.Prime 9029 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (61, 1)]) (.cons p2 (.cons p37 (.cons p61 .nil))) (by decide +kernel)
private theorem p16111 : Nat.Prime 16111 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p96667 : Nat.Prime 96667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (16111, 1)]) (.cons p2 (.cons p3 (.cons p16111 .nil))) (by decide +kernel)
private theorem p5236838059 : Nat.Prime 5236838059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (9029, 1), (96667, 1)]) (.cons p2 (.cons p3 (.cons p9029 (.cons p96667 .nil)))) (by decide +kernel)
private theorem row18090 : Covered 18090 18091 :=
  one (certified_pair (j:=18090) (d:=105) p5236837849 p5236838059 (by decide +kernel))
private theorem p303337 : Nat.Prime 303337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p383 .nil)))) (by decide +kernel)
private theorem p5237416643 : Nat.Prime 5237416643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (89, 1), (97, 1), (303337, 1)]) (.cons p2 (.cons p89 (.cons p97 (.cons p303337 .nil)))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p10067 : Nat.Prime 10067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (719, 1)]) (.cons p2 (.cons p7 (.cons p719 .nil))) (by decide +kernel)
private theorem p5237417153 : Nat.Prime 5237417153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (11, 1), (739, 1), (10067, 1)]) (.cons p2 (.cons p11 (.cons p739 (.cons p10067 .nil)))) (by decide +kernel)
private theorem row18091 : Covered 18091 18092 :=
  one (certified_pair (j:=18091) (d:=255) p5237416643 p5237417153 (by decide +kernel))
private theorem p40231 : Nat.Prime 40231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p5237995739 : Nat.Prime 5237995739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (40231, 1), (65099, 1)]) (.cons p2 (.cons p40231 (.cons p65099 .nil))) (by decide +kernel)
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p5237996009 : Nat.Prime 5237996009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (29, 1), (1213, 1), (2659, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1213 (.cons p2659 .nil))))) (by decide +kernel)
private theorem row18092 : Covered 18092 18093 :=
  one (certified_pair (j:=18092) (d:=135) p5237995739 p5237996009 (by decide +kernel))
private theorem p8837 : Nat.Prime 8837 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 2)]) (.cons p2 (.cons p47 .nil)) (by decide +kernel)
private theorem p43654781 : Nat.Prime 43654781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (19, 1), (8837, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p8837 .nil))))) (by decide +kernel)
private theorem p5238573721 : Nat.Prime 5238573721 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (43654781, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43654781 .nil)))) (by decide +kernel)
private theorem p107339 : Nat.Prime 107339 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem p1502747 : Nat.Prime 1502747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107339, 1)]) (.cons p2 (.cons p7 (.cons p107339 .nil))) (by decide +kernel)
private theorem p5238576043 : Nat.Prime 5238576043 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (83, 1), (1502747, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p1502747 .nil))))) (by decide +kernel)
private theorem row18093 : Covered 18093 18094 :=
  one (certified_pair (j:=18093) (d:=1161) p5238573721 p5238576043 (by decide +kernel))
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p208931 : Nat.Prime 208931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (1229, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p5239153757 : Nat.Prime 5239153757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (6269, 1), (208931, 1)]) (.cons p2 (.cons p6269 (.cons p208931 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p1521241 : Nat.Prime 1521241 :=
  certified_prime (a:=33) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1811 .nil))))) (by decide +kernel)
private theorem p63892123 : Nat.Prime 63892123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1521241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1521241 .nil)))) (by decide +kernel)
private theorem p5239154087 : Nat.Prime 5239154087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41, 1), (63892123, 1)]) (.cons p2 (.cons p41 (.cons p63892123 .nil))) (by decide +kernel)
private theorem row18094 : Covered 18094 18095 :=
  one (certified_pair (j:=18094) (d:=165) p5239153757 p5239154087 (by decide +kernel))
private theorem p1259551 : Nat.Prime 1259551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 2), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p311 .nil)))) (by decide +kernel)
private theorem p65496653 : Nat.Prime 65496653 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1259551, 1)]) (.cons p2 (.cons p13 (.cons p1259551 .nil))) (by decide +kernel)
private theorem p5239732241 : Nat.Prime 5239732241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (65496653, 1)]) (.cons p2 (.cons p5 (.cons p65496653 .nil))) (by decide +kernel)
private theorem p26423 : Nat.Prime 26423 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1201, 1)]) (.cons p2 (.cons p11 (.cons p1201 .nil))) (by decide +kernel)
private theorem p5239733747 : Nat.Prime 5239733747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (29, 1), (263, 1), (26423, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p263 (.cons p26423 .nil))))) (by decide +kernel)
private theorem row18095 : Covered 18095 18096 :=
  one (certified_pair (j:=18095) (d:=753) p5239732241 p5239733747 (by decide +kernel))
private theorem p2053 : Nat.Prime 2053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p425419 : Nat.Prime 425419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (1447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1447 .nil)))) (by decide +kernel)
private theorem p5240311243 : Nat.Prime 5240311243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (2053, 1), (425419, 1)]) (.cons p2 (.cons p3 (.cons p2053 (.cons p425419 .nil)))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p14699 : Nat.Prime 14699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7349, 1)]) (.cons p2 (.cons p7349 .nil)) (by decide +kernel)
private theorem p29399 : Nat.Prime 29399 :=
  certified_prime (a:=13) (f:=[(2, 1), (14699, 1)]) (.cons p2 (.cons p14699 .nil)) (by decide +kernel)
private theorem p5240312953 : Nat.Prime 5240312953 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (1061, 1), (29399, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1061 (.cons p29399 .nil))))) (by decide +kernel)
private theorem row18096 : Covered 18096 18097 :=
  one (certified_pair (j:=18096) (d:=855) p5240311243 p5240312953 (by decide +kernel))
private theorem p32189 : Nat.Prime 32189 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (619, 1)]) (.cons p2 (.cons p13 (.cons p619 .nil))) (by decide +kernel)
private theorem p772537 : Nat.Prime 772537 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (32189, 1)]) (.cons p2 (.cons p3 (.cons p32189 .nil))) (by decide +kernel)
private theorem p5240891009 : Nat.Prime 5240891009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (53, 1), (772537, 1)]) (.cons p2 (.cons p53 (.cons p772537 .nil))) (by decide +kernel)
private theorem p96799 : Nat.Prime 96799 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p73 .nil))))) (by decide +kernel)
private theorem p5240891459 : Nat.Prime 5240891459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (107, 1), (96799, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p107 (.cons p96799 .nil))))) (by decide +kernel)
private theorem row18097 : Covered 18097 18098 :=
  one (certified_pair (j:=18097) (d:=225) p5240891009 p5240891459 (by decide +kernel))
private theorem p2620734911 : Nat.Prime 2620734911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (131, 1), (641, 1), (3121, 1)]) (.cons p2 (.cons p5 (.cons p131 (.cons p641 (.cons p3121 .nil))))) (by decide +kernel)
private theorem p5241469823 : Nat.Prime 5241469823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2620734911, 1)]) (.cons p2 (.cons p2620734911 .nil)) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p92377 : Nat.Prime 92377 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (1283, 1)]) (.cons p2 (.cons p3 (.cons p1283 .nil))) (by decide +kernel)
private theorem p5241470981 : Nat.Prime 5241470981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (2837, 1), (92377, 1)]) (.cons p2 (.cons p5 (.cons p2837 (.cons p92377 .nil)))) (by decide +kernel)
private theorem row18098 : Covered 18098 18099 :=
  one (certified_pair (j:=18098) (d:=579) p5241469823 p5241470981 (by decide +kernel))
private theorem p364031 : Nat.Prime 364031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (59, 1), (617, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p617 .nil)))) (by decide +kernel)
private theorem p2184187 : Nat.Prime 2184187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (364031, 1)]) (.cons p2 (.cons p3 (.cons p364031 .nil))) (by decide +kernel)
private theorem p873674801 : Nat.Prime 873674801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (2184187, 1)]) (.cons p2 (.cons p5 (.cons p2184187 .nil))) (by decide +kernel)
private theorem p5242048807 : Nat.Prime 5242048807 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (873674801, 1)]) (.cons p2 (.cons p3 (.cons p873674801 .nil))) (by decide +kernel)
private theorem p13237501 : Nat.Prime 13237501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 5), (353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p353 .nil)))) (by decide +kernel)
private theorem p5242050397 : Nat.Prime 5242050397 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (11, 1), (13237501, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13237501 .nil)))) (by decide +kernel)
private theorem row18099 : Covered 18099 18100 :=
  one (certified_pair (j:=18099) (d:=795) p5242048807 p5242050397 (by decide +kernel))
private theorem p11113 : Nat.Prime 11113 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p463 .nil))) (by decide +kernel)
private theorem p44453 : Nat.Prime 44453 :=
  certified_prime (a:=2) (f:=[(2, 2), (11113, 1)]) (.cons p2 (.cons p11113 .nil)) (by decide +kernel)
private theorem p266719 : Nat.Prime 266719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (44453, 1)]) (.cons p2 (.cons p3 (.cons p44453 .nil))) (by decide +kernel)
private theorem p1310657167 : Nat.Prime 1310657167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (13, 1), (266719, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p266719 .nil))))) (by decide +kernel)
private theorem p5242628669 : Nat.Prime 5242628669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1310657167, 1)]) (.cons p2 (.cons p1310657167 .nil)) (by decide +kernel)
private theorem p108377 : Nat.Prime 108377 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5242628999 : Nat.Prime 5242628999 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (19, 2), (67, 1), (108377, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p108377 .nil)))) (by decide +kernel)
private theorem row18100 : Covered 18100 18101 :=
  one (certified_pair (j:=18100) (d:=165) p5242628669 p5242628999 (by decide +kernel))
private theorem p131501 : Nat.Prime 131501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p46814357 : Nat.Prime 46814357 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (131501, 1)]) (.cons p2 (.cons p89 (.cons p131501 .nil))) (by decide +kernel)
private theorem p2621603993 : Nat.Prime 2621603993 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (46814357, 1)]) (.cons p2 (.cons p7 (.cons p46814357 .nil))) (by decide +kernel)
private theorem p5243207987 : Nat.Prime 5243207987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2621603993, 1)]) (.cons p2 (.cons p2621603993 .nil)) (by decide +kernel)
private theorem p5243208209 : Nat.Prime 5243208209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (127, 1), (211, 1), (1747, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p211 (.cons p1747 .nil))))) (by decide +kernel)
private theorem row18101 : Covered 18101 18102 :=
  one (certified_pair (j:=18101) (d:=111) p5243207987 p5243208209 (by decide +kernel))
private theorem p7669 : Nat.Prime 7669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p168719 : Nat.Prime 168719 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (7669, 1)]) (.cons p2 (.cons p11 (.cons p7669 .nil))) (by decide +kernel)
private theorem p5243786521 : Nat.Prime 5243786521 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (37, 1), (168719, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 (.cons p168719 .nil)))))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p30631 : Nat.Prime 30631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p857669 : Nat.Prime 857669 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (30631, 1)]) (.cons p2 (.cons p7 (.cons p30631 .nil))) (by decide +kernel)
private theorem p5243788267 : Nat.Prime 5243788267 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1019, 1), (857669, 1)]) (.cons p2 (.cons p3 (.cons p1019 (.cons p857669 .nil)))) (by decide +kernel)
private theorem row18102 : Covered 18102 18103 :=
  one (certified_pair (j:=18102) (d:=873) p5243786521 p5243788267 (by decide +kernel))
private theorem p21503 : Nat.Prime 21503 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (827, 1)]) (.cons p2 (.cons p13 (.cons p827 .nil))) (by decide +kernel)
private theorem p5244366671 : Nat.Prime 5244366671 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (29, 3), (21503, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p21503 .nil)))) (by decide +kernel)
private theorem p8821 : Nat.Prime 8821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p148633 : Nat.Prime 148633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (11, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p563 .nil)))) (by decide +kernel)
private theorem p5244366773 : Nat.Prime 5244366773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (8821, 1), (148633, 1)]) (.cons p2 (.cons p8821 (.cons p148633 .nil))) (by decide +kernel)
private theorem row18103 : Covered 18103 18104 :=
  one (certified_pair (j:=18103) (d:=51) p5244366671 p5244366773 (by decide +kernel))
private theorem p39563 : Nat.Prime 39563 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (151, 1)]) (.cons p2 (.cons p131 (.cons p151 .nil))) (by decide +kernel)
private theorem p5244946037 : Nat.Prime 5244946037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (131, 1), (39563, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p131 (.cons p39563 .nil))))) (by decide +kernel)
private theorem p67369 : Nat.Prime 67369 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 .nil)))) (by decide +kernel)
private theorem p5244946127 : Nat.Prime 5244946127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (67, 1), (83, 1), (67369, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p83 (.cons p67369 .nil))))) (by decide +kernel)
private theorem row18104 : Covered 18104 18105 :=
  one (certified_pair (j:=18104) (d:=45) p5244946037 p5244946127 (by decide +kernel))
private theorem p14461 : Nat.Prime 14461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 .nil)))) (by decide +kernel)
private theorem p5245525297 : Nat.Prime 5245525297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (11, 1), (229, 1), (14461, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p229 (.cons p14461 .nil))))) (by decide +kernel)
private theorem p5245525651 : Nat.Prime 5245525651 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 2), (41, 1), (569, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p569 (.cons p1499 .nil)))))) (by decide +kernel)
private theorem row18105 : Covered 18105 18106 :=
  one (certified_pair (j:=18105) (d:=177) p5245525297 p5245525651 (by decide +kernel))
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p55809619 : Nat.Prime 55809619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1433, 1), (6491, 1)]) (.cons p2 (.cons p3 (.cons p1433 (.cons p6491 .nil)))) (by decide +kernel)
private theorem p5246104187 : Nat.Prime 5246104187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (55809619, 1)]) (.cons p2 (.cons p47 (.cons p55809619 .nil))) (by decide +kernel)
private theorem p21601 : Nat.Prime 21601 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15250307 : Nat.Prime 15250307 :=
  certified_prime (a:=2) (f:=[(2, 1), (353, 1), (21601, 1)]) (.cons p2 (.cons p353 (.cons p21601 .nil))) (by decide +kernel)
private theorem p5246105609 : Nat.Prime 5246105609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (15250307, 1)]) (.cons p2 (.cons p43 (.cons p15250307 .nil))) (by decide +kernel)
private theorem row18106 : Covered 18106 18107 :=
  one (certified_pair (j:=18106) (d:=711) p5246104187 p5246105609 (by decide +kernel))
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p11443 : Nat.Prime 11443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p1907 .nil))) (by decide +kernel)
private theorem p229253 : Nat.Prime 229253 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (1549, 1)]) (.cons p2 (.cons p37 (.cons p1549 .nil))) (by decide +kernel)
private theorem p5246684159 : Nat.Prime 5246684159 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (11443, 1), (229253, 1)]) (.cons p2 (.cons p11443 (.cons p229253 .nil))) (by decide +kernel)
private theorem p70951 : Nat.Prime 70951 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p43 .nil))))) (by decide +kernel)
private theorem p5246684549 : Nat.Prime 5246684549 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (7, 1), (19, 1), (139, 1), (70951, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p139 (.cons p70951 .nil))))) (by decide +kernel)
private theorem row18107 : Covered 18107 18108 :=
  one (certified_pair (j:=18107) (d:=195) p5246684159 p5246684549 (by decide +kernel))
private theorem p874543931 : Nat.Prime 874543931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (167, 1), (40283, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p167 (.cons p40283 .nil))))) (by decide +kernel)
private theorem p5247263587 : Nat.Prime 5247263587 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (874543931, 1)]) (.cons p2 (.cons p3 (.cons p874543931 .nil))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p48073 : Nat.Prime 48073 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p2003 .nil))) (by decide +kernel)
private theorem p5247264097 : Nat.Prime 5247264097 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (379, 1), (48073, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p48073 .nil)))) (by decide +kernel)
private theorem row18108 : Covered 18108 18109 :=
  one (certified_pair (j:=18108) (d:=255) p5247263587 p5247264097 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p34057 : Nat.Prime 34057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5247843131 : Nat.Prime 5247843131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (811, 1), (34057, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p811 (.cons p34057 .nil))))) (by decide +kernel)
private theorem p20499389 : Nat.Prime 20499389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (199, 1), (283, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p199 (.cons p283 .nil))))) (by decide +kernel)
private theorem p655980449 : Nat.Prime 655980449 :=
  certified_prime (a:=3) (f:=[(2, 5), (20499389, 1)]) (.cons p2 (.cons p20499389 .nil)) (by decide +kernel)
private theorem p5247843593 : Nat.Prime 5247843593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (655980449, 1)]) (.cons p2 (.cons p655980449 .nil)) (by decide +kernel)
private theorem row18109 : Covered 18109 18110 :=
  one (certified_pair (j:=18109) (d:=231) p5247843131 p5247843593 (by decide +kernel))
private theorem p11467 : Nat.Prime 11467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p45869 : Nat.Prime 45869 :=
  certified_prime (a:=2) (f:=[(2, 2), (11467, 1)]) (.cons p2 (.cons p11467 .nil)) (by decide +kernel)
private theorem p5248422719 : Nat.Prime 5248422719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (743, 1), (45869, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p743 (.cons p45869 .nil))))) (by decide +kernel)
private theorem p6037 : Nat.Prime 6037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p27335537 : Nat.Prime 27335537 :=
  certified_prime (a:=3) (f:=[(2, 4), (283, 1), (6037, 1)]) (.cons p2 (.cons p283 (.cons p6037 .nil))) (by decide +kernel)
private theorem p1312105777 : Nat.Prime 1312105777 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (27335537, 1)]) (.cons p2 (.cons p3 (.cons p27335537 .nil))) (by decide +kernel)
private theorem p5248423109 : Nat.Prime 5248423109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1312105777, 1)]) (.cons p2 (.cons p1312105777 .nil)) (by decide +kernel)
private theorem row18110 : Covered 18110 18111 :=
  one (certified_pair (j:=18110) (d:=195) p5248422719 p5248423109 (by decide +kernel))
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p46219 : Nat.Prime 46219 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7703, 1)]) (.cons p2 (.cons p3 (.cons p7703 .nil))) (by decide +kernel)
private theorem p2403389 : Nat.Prime 2403389 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (46219, 1)]) (.cons p2 (.cons p13 (.cons p46219 .nil))) (by decide +kernel)
private theorem p33647447 : Nat.Prime 33647447 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (2403389, 1)]) (.cons p2 (.cons p7 (.cons p2403389 .nil))) (by decide +kernel)
private theorem p874833623 : Nat.Prime 874833623 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (33647447, 1)]) (.cons p2 (.cons p13 (.cons p33647447 .nil))) (by decide +kernel)
private theorem p5249001739 : Nat.Prime 5249001739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (874833623, 1)]) (.cons p2 (.cons p3 (.cons p874833623 .nil))) (by decide +kernel)
private theorem p3471563 : Nat.Prime 3471563 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (43, 1), (1091, 1)]) (.cons p2 (.cons p37 (.cons p43 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p5249003257 : Nat.Prime 5249003257 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (3471563, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3471563 .nil)))) (by decide +kernel)
private theorem row18111 : Covered 18111 18112 :=
  one (certified_pair (j:=18111) (d:=759) p5249001739 p5249003257 (by decide +kernel))
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p392111 : Nat.Prime 392111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (113, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p347 .nil)))) (by decide +kernel)
private theorem p5249582069 : Nat.Prime 5249582069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3347, 1), (392111, 1)]) (.cons p2 (.cons p3347 (.cons p392111 .nil))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p44491 : Nat.Prime 44491 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1483 .nil)))) (by decide +kernel)
private theorem p61041653 : Nat.Prime 61041653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (44491, 1)]) (.cons p2 (.cons p7 (.cons p44491 .nil))) (by decide +kernel)
private theorem p5249582159 : Nat.Prime 5249582159 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (43, 1), (61041653, 1)]) (.cons p2 (.cons p43 (.cons p61041653 .nil))) (by decide +kernel)
private theorem row18112 : Covered 18112 18113 :=
  one (certified_pair (j:=18112) (d:=45) p5249582069 p5249582159 (by decide +kernel))
private theorem p93887 : Nat.Prime 93887 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (157, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p157 .nil)))) (by decide +kernel)
private theorem p11266441 : Nat.Prime 11266441 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (93887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p93887 .nil)))) (by decide +kernel)
private theorem p5250161507 : Nat.Prime 5250161507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (233, 1), (11266441, 1)]) (.cons p2 (.cons p233 (.cons p11266441 .nil))) (by decide +kernel)
private theorem p5250162017 : Nat.Prime 5250162017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (11, 1), (109, 1), (193, 1), (709, 1)]) (.cons p2 (.cons p11 (.cons p109 (.cons p193 (.cons p709 .nil))))) (by decide +kernel)
private theorem row18113 : Covered 18113 18114 :=
  one (certified_pair (j:=18113) (d:=255) p5250161507 p5250162017 (by decide +kernel))
private theorem p570113 : Nat.Prime 570113 :=
  certified_prime (a:=3) (f:=[(2, 8), (17, 1), (131, 1)]) (.cons p2 (.cons p17 (.cons p131 .nil))) (by decide +kernel)
private theorem p5250740731 : Nat.Prime 5250740731 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (307, 1), (570113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p307 (.cons p570113 .nil))))) (by decide +kernel)
private theorem p7457 : Nat.Prime 7457 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p14669 : Nat.Prime 14669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (193, 1)]) (.cons p2 (.cons p19 (.cons p193 .nil))) (by decide +kernel)
private theorem p29339 : Nat.Prime 29339 :=
  certified_prime (a:=2) (f:=[(2, 1), (14669, 1)]) (.cons p2 (.cons p14669 .nil)) (by decide +kernel)
private theorem p5250742153 : Nat.Prime 5250742153 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 1), (7457, 1), (29339, 1)]) (.cons p2 (.cons p3 (.cons p7457 (.cons p29339 .nil)))) (by decide +kernel)
private theorem row18114 : Covered 18114 18115 :=
  one (certified_pair (j:=18114) (d:=711) p5250740731 p5250742153 (by decide +kernel))
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p5251320989 : Nat.Prime 5251320989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (593, 1), (827, 1), (2677, 1)]) (.cons p2 (.cons p593 (.cons p827 (.cons p2677 .nil)))) (by decide +kernel)
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p5251321319 : Nat.Prime 5251321319 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (17, 2), (1657, 1), (5483, 1)]) (.cons p2 (.cons p17 (.cons p1657 (.cons p5483 .nil)))) (by decide +kernel)
private theorem row18115 : Covered 18115 18116 :=
  one (certified_pair (j:=18115) (d:=165) p5251320989 p5251321319 (by decide +kernel))
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p14723 : Nat.Prime 14723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (433, 1)]) (.cons p2 (.cons p17 (.cons p433 .nil))) (by decide +kernel)
private theorem p5251900223 : Nat.Prime 5251900223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (3023, 1), (14723, 1)]) (.cons p2 (.cons p59 (.cons p3023 (.cons p14723 .nil)))) (by decide +kernel)
private theorem p25147 : Nat.Prime 25147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p5733517 : Nat.Prime 5733517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (25147, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p25147 .nil)))) (by decide +kernel)
private theorem p5251901573 : Nat.Prime 5251901573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (229, 1), (5733517, 1)]) (.cons p2 (.cons p229 (.cons p5733517 .nil))) (by decide +kernel)
private theorem row18116 : Covered 18116 18117 :=
  one (certified_pair (j:=18116) (d:=675) p5251900223 p5251901573 (by decide +kernel))
private theorem p139753 : Nat.Prime 139753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p1677037 : Nat.Prime 1677037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139753, 1)]) (.cons p2 (.cons p3 (.cons p139753 .nil))) (by decide +kernel)
private theorem p10062223 : Nat.Prime 10062223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1677037, 1)]) (.cons p2 (.cons p3 (.cons p1677037 .nil))) (by decide +kernel)
private theorem p5252480407 : Nat.Prime 5252480407 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (10062223, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p10062223 .nil)))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p9467 : Nat.Prime 9467 :=
  certified_prime (a:=2) (f:=[(2, 1), (4733, 1)]) (.cons p2 (.cons p4733 .nil)) (by decide +kernel)
private theorem p5252480941 : Nat.Prime 5252480941 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1321, 1), (9467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1321 (.cons p9467 .nil)))))) (by decide +kernel)
private theorem row18117 : Covered 18117 18118 :=
  one (certified_pair (j:=18117) (d:=267) p5252480407 p5252480941 (by decide +kernel))
private theorem p11287 : Nat.Prime 11287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p20519767 : Nat.Prime 20519767 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (101, 1), (11287, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p11287 .nil)))) (by decide +kernel)
private theorem p5253060353 : Nat.Prime 5253060353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (20519767, 1)]) (.cons p2 (.cons p20519767 .nil)) (by decide +kernel)
private theorem p28297 : Nat.Prime 28297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p962099 : Nat.Prime 962099 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (28297, 1)]) (.cons p2 (.cons p17 (.cons p28297 .nil))) (by decide +kernel)
private theorem p75043723 : Nat.Prime 75043723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (962099, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p962099 .nil)))) (by decide +kernel)
private theorem p5253060611 : Nat.Prime 5253060611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (75043723, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p75043723 .nil)))) (by decide +kernel)
private theorem row18118 : Covered 18118 18119 :=
  one (certified_pair (j:=18118) (d:=129) p5253060353 p5253060611 (by decide +kernel))
private theorem p17351 : Nat.Prime 17351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (347, 1)]) (.cons p2 (.cons p5 (.cons p347 .nil))) (by decide +kernel)
private theorem p5253639887 : Nat.Prime 5253639887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (13763, 1), (17351, 1)]) (.cons p2 (.cons p11 (.cons p13763 (.cons p17351 .nil)))) (by decide +kernel)
private theorem p335653 : Nat.Prime 335653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (83, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p337 .nil)))) (by decide +kernel)
private theorem p5253640757 : Nat.Prime 5253640757 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (7, 1), (13, 1), (43, 1), (335653, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p43 (.cons p335653 .nil))))) (by decide +kernel)
private theorem row18119 : Covered 18119 18120 :=
  one (certified_pair (j:=18119) (d:=435) p5253639887 p5253640757 (by decide +kernel))
private theorem p1744429 : Nat.Prime 1744429 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1093 .nil))))) (by decide +kernel)
private theorem p5254220149 : Nat.Prime 5254220149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (251, 1), (1744429, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p1744429 .nil)))) (by decide +kernel)
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p17317 : Nat.Prime 17317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5254220239 : Nat.Prime 5254220239 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (61, 1), (829, 1), (17317, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p829 (.cons p17317 .nil))))) (by decide +kernel)
private theorem row18120 : Covered 18120 18121 :=
  one (certified_pair (j:=18120) (d:=45) p5254220149 p5254220239 (by decide +kernel))
private theorem p6043 : Nat.Prime 6043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p187671409 : Nat.Prime 187671409 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (647, 1), (6043, 1)]) (.cons p2 (.cons p3 (.cons p647 (.cons p6043 .nil)))) (by decide +kernel)
private theorem p5254799453 : Nat.Prime 5254799453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (187671409, 1)]) (.cons p2 (.cons p7 (.cons p187671409 .nil))) (by decide +kernel)
private theorem p93329 : Nat.Prime 93329 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (307, 1)]) (.cons p2 (.cons p19 (.cons p307 .nil))) (by decide +kernel)
private theorem p1119949 : Nat.Prime 1119949 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (93329, 1)]) (.cons p2 (.cons p3 (.cons p93329 .nil))) (by decide +kernel)
private theorem p154552963 : Nat.Prime 154552963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (1119949, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1119949 .nil)))) (by decide +kernel)
private theorem p5254800743 : Nat.Prime 5254800743 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (154552963, 1)]) (.cons p2 (.cons p17 (.cons p154552963 .nil))) (by decide +kernel)
private theorem row18121 : Covered 18121 18122 :=
  one (certified_pair (j:=18121) (d:=645) p5254799453 p5254800743 (by decide +kernel))
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p1313844757 : Nat.Prime 1313844757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (373, 1), (2207, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p373 (.cons p2207 .nil)))))) (by decide +kernel)
private theorem p5255379029 : Nat.Prime 5255379029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1313844757, 1)]) (.cons p2 (.cons p1313844757 .nil)) (by decide +kernel)
private theorem p48221 : Nat.Prime 48221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2411, 1)]) (.cons p2 (.cons p5 (.cons p2411 .nil))) (by decide +kernel)
private theorem p96443 : Nat.Prime 96443 :=
  certified_prime (a:=2) (f:=[(2, 1), (48221, 1)]) (.cons p2 (.cons p48221 .nil)) (by decide +kernel)
private theorem p578659 : Nat.Prime 578659 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (96443, 1)]) (.cons p2 (.cons p3 (.cons p96443 .nil))) (by decide +kernel)
private theorem p5255381039 : Nat.Prime 5255381039 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (19, 1), (239, 1), (578659, 1)]) (.cons p2 (.cons p19 (.cons p239 (.cons p578659 .nil)))) (by decide +kernel)
private theorem row18122 : Covered 18122 18123 :=
  one (certified_pair (j:=18122) (d:=1005) p5255379029 p5255381039 (by decide +kernel))
private theorem p422369 : Nat.Prime 422369 :=
  certified_prime (a:=3) (f:=[(2, 5), (67, 1), (197, 1)]) (.cons p2 (.cons p67 (.cons p197 .nil))) (by decide +kernel)
private theorem p5255959837 : Nat.Prime 5255959837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (61, 1), (422369, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p422369 .nil))))) (by decide +kernel)
private theorem p75083 : Nat.Prime 75083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p173 .nil)))) (by decide +kernel)
private theorem p5255960167 : Nat.Prime 5255960167 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (3889, 1), (75083, 1)]) (.cons p2 (.cons p3 (.cons p3889 (.cons p75083 .nil)))) (by decide +kernel)
private theorem row18123 : Covered 18123 18124 :=
  one (certified_pair (j:=18123) (d:=165) p5255959837 p5255960167 (by decide +kernel))
private theorem p38237 : Nat.Prime 38237 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (79, 1)]) (.cons p2 (.cons p11 (.cons p79 .nil))) (by decide +kernel)
private theorem p229423 : Nat.Prime 229423 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (38237, 1)]) (.cons p2 (.cons p3 (.cons p38237 .nil))) (by decide +kernel)
private theorem p5256539777 : Nat.Prime 5256539777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (179, 1), (229423, 1)]) (.cons p2 (.cons p179 (.cons p229423 .nil))) (by decide +kernel)
private theorem p322013 : Nat.Prime 322013 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 2), (223, 1)]) (.cons p2 (.cons p19 (.cons p223 .nil))) (by decide +kernel)
private theorem p375467159 : Nat.Prime 375467159 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (53, 1), (322013, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p322013 .nil)))) (by decide +kernel)
private theorem p5256540227 : Nat.Prime 5256540227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (375467159, 1)]) (.cons p2 (.cons p7 (.cons p375467159 .nil))) (by decide +kernel)
private theorem row18124 : Covered 18124 18125 :=
  one (certified_pair (j:=18124) (d:=225) p5256539777 p5256540227 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p68041 : Nat.Prime 68041 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 5), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p657139979 : Nat.Prime 657139979 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (439, 1), (68041, 1)]) (.cons p2 (.cons p11 (.cons p439 (.cons p68041 .nil)))) (by decide +kernel)
private theorem p1314279959 : Nat.Prime 1314279959 :=
  certified_prime (a:=11) (f:=[(2, 1), (657139979, 1)]) (.cons p2 (.cons p657139979 .nil)) (by decide +kernel)
private theorem p2628559919 : Nat.Prime 2628559919 :=
  certified_prime (a:=13) (f:=[(2, 1), (1314279959, 1)]) (.cons p2 (.cons p1314279959 .nil)) (by decide +kernel)
private theorem p5257119839 : Nat.Prime 5257119839 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (2628559919, 1)]) (.cons p2 (.cons p2628559919 .nil)) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p55259 : Nat.Prime 55259 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (3947, 1)]) (.cons p2 (.cons p7 (.cons p3947 .nil))) (by decide +kernel)
private theorem p1314280057 : Nat.Prime 1314280057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (991, 1), (55259, 1)]) (.cons p2 (.cons p3 (.cons p991 (.cons p55259 .nil)))) (by decide +kernel)
private theorem p5257120229 : Nat.Prime 5257120229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1314280057, 1)]) (.cons p2 (.cons p1314280057 .nil)) (by decide +kernel)
private theorem row18125 : Covered 18125 18126 :=
  one (certified_pair (j:=18125) (d:=195) p5257119839 p5257120229 (by decide +kernel))
private theorem p54767707 : Nat.Prime 54767707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (863, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p863 (.cons p1511 .nil))))) (by decide +kernel)
private theorem p5257699873 : Nat.Prime 5257699873 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (54767707, 1)]) (.cons p2 (.cons p3 (.cons p54767707 .nil))) (by decide +kernel)
private theorem p231821 : Nat.Prime 231821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (67, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p173 .nil)))) (by decide +kernel)
private theorem p125183341 : Nat.Prime 125183341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (231821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p231821 .nil)))) (by decide +kernel)
private theorem p5257700323 : Nat.Prime 5257700323 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (125183341, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p125183341 .nil)))) (by decide +kernel)
private theorem row18126 : Covered 18126 18127 :=
  one (certified_pair (j:=18126) (d:=225) p5257699873 p5257700323 (by decide +kernel))
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p963761 : Nat.Prime 963761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (1721, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p5258280017 : Nat.Prime 5258280017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (31, 1), (963761, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p963761 .nil)))) (by decide +kernel)
private theorem p102761 : Nat.Prime 102761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p367 .nil)))) (by decide +kernel)
private theorem p5258280371 : Nat.Prime 5258280371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (43, 1), (102761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p43 (.cons p102761 .nil)))))) (by decide +kernel)
private theorem row18127 : Covered 18127 18128 :=
  one (certified_pair (j:=18127) (d:=177) p5258280017 p5258280371 (by decide +kernel))
private theorem p710081 : Nat.Prime 710081 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p317 .nil)))) (by decide +kernel)
private theorem p5258859887 : Nat.Prime 5258859887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (23, 2), (710081, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p710081 .nil)))) (by decide +kernel)
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p7963 : Nat.Prime 7963 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1327, 1)]) (.cons p2 (.cons p3 (.cons p1327 .nil))) (by decide +kernel)
private theorem p165103 : Nat.Prime 165103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (3931, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3931 .nil)))) (by decide +kernel)
private theorem p5258860757 : Nat.Prime 5258860757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7963, 1), (165103, 1)]) (.cons p2 (.cons p7963 (.cons p165103 .nil))) (by decide +kernel)
private theorem row18128 : Covered 18128 18129 :=
  one (certified_pair (j:=18128) (d:=435) p5258859887 p5258860757 (by decide +kernel))
private theorem p18257 : Nat.Prime 18257 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (163, 1)]) (.cons p2 (.cons p7 (.cons p163 .nil))) (by decide +kernel)
private theorem p5259440047 : Nat.Prime 5259440047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (19, 3), (18257, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p18257 .nil))))) (by decide +kernel)
private theorem p8116421 : Nat.Prime 8116421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (19, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p31 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p48698527 : Nat.Prime 48698527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (8116421, 1)]) (.cons p2 (.cons p3 (.cons p8116421 .nil))) (by decide +kernel)
private theorem p5259440917 : Nat.Prime 5259440917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (48698527, 1)]) (.cons p2 (.cons p3 (.cons p48698527 .nil))) (by decide +kernel)
private theorem row18129 : Covered 18129 18130 :=
  one (certified_pair (j:=18129) (d:=435) p5259440047 p5259440917 (by decide +kernel))
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p17302699 : Nat.Prime 17302699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (53, 1), (2591, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p2591 .nil))))) (by decide +kernel)
private theorem p5260020497 : Nat.Prime 5260020497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (17302699, 1)]) (.cons p2 (.cons p19 (.cons p17302699 .nil))) (by decide +kernel)
private theorem p246371 : Nat.Prime 246371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (71, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p347 .nil)))) (by decide +kernel)
private theorem p5260020851 : Nat.Prime 5260020851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (61, 1), (246371, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p246371 .nil))))) (by decide +kernel)
private theorem row18130 : Covered 18130 18131 :=
  one (certified_pair (j:=18130) (d:=177) p5260020497 p5260020851 (by decide +kernel))
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p4723 : Nat.Prime 4723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p787 .nil))) (by decide +kernel)
private theorem p19889 : Nat.Prime 19889 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p39779 : Nat.Prime 39779 :=
  certified_prime (a:=2) (f:=[(2, 1), (19889, 1)]) (.cons p2 (.cons p19889 .nil)) (by decide +kernel)
private theorem p79559 : Nat.Prime 79559 :=
  certified_prime (a:=7) (f:=[(2, 1), (39779, 1)]) (.cons p2 (.cons p39779 .nil)) (by decide +kernel)
private theorem p5260600199 : Nat.Prime 5260600199 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (4723, 1), (79559, 1)]) (.cons p2 (.cons p7 (.cons p4723 (.cons p79559 .nil)))) (by decide +kernel)
private theorem p745973 : Nat.Prime 745973 :=
  certified_prime (a:=2) (f:=[(2, 2), (251, 1), (743, 1)]) (.cons p2 (.cons p251 (.cons p743 .nil))) (by decide +kernel)
private theorem p5260601597 : Nat.Prime 5260601597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (43, 1), (745973, 1)]) (.cons p2 (.cons p41 (.cons p43 (.cons p745973 .nil)))) (by decide +kernel)
private theorem row18131 : Covered 18131 18132 :=
  one (certified_pair (j:=18131) (d:=699) p5260600199 p5260601597 (by decide +kernel))
private theorem p12011 : Nat.Prime 12011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p1201 .nil))) (by decide +kernel)
private theorem p24023 : Nat.Prime 24023 :=
  certified_prime (a:=5) (f:=[(2, 1), (12011, 1)]) (.cons p2 (.cons p12011 .nil)) (by decide +kernel)
private theorem p5261181139 : Nat.Prime 5261181139 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (23, 3), (24023, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p24023 .nil)))) (by decide +kernel)
private theorem p6763 : Nat.Prime 6763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5261181169 : Nat.Prime 5261181169 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (19, 1), (853, 1), (6763, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p853 (.cons p6763 .nil))))) (by decide +kernel)
private theorem row18132 : Covered 18132 18133 :=
  one (certified_pair (j:=18132) (d:=15) p5261181139 p5261181169 (by decide +kernel))
private theorem p285841 : Nat.Prime 285841 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (5, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p397 .nil)))) (by decide +kernel)
private theorem p22295599 : Nat.Prime 22295599 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (285841, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p285841 .nil)))) (by decide +kernel)
private theorem p2630880683 : Nat.Prime 2630880683 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (22295599, 1)]) (.cons p2 (.cons p59 (.cons p22295599 .nil))) (by decide +kernel)
private theorem p5261761367 : Nat.Prime 5261761367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2630880683, 1)]) (.cons p2 (.cons p2630880683 .nil)) (by decide +kernel)
private theorem p7681 : Nat.Prime 7681 :=
  certified_prime (a:=17) (f:=[(2, 9), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15569 : Nat.Prime 15569 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p139 .nil))) (by decide +kernel)
private theorem p5261761517 : Nat.Prime 5261761517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (7681, 1), (15569, 1)]) (.cons p2 (.cons p11 (.cons p7681 (.cons p15569 .nil)))) (by decide +kernel)
private theorem row18133 : Covered 18133 18134 :=
  one (certified_pair (j:=18133) (d:=75) p5261761367 p5261761517 (by decide +kernel))
private theorem p2501113 : Nat.Prime 2501113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p197 .nil)))) (by decide +kernel)
private theorem p5262341753 : Nat.Prime 5262341753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (263, 1), (2501113, 1)]) (.cons p2 (.cons p263 (.cons p2501113 .nil))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p72077 : Nat.Prime 72077 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (487, 1)]) (.cons p2 (.cons p37 (.cons p487 .nil))) (by decide +kernel)
private theorem p5262341771 : Nat.Prime 5262341771 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 2), (149, 1), (72077, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p149 (.cons p72077 .nil))))) (by decide +kernel)
private theorem row18134 : Covered 18134 18135 :=
  one (certified_pair (j:=18134) (d:=9) p5262341753 p5262341771 (by decide +kernel))
private theorem p24365377 : Nat.Prime 24365377 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 2), (7, 1), (6043, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6043 .nil)))) (by decide +kernel)
private theorem p97461509 : Nat.Prime 97461509 :=
  certified_prime (a:=2) (f:=[(2, 2), (24365377, 1)]) (.cons p2 (.cons p24365377 .nil)) (by decide +kernel)
private theorem p5262921487 : Nat.Prime 5262921487 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (97461509, 1)]) (.cons p2 (.cons p3 (.cons p97461509 .nil))) (by decide +kernel)
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p87715379 : Nat.Prime 87715379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3361, 1), (13049, 1)]) (.cons p2 (.cons p3361 (.cons p13049 .nil))) (by decide +kernel)
private theorem p5262922741 : Nat.Prime 5262922741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (87715379, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p87715379 .nil)))) (by decide +kernel)
private theorem row18135 : Covered 18135 18136 :=
  one (certified_pair (j:=18135) (d:=627) p5262921487 p5262922741 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p408911 : Nat.Prime 408911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (103, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p397 .nil)))) (by decide +kernel)
private theorem p5263502393 : Nat.Prime 5263502393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1609, 1), (408911, 1)]) (.cons p2 (.cons p1609 (.cons p408911 .nil))) (by decide +kernel)
private theorem p31707847 : Nat.Prime 31707847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (23, 1), (29, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p29 (.cons p139 .nil)))))) (by decide +kernel)
private theorem p5263502603 : Nat.Prime 5263502603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (83, 1), (31707847, 1)]) (.cons p2 (.cons p83 (.cons p31707847 .nil))) (by decide +kernel)
private theorem row18136 : Covered 18136 18137 :=
  one (certified_pair (j:=18136) (d:=105) p5263502393 p5263502603 (by decide +kernel))
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p15313 : Nat.Prime 15313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p61253 : Nat.Prime 61253 :=
  certified_prime (a:=2) (f:=[(2, 2), (15313, 1)]) (.cons p2 (.cons p15313 .nil)) (by decide +kernel)
private theorem p5264082821 : Nat.Prime 5264082821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (4297, 1), (61253, 1)]) (.cons p2 (.cons p5 (.cons p4297 (.cons p61253 .nil)))) (by decide +kernel)
private theorem p28081 : Nat.Prime 28081 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p280811 : Nat.Prime 280811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (28081, 1)]) (.cons p2 (.cons p5 (.cons p28081 .nil))) (by decide +kernel)
private theorem p5264083007 : Nat.Prime 5264083007 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (7, 1), (13, 1), (103, 1), (280811, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p103 (.cons p280811 .nil))))) (by decide +kernel)
private theorem row18137 : Covered 18137 18138 :=
  one (certified_pair (j:=18137) (d:=93) p5264082821 p5264083007 (by decide +kernel))
private theorem p3988381 : Nat.Prime 3988381 :=
  certified_prime (a:=21) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (6043, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p6043 .nil))))) (by decide +kernel)
private theorem p877443821 : Nat.Prime 877443821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (3988381, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3988381 .nil)))) (by decide +kernel)
private theorem p5264662927 : Nat.Prime 5264662927 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (877443821, 1)]) (.cons p2 (.cons p3 (.cons p877443821 .nil))) (by decide +kernel)
private theorem p5264663797 : Nat.Prime 5264663797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (2293, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2293 (.cons p3037 .nil))))) (by decide +kernel)
private theorem row18138 : Covered 18138 18139 :=
  one (certified_pair (j:=18138) (d:=435) p5264662927 p5264663797 (by decide +kernel))
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5265243443 : Nat.Prime 5265243443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (593, 1), (967, 1), (4591, 1)]) (.cons p2 (.cons p593 (.cons p967 (.cons p4591 .nil)))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p69499 : Nat.Prime 69499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5265244241 : Nat.Prime 5265244241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (947, 1), (69499, 1)]) (.cons p2 (.cons p5 (.cons p947 (.cons p69499 .nil)))) (by decide +kernel)
private theorem row18139 : Covered 18139 18140 :=
  one (certified_pair (j:=18139) (d:=399) p5265243443 p5265244241 (by decide +kernel))
private theorem p41411 : Nat.Prime 41411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (101, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p101 .nil)))) (by decide +kernel)
private theorem p5265822761 : Nat.Prime 5265822761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (17, 2), (41411, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p41411 .nil))))) (by decide +kernel)
private theorem p22073 : Nat.Prime 22073 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p1898279 : Nat.Prime 1898279 :=
  certified_prime (a:=13) (f:=[(2, 1), (43, 1), (22073, 1)]) (.cons p2 (.cons p43 (.cons p22073 .nil))) (by decide +kernel)
private theorem p5265825947 : Nat.Prime 5265825947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (73, 1), (1898279, 1)]) (.cons p2 (.cons p19 (.cons p73 (.cons p1898279 .nil)))) (by decide +kernel)
private theorem row18140 : Covered 18140 18141 :=
  one (certified_pair (j:=18140) (d:=1593) p5265822761 p5265825947 (by decide +kernel))
private theorem p17299 : Nat.Prime 17299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 2)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p5266403767 : Nat.Prime 5266403767 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 2), (13, 1), (1301, 1), (17299, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1301 (.cons p17299 .nil))))) (by decide +kernel)
private theorem p6329 : Nat.Prime 6329 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p265819 : Nat.Prime 265819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (6329, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6329 .nil)))) (by decide +kernel)
private theorem p5266406029 : Nat.Prime 5266406029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (127, 1), (265819, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p127 (.cons p265819 .nil))))) (by decide +kernel)
private theorem row18141 : Covered 18141 18142 :=
  one (certified_pair (j:=18141) (d:=1131) p5266403767 p5266406029 (by decide +kernel))
private theorem p15241 : Nat.Prime 15241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p5266984781 : Nat.Prime 5266984781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (467, 1), (15241, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p467 (.cons p15241 .nil))))) (by decide +kernel)
private theorem p6343 : Nat.Prime 6343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p151 .nil)))) (by decide +kernel)
private theorem p5266986167 : Nat.Prime 5266986167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (109, 1), (293, 1), (6343, 1)]) (.cons p2 (.cons p13 (.cons p109 (.cons p293 (.cons p6343 .nil))))) (by decide +kernel)
private theorem row18142 : Covered 18142 18143 :=
  one (certified_pair (j:=18142) (d:=693) p5266984781 p5266986167 (by decide +kernel))
private theorem p8154127 : Nat.Prime 8154127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (613, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p613 (.cons p739 .nil)))) (by decide +kernel)
private theorem p5267566043 : Nat.Prime 5267566043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (19, 1), (8154127, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p8154127 .nil)))) (by decide +kernel)
private theorem p5267566121 : Nat.Prime 5267566121 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (53, 1), (73, 1), (101, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p73 (.cons p101 (.cons p337 .nil)))))) (by decide +kernel)
private theorem row18143 : Covered 18143 18144 :=
  one (certified_pair (j:=18143) (d:=39) p5267566043 p5267566121 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p278561 : Nat.Prime 278561 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (1741, 1)]) (.cons p2 (.cons p5 (.cons p1741 .nil))) (by decide +kernel)
private theorem p5268145633 : Nat.Prime 5268145633 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (197, 1), (278561, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p278561 .nil)))) (by decide +kernel)
private theorem p4283047 : Nat.Prime 4283047 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (37, 1), (59, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p59 (.cons p109 .nil))))) (by decide +kernel)
private theorem p5268147811 : Nat.Prime 5268147811 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (4283047, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p4283047 .nil))))) (by decide +kernel)
private theorem row18144 : Covered 18144 18145 :=
  one (certified_pair (j:=18144) (d:=1089) p5268145633 p5268147811 (by decide +kernel))
private theorem p180337 : Nat.Prime 180337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p119743769 : Nat.Prime 119743769 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (180337, 1)]) (.cons p2 (.cons p83 (.cons p180337 .nil))) (by decide +kernel)
private theorem p5268725837 : Nat.Prime 5268725837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (119743769, 1)]) (.cons p2 (.cons p11 (.cons p119743769 .nil))) (by decide +kernel)
private theorem p6481 : Nat.Prime 6481 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p5268728951 : Nat.Prime 5268728951 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 2), (71, 1), (229, 1), (6481, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p229 (.cons p6481 .nil))))) (by decide +kernel)
private theorem row18145 : Covered 18145 18146 :=
  one (certified_pair (j:=18145) (d:=1557) p5268725837 p5268728951 (by decide +kernel))
private theorem p955277 : Nat.Prime 955277 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (109, 1), (313, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p313 .nil)))) (by decide +kernel)
private theorem p5269307933 : Nat.Prime 5269307933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (197, 1), (955277, 1)]) (.cons p2 (.cons p7 (.cons p197 (.cons p955277 .nil)))) (by decide +kernel)
private theorem p34499 : Nat.Prime 34499 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (367, 1)]) (.cons p2 (.cons p47 (.cons p367 .nil))) (by decide +kernel)
private theorem p76369 : Nat.Prime 76369 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5269308263 : Nat.Prime 5269308263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (34499, 1), (76369, 1)]) (.cons p2 (.cons p34499 (.cons p76369 .nil))) (by decide +kernel)
private theorem row18146 : Covered 18146 18147 :=
  one (certified_pair (j:=18146) (d:=165) p5269307933 p5269308263 (by decide +kernel))
private theorem p5269888801 : Nat.Prime 5269888801 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 5), (3, 2), (5, 2), (11, 2), (23, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p263 .nil)))))) (by decide +kernel)
private theorem p1010719 : Nat.Prime 1010719 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 4), (17, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p367 .nil)))) (by decide +kernel)
private theorem p5269888867 : Nat.Prime 5269888867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (79, 1), (1010719, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p79 (.cons p1010719 .nil))))) (by decide +kernel)
private theorem row18147 : Covered 18147 18148 :=
  one (certified_pair (j:=18147) (d:=33) p5269888801 p5269888867 (by decide +kernel))
private theorem p8513 : Nat.Prime 8513 :=
  certified_prime (a:=5) (f:=[(2, 6), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p17027 : Nat.Prime 17027 :=
  certified_prime (a:=2) (f:=[(2, 1), (8513, 1)]) (.cons p2 (.cons p8513 .nil)) (by decide +kernel)
private theorem p5270469473 : Nat.Prime 5270469473 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (17, 1), (569, 1), (17027, 1)]) (.cons p2 (.cons p17 (.cons p569 (.cons p17027 .nil)))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p527046973 : Nat.Prime 527046973 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (149, 1), (281, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p281 (.cons p1049 .nil))))) (by decide +kernel)
private theorem p5270469731 : Nat.Prime 5270469731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (527046973, 1)]) (.cons p2 (.cons p5 (.cons p527046973 .nil))) (by decide +kernel)
private theorem row18148 : Covered 18148 18149 :=
  one (certified_pair (j:=18148) (d:=129) p5270469473 p5270469731 (by decide +kernel))
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5271049841 : Nat.Prime 5271049841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (23, 1), (97, 1), (4219, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p97 (.cons p4219 .nil)))))) (by decide +kernel)
private theorem p244301 : Nat.Prime 244301 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (7, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p349 .nil)))) (by decide +kernel)
private theorem p488603 : Nat.Prime 488603 :=
  certified_prime (a:=2) (f:=[(2, 1), (244301, 1)]) (.cons p2 (.cons p244301 .nil)) (by decide +kernel)
private theorem p2931619 : Nat.Prime 2931619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (488603, 1)]) (.cons p2 (.cons p3 (.cons p488603 .nil))) (by decide +kernel)
private theorem p5271050963 : Nat.Prime 5271050963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (31, 1), (2931619, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p2931619 .nil)))) (by decide +kernel)
private theorem row18149 : Covered 18149 18150 :=
  one (certified_pair (j:=18149) (d:=561) p5271049841 p5271050963 (by decide +kernel))
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p175721041 : Nat.Prime 175721041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (11, 2), (2017, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p2017 .nil))))) (by decide +kernel)
private theorem p5271631231 : Nat.Prime 5271631231 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (175721041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p175721041 .nil)))) (by decide +kernel)
private theorem p12101 : Nat.Prime 12101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (11, 2)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p5271631237 : Nat.Prime 5271631237 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (12101, 2)]) (.cons p2 (.cons p3 (.cons p12101 .nil))) (by decide +kernel)
private theorem row18150 : Covered 18150 18151 :=
  one (certified_pair (j:=18150) (d:=3) p5271631231 p5271631237 (by decide +kernel))
private theorem p6863 : Nat.Prime 6863 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (73, 1)]) (.cons p2 (.cons p47 (.cons p73 .nil))) (by decide +kernel)
private theorem p376586537 : Nat.Prime 376586537 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 3), (6863, 1)]) (.cons p2 (.cons p19 (.cons p6863 .nil))) (by decide +kernel)
private theorem p5272211519 : Nat.Prime 5272211519 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 1), (376586537, 1)]) (.cons p2 (.cons p7 (.cons p376586537 .nil))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5272212677 : Nat.Prime 5272212677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (97, 1), (337, 1), (661, 1)]) (.cons p2 (.cons p61 (.cons p97 (.cons p337 (.cons p661 .nil))))) (by decide +kernel)
private theorem row18151 : Covered 18151 18152 :=
  one (certified_pair (j:=18151) (d:=579) p5272211519 p5272212677 (by decide +kernel))
private theorem p4751 : Nat.Prime 4751 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p5272792829 : Nat.Prime 5272792829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (859, 1), (4751, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p859 (.cons p4751 .nil))))) (by decide +kernel)
private theorem p1318198289 : Nat.Prime 1318198289 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (61, 1), (199, 1), (617, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p199 (.cons p617 .nil))))) (by decide +kernel)
private theorem p2636396579 : Nat.Prime 2636396579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1318198289, 1)]) (.cons p2 (.cons p1318198289 .nil)) (by decide +kernel)
private theorem p5272793159 : Nat.Prime 5272793159 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2636396579, 1)]) (.cons p2 (.cons p2636396579 .nil)) (by decide +kernel)
private theorem row18152 : Covered 18152 18153 :=
  one (certified_pair (j:=18152) (d:=165) p5272792829 p5272793159 (by decide +kernel))
private theorem p338297 : Nat.Prime 338297 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (863, 1)]) (.cons p2 (.cons p7 (.cons p863 .nil))) (by decide +kernel)
private theorem p878895607 : Nat.Prime 878895607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (433, 1), (338297, 1)]) (.cons p2 (.cons p3 (.cons p433 (.cons p338297 .nil)))) (by decide +kernel)
private theorem p5273373643 : Nat.Prime 5273373643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (878895607, 1)]) (.cons p2 (.cons p3 (.cons p878895607 .nil))) (by decide +kernel)
private theorem p6053 : Nat.Prime 6053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (89, 1)]) (.cons p2 (.cons p17 (.cons p89 .nil))) (by decide +kernel)
private theorem p8788957 : Nat.Prime 8788957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2), (6053, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p6053 .nil)))) (by decide +kernel)
private theorem p5273374201 : Nat.Prime 5273374201 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (8788957, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8788957 .nil)))) (by decide +kernel)
private theorem row18153 : Covered 18153 18154 :=
  one (certified_pair (j:=18153) (d:=279) p5273373643 p5273374201 (by decide +kernel))
private theorem p262909 : Nat.Prime 262909 :=
  certified_prime (a:=18) (f:=[(2, 2), (3, 2), (67, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p109 .nil)))) (by decide +kernel)
private theorem p31023263 : Nat.Prime 31023263 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (262909, 1)]) (.cons p2 (.cons p59 (.cons p262909 .nil))) (by decide +kernel)
private theorem p5273954711 : Nat.Prime 5273954711 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (17, 1), (31023263, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31023263 .nil)))) (by decide +kernel)
private theorem p8451851 : Nat.Prime 8451851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 3), (127, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p127 .nil)))) (by decide +kernel)
private theorem p219748127 : Nat.Prime 219748127 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (8451851, 1)]) (.cons p2 (.cons p13 (.cons p8451851 .nil))) (by decide +kernel)
private theorem p1318488763 : Nat.Prime 1318488763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (219748127, 1)]) (.cons p2 (.cons p3 (.cons p219748127 .nil))) (by decide +kernel)
private theorem p5273955053 : Nat.Prime 5273955053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1318488763, 1)]) (.cons p2 (.cons p1318488763 .nil)) (by decide +kernel)
private theorem row18154 : Covered 18154 18155 :=
  one (certified_pair (j:=18154) (d:=171) p5273954711 p5273955053 (by decide +kernel))
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p340117 : Nat.Prime 340117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (4049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4049 .nil)))) (by decide +kernel)
private theorem p5274534437 : Nat.Prime 5274534437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3877, 1), (340117, 1)]) (.cons p2 (.cons p3877 (.cons p340117 .nil))) (by decide +kernel)
private theorem p13109 : Nat.Prime 13109 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (113, 1)]) (.cons p2 (.cons p29 (.cons p113 .nil))) (by decide +kernel)
private theorem p75350533 : Nat.Prime 75350533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (479, 1), (13109, 1)]) (.cons p2 (.cons p3 (.cons p479 (.cons p13109 .nil)))) (by decide +kernel)
private theorem p5274537311 : Nat.Prime 5274537311 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (75350533, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p75350533 .nil)))) (by decide +kernel)
private theorem row18155 : Covered 18155 18156 :=
  one (certified_pair (j:=18155) (d:=1437) p5274534437 p5274537311 (by decide +kernel))
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p219796513 : Nat.Prime 219796513 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (53, 1), (3323, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p3323 .nil))))) (by decide +kernel)
private theorem p5275116313 : Nat.Prime 5275116313 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (219796513, 1)]) (.cons p2 (.cons p3 (.cons p219796513 .nil))) (by decide +kernel)
private theorem p5275117483 : Nat.Prime 5275117483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1), (853, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 (.cons p853 (.cons p1093 .nil)))))) (by decide +kernel)
private theorem row18156 : Covered 18156 18157 :=
  one (certified_pair (j:=18156) (d:=585) p5275116313 p5275117483 (by decide +kernel))
private theorem p119101 : Nat.Prime 119101 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p397 .nil)))) (by decide +kernel)
private theorem p5275697897 : Nat.Prime 5275697897 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (7, 2), (113, 1), (119101, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p119101 .nil)))) (by decide +kernel)
private theorem p5275698011 : Nat.Prime 5275698011 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 3), (607, 1), (653, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p607 (.cons p653 .nil))))) (by decide +kernel)
private theorem row18157 : Covered 18157 18158 :=
  one (certified_pair (j:=18157) (d:=57) p5275697897 p5275698011 (by decide +kernel))
private theorem p12781 : Nat.Prime 12781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p20641 : Nat.Prime 20641 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p206411 : Nat.Prime 206411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (20641, 1)]) (.cons p2 (.cons p5 (.cons p20641 .nil))) (by decide +kernel)
private theorem p5276277983 : Nat.Prime 5276277983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (12781, 1), (206411, 1)]) (.cons p2 (.cons p12781 (.cons p206411 .nil))) (by decide +kernel)
private theorem p5276280101 : Nat.Prime 5276280101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (13, 1), (569, 1), (1019, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p569 (.cons p1019 .nil)))))) (by decide +kernel)
private theorem row18158 : Covered 18158 18159 :=
  one (certified_pair (j:=18158) (d:=1059) p5276277983 p5276280101 (by decide +kernel))
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p29311 : Nat.Prime 29311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p977 .nil)))) (by decide +kernel)
private theorem p5276859331 : Nat.Prime 5276859331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (353, 1), (29311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p353 (.cons p29311 .nil)))))) (by decide +kernel)
private theorem p78301 : Nat.Prime 78301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5276860993 : Nat.Prime 5276860993 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 4), (13, 1), (78301, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p78301 .nil)))) (by decide +kernel)
private theorem row18159 : Covered 18159 18160 :=
  one (certified_pair (j:=18159) (d:=831) p5276859331 p5276860993 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p8699 : Nat.Prime 8699 :=
  certified_prime (a:=2) (f:=[(2, 1), (4349, 1)]) (.cons p2 (.cons p4349 .nil)) (by decide +kernel)
private theorem p19990303 : Nat.Prime 19990303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (383, 1), (8699, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p8699 .nil)))) (by decide +kernel)
private theorem p1319359999 : Nat.Prime 1319359999 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (19990303, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19990303 .nil)))) (by decide +kernel)
private theorem p5277439997 : Nat.Prime 5277439997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1319359999, 1)]) (.cons p2 (.cons p1319359999 .nil)) (by decide +kernel)
private theorem p8677 : Nat.Prime 8677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p86771 : Nat.Prime 86771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (8677, 1)]) (.cons p2 (.cons p5 (.cons p8677 .nil))) (by decide +kernel)
private theorem p173543 : Nat.Prime 173543 :=
  certified_prime (a:=5) (f:=[(2, 1), (86771, 1)]) (.cons p2 (.cons p86771 .nil)) (by decide +kernel)
private theorem p5277442631 : Nat.Prime 5277442631 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (3041, 1), (173543, 1)]) (.cons p2 (.cons p5 (.cons p3041 (.cons p173543 .nil)))) (by decide +kernel)
private theorem row18160 : Covered 18160 18161 :=
  one (certified_pair (j:=18160) (d:=1317) p5277439997 p5277442631 (by decide +kernel))
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p92357 : Nat.Prime 92357 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (2099, 1)]) (.cons p2 (.cons p11 (.cons p2099 .nil))) (by decide +kernel)
private theorem p1292999 : Nat.Prime 1292999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (92357, 1)]) (.cons p2 (.cons p7 (.cons p92357 .nil))) (by decide +kernel)
private theorem p5278021919 : Nat.Prime 5278021919 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (13, 1), (157, 1), (1292999, 1)]) (.cons p2 (.cons p13 (.cons p157 (.cons p1292999 .nil)))) (by decide +kernel)
private theorem p1319505769 : Nat.Prime 1319505769 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (7, 1), (19, 1), (23, 1), (1997, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 (.cons p1997 .nil)))))) (by decide +kernel)
private theorem p5278023077 : Nat.Prime 5278023077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1319505769, 1)]) (.cons p2 (.cons p1319505769 .nil)) (by decide +kernel)
private theorem row18161 : Covered 18161 18162 :=
  one (certified_pair (j:=18161) (d:=579) p5278021919 p5278023077 (by decide +kernel))
private theorem p12113 : Nat.Prime 12113 :=
  certified_prime (a:=3) (f:=[(2, 4), (757, 1)]) (.cons p2 (.cons p757 .nil)) (by decide +kernel)
private theorem p879767191 : Nat.Prime 879767191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (269, 1), (12113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 (.cons p12113 .nil))))) (by decide +kernel)
private theorem p5278603147 : Nat.Prime 5278603147 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (879767191, 1)]) (.cons p2 (.cons p3 (.cons p879767191 .nil))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p63659 : Nat.Prime 63659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (4547, 1)]) (.cons p2 (.cons p7 (.cons p4547 .nil))) (by decide +kernel)
private theorem p5278604281 : Nat.Prime 5278604281 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (691, 1), (63659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p691 (.cons p63659 .nil))))) (by decide +kernel)
private theorem row18162 : Covered 18162 18163 :=
  one (certified_pair (j:=18162) (d:=567) p5278603147 p5278604281 (by decide +kernel))
private theorem p10631 : Nat.Prime 10631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p1063 .nil))) (by decide +kernel)
private theorem p12629629 : Nat.Prime 12629629 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (11, 1), (10631, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10631 .nil)))) (by decide +kernel)
private theorem p5279184923 : Nat.Prime 5279184923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (12629629, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p12629629 .nil)))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p5279185001 : Nat.Prime 5279185001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 4), (769, 1), (1373, 1)]) (.cons p2 (.cons p5 (.cons p769 (.cons p1373 .nil)))) (by decide +kernel)
private theorem row18163 : Covered 18163 18164 :=
  one (certified_pair (j:=18163) (d:=39) p5279184923 p5279185001 (by decide +kernel))
private theorem p40427 : Nat.Prime 40427 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p41 .nil)))) (by decide +kernel)
private theorem p263988311 : Nat.Prime 263988311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (653, 1), (40427, 1)]) (.cons p2 (.cons p5 (.cons p653 (.cons p40427 .nil)))) (by decide +kernel)
private theorem p5279766221 : Nat.Prime 5279766221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (263988311, 1)]) (.cons p2 (.cons p5 (.cons p263988311 .nil))) (by decide +kernel)
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p155287243 : Nat.Prime 155287243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (367, 1), (2137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p367 (.cons p2137 .nil))))) (by decide +kernel)
private theorem p5279766263 : Nat.Prime 5279766263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (155287243, 1)]) (.cons p2 (.cons p17 (.cons p155287243 .nil))) (by decide +kernel)
private theorem row18164 : Covered 18164 18165 :=
  one (certified_pair (j:=18164) (d:=21) p5279766221 p5279766263 (by decide +kernel))
private theorem p54983 : Nat.Prime 54983 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (743, 1)]) (.cons p2 (.cons p37 (.cons p743 .nil))) (by decide +kernel)
private theorem p5280347389 : Nat.Prime 5280347389 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (53, 1), (151, 1), (54983, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p151 (.cons p54983 .nil))))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p10864913 : Nat.Prime 10864913 :=
  certified_prime (a:=3) (f:=[(2, 4), (673, 1), (1009, 1)]) (.cons p2 (.cons p673 (.cons p1009 .nil))) (by decide +kernel)
private theorem p5280347719 : Nat.Prime 5280347719 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 5), (10864913, 1)]) (.cons p2 (.cons p3 (.cons p10864913 .nil))) (by decide +kernel)
private theorem row18165 : Covered 18165 18166 :=
  one (certified_pair (j:=18165) (d:=165) p5280347389 p5280347719 (by decide +kernel))
private theorem p317363 : Nat.Prime 317363 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (1483, 1)]) (.cons p2 (.cons p107 (.cons p1483 .nil))) (by decide +kernel)
private theorem p634727 : Nat.Prime 634727 :=
  certified_prime (a:=5) (f:=[(2, 1), (317363, 1)]) (.cons p2 (.cons p317363 .nil)) (by decide +kernel)
private theorem p165029021 : Nat.Prime 165029021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (634727, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p634727 .nil)))) (by decide +kernel)
private theorem p5280928673 : Nat.Prime 5280928673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (165029021, 1)]) (.cons p2 (.cons p165029021 .nil)) (by decide +kernel)
private theorem p863179 : Nat.Prime 863179 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (293, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p491 .nil)))) (by decide +kernel)
private theorem p5280929123 : Nat.Prime 5280929123 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (23, 1), (863179, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p23 (.cons p863179 .nil))))) (by decide +kernel)
private theorem row18166 : Covered 18166 18167 :=
  one (certified_pair (j:=18166) (d:=225) p5280928673 p5280929123 (by decide +kernel))
private theorem p6563 : Nat.Prime 6563 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p17 (.cons p193 .nil))) (by decide +kernel)
private theorem p40237 : Nat.Prime 40237 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p479 .nil)))) (by decide +kernel)
private theorem p5281508621 : Nat.Prime 5281508621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (6563, 1), (40237, 1)]) (.cons p2 (.cons p5 (.cons p6563 (.cons p40237 .nil)))) (by decide +kernel)
private theorem p11251 : Nat.Prime 11251 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (5, 4)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p234713 : Nat.Prime 234713 :=
  certified_prime (a:=3) (f:=[(2, 3), (29339, 1)]) (.cons p2 (.cons p29339 .nil)) (by decide +kernel)
private theorem p5281511927 : Nat.Prime 5281511927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11251, 1), (234713, 1)]) (.cons p2 (.cons p11251 (.cons p234713 .nil))) (by decide +kernel)
private theorem row18167 : Covered 18167 18168 :=
  one (certified_pair (j:=18167) (d:=1653) p5281508621 p5281511927 (by decide +kernel))
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5178521 : Nat.Prime 5178521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (37, 1), (3499, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p3499 .nil)))) (by decide +kernel)
private theorem p5282091421 : Nat.Prime 5282091421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (5178521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p5178521 .nil))))) (by decide +kernel)
private theorem p880348657 : Nat.Prime 880348657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (11, 1), (53, 1), (163, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 (.cons p163 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p5282091943 : Nat.Prime 5282091943 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (880348657, 1)]) (.cons p2 (.cons p3 (.cons p880348657 .nil))) (by decide +kernel)
private theorem row18168 : Covered 18168 18169 :=
  one (certified_pair (j:=18168) (d:=261) p5282091421 p5282091943 (by decide +kernel))
private theorem p12323 : Nat.Prime 12323 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (101, 1)]) (.cons p2 (.cons p61 (.cons p101 .nil))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p107171 : Nat.Prime 107171 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (1531, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1531 .nil)))) (by decide +kernel)
private theorem p5282672933 : Nat.Prime 5282672933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (12323, 1), (107171, 1)]) (.cons p2 (.cons p12323 (.cons p107171 .nil))) (by decide +kernel)
private theorem p9157 : Nat.Prime 9157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p109 .nil)))) (by decide +kernel)
private theorem p528267331 : Nat.Prime 528267331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (641, 1), (9157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p641 (.cons p9157 .nil))))) (by decide +kernel)
private theorem p5282673311 : Nat.Prime 5282673311 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (528267331, 1)]) (.cons p2 (.cons p5 (.cons p528267331 .nil))) (by decide +kernel)
private theorem row18169 : Covered 18169 18170 :=
  one (certified_pair (j:=18169) (d:=189) p5282672933 p5282673311 (by decide +kernel))
private theorem p75475063 : Nat.Prime 75475063 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13, 2), (43, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p577 .nil))))) (by decide +kernel)
private theorem p5283254411 : Nat.Prime 5283254411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (75475063, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p75475063 .nil)))) (by decide +kernel)
private theorem p7956709 : Nat.Prime 7956709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (73, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p73 (.cons p293 .nil))))) (by decide +kernel)
private theorem p5283254777 : Nat.Prime 5283254777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (83, 1), (7956709, 1)]) (.cons p2 (.cons p83 (.cons p7956709 .nil))) (by decide +kernel)
private theorem row18170 : Covered 18170 18171 :=
  one (certified_pair (j:=18170) (d:=183) p5283254411 p5283254777 (by decide +kernel))
private theorem p11290247 : Nat.Prime 11290247 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (47, 1), (61, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p61 (.cons p179 .nil))))) (by decide +kernel)
private theorem p5283835597 : Nat.Prime 5283835597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (11290247, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p11290247 .nil)))) (by decide +kernel)
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5283836599 : Nat.Prime 5283836599 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (29, 1), (491, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p491 (.cons p2689 .nil)))))) (by decide +kernel)
private theorem row18171 : Covered 18171 18172 :=
  one (certified_pair (j:=18171) (d:=501) p5283835597 p5283836599 (by decide +kernel))
private theorem p52529 : Nat.Prime 52529 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p264220871 : Nat.Prime 264220871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (503, 1), (52529, 1)]) (.cons p2 (.cons p5 (.cons p503 (.cons p52529 .nil)))) (by decide +kernel)
private theorem p5284417421 : Nat.Prime 5284417421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (264220871, 1)]) (.cons p2 (.cons p5 (.cons p264220871 .nil))) (by decide +kernel)
private theorem p25579 : Nat.Prime 25579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4911169 : Nat.Prime 4911169 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (25579, 1)]) (.cons p2 (.cons p3 (.cons p25579 .nil))) (by decide +kernel)
private theorem p2642208923 : Nat.Prime 2642208923 :=
  certified_prime (a:=2) (f:=[(2, 1), (269, 1), (4911169, 1)]) (.cons p2 (.cons p269 (.cons p4911169 .nil))) (by decide +kernel)
private theorem p5284417847 : Nat.Prime 5284417847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2642208923, 1)]) (.cons p2 (.cons p2642208923 .nil)) (by decide +kernel)
private theorem row18172 : Covered 18172 18173 :=
  one (certified_pair (j:=18172) (d:=213) p5284417421 p5284417847 (by decide +kernel))
private theorem p5881 : Nat.Prime 5881 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p1623157 : Nat.Prime 1623157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (5881, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5881 .nil)))) (by decide +kernel)
private theorem p5284999193 : Nat.Prime 5284999193 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (11, 1), (37, 1), (1623157, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1623157 .nil)))) (by decide +kernel)
private theorem p528499921 : Nat.Prime 528499921 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (233, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p233 (.cons p727 .nil)))))) (by decide +kernel)
private theorem p5284999211 : Nat.Prime 5284999211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (528499921, 1)]) (.cons p2 (.cons p5 (.cons p528499921 .nil))) (by decide +kernel)
private theorem row18173 : Covered 18173 18174 :=
  one (certified_pair (j:=18173) (d:=9) p5284999193 p5284999211 (by decide +kernel))
private theorem p46853 : Nat.Prime 46853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5285580637 : Nat.Prime 5285580637 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (79, 1), (46853, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p79 (.cons p46853 .nil)))))) (by decide +kernel)
private theorem p201401 : Nat.Prime 201401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (19, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p402803 : Nat.Prime 402803 :=
  certified_prime (a:=2) (f:=[(2, 1), (201401, 1)]) (.cons p2 (.cons p201401 .nil)) (by decide +kernel)
private theorem p5285580967 : Nat.Prime 5285580967 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 8), (402803, 1)]) (.cons p2 (.cons p3 (.cons p402803 .nil))) (by decide +kernel)
private theorem row18174 : Covered 18174 18175 :=
  one (certified_pair (j:=18174) (d:=165) p5285580637 p5285580967 (by decide +kernel))
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p28547 : Nat.Prime 28547 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2039, 1)]) (.cons p2 (.cons p7 (.cons p2039 .nil))) (by decide +kernel)
private theorem p5286162179 : Nat.Prime 5286162179 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (11, 1), (19, 1), (443, 1), (28547, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p443 (.cons p28547 .nil))))) (by decide +kernel)
private theorem p5286162689 : Nat.Prime 5286162689 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (29, 2), (43, 1), (571, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p571 .nil)))) (by decide +kernel)
private theorem row18175 : Covered 18175 18176 :=
  one (certified_pair (j:=18175) (d:=255) p5286162179 p5286162689 (by decide +kernel))
private theorem p601313 : Nat.Prime 601313 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (23, 1), (43, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5286743897 : Nat.Prime 5286743897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (157, 1), (601313, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p601313 .nil)))) (by decide +kernel)
private theorem p755681 : Nat.Prime 755681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (4723, 1)]) (.cons p2 (.cons p5 (.cons p4723 .nil))) (by decide +kernel)
private theorem p240306559 : Nat.Prime 240306559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (755681, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p755681 .nil)))) (by decide +kernel)
private theorem p5286744299 : Nat.Prime 5286744299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (240306559, 1)]) (.cons p2 (.cons p11 (.cons p240306559 .nil))) (by decide +kernel)
private theorem row18176 : Covered 18176 18177 :=
  one (certified_pair (j:=18176) (d:=201) p5286743897 p5286744299 (by decide +kernel))
private theorem p87553 : Nat.Prime 87553 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p5287325671 : Nat.Prime 5287325671 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (61, 1), (87553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p61 (.cons p87553 .nil)))))) (by decide +kernel)
private theorem p440610493 : Nat.Prime 440610493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (67, 1), (79, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p79 (.cons p991 .nil)))))) (by decide +kernel)
private theorem p5287325917 : Nat.Prime 5287325917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (440610493, 1)]) (.cons p2 (.cons p3 (.cons p440610493 .nil))) (by decide +kernel)
private theorem row18177 : Covered 18177 18178 :=
  one (certified_pair (j:=18177) (d:=123) p5287325671 p5287325917 (by decide +kernel))
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p2019827 : Nat.Prime 2019827 :=
  certified_prime (a:=2) (f:=[(2, 1), (523, 1), (1931, 1)]) (.cons p2 (.cons p523 (.cons p1931 .nil))) (by decide +kernel)
private theorem p5287907087 : Nat.Prime 5287907087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (2019827, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p2019827 .nil))))) (by decide +kernel)
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p47017 : Nat.Prime 47017 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p5287907957 : Nat.Prime 5287907957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (907, 1), (47017, 1)]) (.cons p2 (.cons p31 (.cons p907 (.cons p47017 .nil)))) (by decide +kernel)
private theorem row18178 : Covered 18178 18179 :=
  one (certified_pair (j:=18178) (d:=435) p5287907087 p5287907957 (by decide +kernel))
private theorem p4657 : Nat.Prime 4657 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p5288489201 : Nat.Prime 5288489201 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (5, 2), (17, 1), (167, 1), (4657, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p167 (.cons p4657 .nil))))) (by decide +kernel)
private theorem p157433 : Nat.Prime 157433 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (1789, 1)]) (.cons p2 (.cons p11 (.cons p1789 .nil))) (by decide +kernel)
private theorem p203403437 : Nat.Prime 203403437 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (157433, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p157433 .nil)))) (by decide +kernel)
private theorem p5288489363 : Nat.Prime 5288489363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (203403437, 1)]) (.cons p2 (.cons p13 (.cons p203403437 .nil))) (by decide +kernel)
private theorem row18179 : Covered 18179 18180 :=
  one (certified_pair (j:=18179) (d:=81) p5288489201 p5288489363 (by decide +kernel))
private theorem p5289070771 : Nat.Prime 5289070771 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (17, 1), (191, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p191 (.cons p2011 .nil)))))) (by decide +kernel)
private theorem p18364831 : Nat.Prime 18364831 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1), (29, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p29 (.cons p101 .nil))))))) (by decide +kernel)
private theorem p110188987 : Nat.Prime 110188987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (18364831, 1)]) (.cons p2 (.cons p3 (.cons p18364831 .nil))) (by decide +kernel)
private theorem p5289071377 : Nat.Prime 5289071377 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (110188987, 1)]) (.cons p2 (.cons p3 (.cons p110188987 .nil))) (by decide +kernel)
private theorem row18180 : Covered 18180 18181 :=
  one (certified_pair (j:=18180) (d:=303) p5289070771 p5289071377 (by decide +kernel))
private theorem p8297 : Nat.Prime 8297 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p61 .nil))) (by decide +kernel)
private theorem p14489 : Nat.Prime 14489 :=
  certified_prime (a:=3) (f:=[(2, 3), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p28979 : Nat.Prime 28979 :=
  certified_prime (a:=2) (f:=[(2, 1), (14489, 1)]) (.cons p2 (.cons p14489 .nil)) (by decide +kernel)
private theorem p5289652787 : Nat.Prime 5289652787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (8297, 1), (28979, 1)]) (.cons p2 (.cons p11 (.cons p8297 (.cons p28979 .nil)))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p5289653009 : Nat.Prime 5289653009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (31, 1), (1699, 1), (6277, 1)]) (.cons p2 (.cons p31 (.cons p1699 (.cons p6277 .nil)))) (by decide +kernel)
private theorem row18181 : Covered 18181 18182 :=
  one (certified_pair (j:=18181) (d:=111) p5289652787 p5289653009 (by decide +kernel))
private theorem p132255853 : Nat.Prime 132255853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (73, 1), (83, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p83 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p5290234121 : Nat.Prime 5290234121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (132255853, 1)]) (.cons p2 (.cons p5 (.cons p132255853 .nil))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p49907881 : Nat.Prime 49907881 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 3), (5, 1), (11, 1), (4201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p4201 .nil))))) (by decide +kernel)
private theorem p5290235387 : Nat.Prime 5290235387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 1), (49907881, 1)]) (.cons p2 (.cons p53 (.cons p49907881 .nil))) (by decide +kernel)
private theorem row18182 : Covered 18182 18183 :=
  one (certified_pair (j:=18182) (d:=633) p5290234121 p5290235387 (by decide +kernel))
private theorem p98251 : Nat.Prime 98251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p5290816351 : Nat.Prime 5290816351 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (359, 1), (98251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p359 (.cons p98251 .nil))))) (by decide +kernel)
private theorem p4592723 : Nat.Prime 4592723 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (83, 1), (379, 1)]) (.cons p2 (.cons p73 (.cons p83 (.cons p379 .nil)))) (by decide +kernel)
private theorem p146967137 : Nat.Prime 146967137 :=
  certified_prime (a:=3) (f:=[(2, 5), (4592723, 1)]) (.cons p2 (.cons p4592723 .nil)) (by decide +kernel)
private theorem p5290816933 : Nat.Prime 5290816933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (146967137, 1)]) (.cons p2 (.cons p3 (.cons p146967137 .nil))) (by decide +kernel)
private theorem row18183 : Covered 18183 18184 :=
  one (certified_pair (j:=18183) (d:=291) p5290816351 p5290816933 (by decide +kernel))
private theorem p112363 : Nat.Prime 112363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p307 .nil)))) (by decide +kernel)
private theorem p5291398397 : Nat.Prime 5291398397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (61, 1), (193, 1), (112363, 1)]) (.cons p2 (.cons p61 (.cons p193 (.cons p112363 .nil)))) (by decide +kernel)
private theorem p9348761 : Nat.Prime 9348761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (12301, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p12301 .nil)))) (by decide +kernel)
private theorem p5291398727 : Nat.Prime 5291398727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (283, 1), (9348761, 1)]) (.cons p2 (.cons p283 (.cons p9348761 .nil))) (by decide +kernel)
private theorem row18184 : Covered 18184 18185 :=
  one (certified_pair (j:=18184) (d:=165) p5291398397 p5291398727 (by decide +kernel))
private theorem p13331 : Nat.Prime 13331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5291980409 : Nat.Prime 5291980409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (347, 1), (13331, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p347 (.cons p13331 .nil))))) (by decide +kernel)
private theorem p104597 : Nat.Prime 104597 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1), (331, 1)]) (.cons p2 (.cons p79 (.cons p331 .nil))) (by decide +kernel)
private theorem p5291980619 : Nat.Prime 5291980619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (617, 1), (104597, 1)]) (.cons p2 (.cons p41 (.cons p617 (.cons p104597 .nil)))) (by decide +kernel)
private theorem row18185 : Covered 18185 18186 :=
  one (certified_pair (j:=18185) (d:=105) p5291980409 p5291980619 (by decide +kernel))
private theorem p25243 : Nat.Prime 25243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p601 .nil)))) (by decide +kernel)
private theorem p403889 : Nat.Prime 403889 :=
  certified_prime (a:=3) (f:=[(2, 4), (25243, 1)]) (.cons p2 (.cons p25243 .nil)) (by decide +kernel)
private theorem p5654447 : Nat.Prime 5654447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (403889, 1)]) (.cons p2 (.cons p7 (.cons p403889 .nil))) (by decide +kernel)
private theorem p5292562393 : Nat.Prime 5292562393 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 2), (13, 1), (5654447, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5654447 .nil)))) (by decide +kernel)
private theorem p441046883 : Nat.Prime 441046883 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (2137, 1), (2789, 1)]) (.cons p2 (.cons p37 (.cons p2137 (.cons p2789 .nil)))) (by decide +kernel)
private theorem p882093767 : Nat.Prime 882093767 :=
  certified_prime (a:=5) (f:=[(2, 1), (441046883, 1)]) (.cons p2 (.cons p441046883 .nil)) (by decide +kernel)
private theorem p5292562603 : Nat.Prime 5292562603 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (882093767, 1)]) (.cons p2 (.cons p3 (.cons p882093767 .nil))) (by decide +kernel)
private theorem row18186 : Covered 18186 18187 :=
  one (certified_pair (j:=18186) (d:=105) p5292562393 p5292562603 (by decide +kernel))
private theorem p2887 : Nat.Prime 2887 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p37 .nil)))) (by decide +kernel)
private theorem p11549 : Nat.Prime 11549 :=
  certified_prime (a:=2) (f:=[(2, 2), (2887, 1)]) (.cons p2 (.cons p2887 .nil)) (by decide +kernel)
private theorem p785333 : Nat.Prime 785333 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (11549, 1)]) (.cons p2 (.cons p17 (.cons p11549 .nil))) (by decide +kernel)
private theorem p5293144421 : Nat.Prime 5293144421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (337, 1), (785333, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p785333 .nil)))) (by decide +kernel)
private theorem p1224131 : Nat.Prime 1224131 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (163, 1), (751, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p751 .nil)))) (by decide +kernel)
private theorem p2448263 : Nat.Prime 2448263 :=
  certified_prime (a:=5) (f:=[(2, 1), (1224131, 1)]) (.cons p2 (.cons p1224131 .nil)) (by decide +kernel)
private theorem p5293144607 : Nat.Prime 5293144607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23, 1), (47, 1), (2448263, 1)]) (.cons p2 (.cons p23 (.cons p47 (.cons p2448263 .nil)))) (by decide +kernel)
private theorem row18187 : Covered 18187 18188 :=
  one (certified_pair (j:=18187) (d:=93) p5293144421 p5293144607 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p5293726223 : Nat.Prime 5293726223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (83, 1), (457, 1), (2251, 1)]) (.cons p2 (.cons p31 (.cons p83 (.cons p457 (.cons p2251 .nil))))) (by decide +kernel)
private theorem p5293726901 : Nat.Prime 5293726901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (17, 1), (37, 1), (1093, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p37 (.cons p1093 .nil))))))) (by decide +kernel)
private theorem row18188 : Covered 18188 18189 :=
  one (certified_pair (j:=18188) (d:=339) p5293726223 p5293726901 (by decide +kernel))
private theorem p5294308501 : Nat.Prime 5294308501 :=
  certified_prime_with_fuel (fuel:=33) (a:=18) (f:=[(2, 2), (3, 3), (5, 3), (13, 1), (97, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p97 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p250109 : Nat.Prime 250109 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (2017, 1)]) (.cons p2 (.cons p31 (.cons p2017 .nil))) (by decide +kernel)
private theorem p4501963 : Nat.Prime 4501963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (250109, 1)]) (.cons p2 (.cons p3 (.cons p250109 .nil))) (by decide +kernel)
private theorem p18007853 : Nat.Prime 18007853 :=
  certified_prime (a:=2) (f:=[(2, 2), (4501963, 1)]) (.cons p2 (.cons p4501963 .nil)) (by decide +kernel)
private theorem p5294308783 : Nat.Prime 5294308783 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (18007853, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p18007853 .nil)))) (by decide +kernel)
private theorem row18189 : Covered 18189 18190 :=
  one (certified_pair (j:=18189) (d:=141) p5294308501 p5294308783 (by decide +kernel))
private theorem p132372241 : Nat.Prime 132372241 :=
  certified_prime (a:=46) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (11, 1), (13, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p19 (.cons p29 .nil)))))))) (by decide +kernel)
private theorem p5294889641 : Nat.Prime 5294889641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (132372241, 1)]) (.cons p2 (.cons p5 (.cons p132372241 .nil))) (by decide +kernel)
private theorem p8237 : Nat.Prime 8237 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p29 (.cons p71 .nil))) (by decide +kernel)
private theorem p5294891867 : Nat.Prime 5294891867 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (61, 1), (479, 1), (8237, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p479 (.cons p8237 .nil))))) (by decide +kernel)
private theorem row18190 : Covered 18190 18191 :=
  one (certified_pair (j:=18190) (d:=1113) p5294889641 p5294891867 (by decide +kernel))
private theorem p27743 : Nat.Prime 27743 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p378248063 : Nat.Prime 378248063 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (401, 1), (27743, 1)]) (.cons p2 (.cons p17 (.cons p401 (.cons p27743 .nil)))) (by decide +kernel)
private theorem p5295472883 : Nat.Prime 5295472883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (378248063, 1)]) (.cons p2 (.cons p7 (.cons p378248063 .nil))) (by decide +kernel)
private theorem p11257 : Nat.Prime 11257 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p29401 : Nat.Prime 29401 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p5295472913 : Nat.Prime 5295472913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11257, 1), (29401, 1)]) (.cons p2 (.cons p11257 (.cons p29401 .nil))) (by decide +kernel)
private theorem row18191 : Covered 18191 18192 :=
  one (certified_pair (j:=18191) (d:=15) p5295472883 p5295472913 (by decide +kernel))
private theorem p18461 : Nat.Prime 18461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 .nil)))) (by decide +kernel)
private theorem p5296054759 : Nat.Prime 5296054759 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (137, 1), (349, 1), (18461, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p349 (.cons p18461 .nil))))) (by decide +kernel)
private theorem p5827 : Nat.Prime 5827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p971 .nil))) (by decide +kernel)
private theorem p34963 : Nat.Prime 34963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5827, 1)]) (.cons p2 (.cons p3 (.cons p5827 .nil))) (by decide +kernel)
private theorem p5296055389 : Nat.Prime 5296055389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (971, 1), (34963, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p971 (.cons p34963 .nil))))) (by decide +kernel)
private theorem row18192 : Covered 18192 18193 :=
  one (certified_pair (j:=18192) (d:=315) p5296054759 p5296055389 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p25969 : Nat.Prime 25969 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p264831863 : Nat.Prime 264831863 :=
  certified_prime (a:=5) (f:=[(2, 1), (5099, 1), (25969, 1)]) (.cons p2 (.cons p5099 (.cons p25969 .nil))) (by decide +kernel)
private theorem p5296637261 : Nat.Prime 5296637261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (264831863, 1)]) (.cons p2 (.cons p5 (.cons p264831863 .nil))) (by decide +kernel)
private theorem p5527 : Nat.Prime 5527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p1989721 : Nat.Prime 1989721 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (5527, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5527 .nil)))) (by decide +kernel)
private theorem p5296637303 : Nat.Prime 5296637303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 3), (1989721, 1)]) (.cons p2 (.cons p11 (.cons p1989721 .nil))) (by decide +kernel)
private theorem row18193 : Covered 18193 18194 :=
  one (certified_pair (j:=18193) (d:=21) p5296637261 p5296637303 (by decide +kernel))
private theorem p5039 : Nat.Prime 5039 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p229 .nil))) (by decide +kernel)
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p5297218517 : Nat.Prime 5297218517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (5039, 1), (7103, 1)]) (.cons p2 (.cons p37 (.cons p5039 (.cons p7103 .nil)))) (by decide +kernel)
private theorem p4391 : Nat.Prime 4391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (439, 1)]) (.cons p2 (.cons p5 (.cons p439 .nil))) (by decide +kernel)
private theorem p8783 : Nat.Prime 8783 :=
  certified_prime (a:=5) (f:=[(2, 1), (4391, 1)]) (.cons p2 (.cons p4391 .nil)) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p23197 : Nat.Prime 23197 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1933, 1)]) (.cons p2 (.cons p3 (.cons p1933 .nil))) (by decide +kernel)
private theorem p5297220527 : Nat.Prime 5297220527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (8783, 1), (23197, 1)]) (.cons p2 (.cons p13 (.cons p8783 (.cons p23197 .nil)))) (by decide +kernel)
private theorem row18194 : Covered 18194 18195 :=
  one (certified_pair (j:=18194) (d:=1005) p5297218517 p5297220527 (by decide +kernel))
private theorem p13729 : Nat.Prime 13729 :=
  certified_prime (a:=23) (f:=[(2, 5), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5297801437 : Nat.Prime 5297801437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 5), (397, 1), (13729, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p13729 .nil)))) (by decide +kernel)
private theorem p21023 : Nat.Prime 21023 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (457, 1)]) (.cons p2 (.cons p23 (.cons p457 .nil))) (by decide +kernel)
private theorem p882967 : Nat.Prime 882967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (21023, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p21023 .nil)))) (by decide +kernel)
private theorem p35318681 : Nat.Prime 35318681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (882967, 1)]) (.cons p2 (.cons p5 (.cons p882967 .nil))) (by decide +kernel)
private theorem p5297802151 : Nat.Prime 5297802151 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (35318681, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p35318681 .nil)))) (by decide +kernel)
private theorem row18195 : Covered 18195 18196 :=
  one (certified_pair (j:=18195) (d:=357) p5297801437 p5297802151 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p8304677 : Nat.Prime 8304677 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (53, 1), (911, 1)]) (.cons p2 (.cons p43 (.cons p53 (.cons p911 .nil)))) (by decide +kernel)
private theorem p5298383927 : Nat.Prime 5298383927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (8304677, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p8304677 .nil)))) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p7358867 : Nat.Prime 7358867 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (71, 1), (1787, 1)]) (.cons p2 (.cons p29 (.cons p71 (.cons p1787 .nil)))) (by decide +kernel)
private theorem p220766011 : Nat.Prime 220766011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7358867, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7358867 .nil)))) (by decide +kernel)
private theorem p1324596067 : Nat.Prime 1324596067 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (220766011, 1)]) (.cons p2 (.cons p3 (.cons p220766011 .nil))) (by decide +kernel)
private theorem p5298384269 : Nat.Prime 5298384269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1324596067, 1)]) (.cons p2 (.cons p1324596067 .nil)) (by decide +kernel)
private theorem row18196 : Covered 18196 18197 :=
  one (certified_pair (j:=18196) (d:=171) p5298383927 p5298384269 (by decide +kernel))
private theorem p4379311 : Nat.Prime 4379311 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p197 .nil)))))) (by decide +kernel)
private theorem p5298966311 : Nat.Prime 5298966311 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (11, 2), (4379311, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p4379311 .nil)))) (by decide +kernel)
private theorem p743819 : Nat.Prime 743819 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (131, 1), (167, 1)]) (.cons p2 (.cons p17 (.cons p131 (.cons p167 .nil)))) (by decide +kernel)
private theorem p5298966557 : Nat.Prime 5298966557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (137, 1), (743819, 1)]) (.cons p2 (.cons p13 (.cons p137 (.cons p743819 .nil)))) (by decide +kernel)
private theorem row18197 : Covered 18197 18198 :=
  one (certified_pair (j:=18197) (d:=123) p5298966311 p5298966557 (by decide +kernel))
private theorem p51713 : Nat.Prime 51713 :=
  certified_prime (a:=3) (f:=[(2, 9), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p44162903 : Nat.Prime 44162903 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (51713, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p51713 .nil)))) (by decide +kernel)
private theorem p5299548361 : Nat.Prime 5299548361 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (44162903, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p44162903 .nil)))) (by decide +kernel)
private theorem p270689 : Nat.Prime 270689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (769, 1)]) (.cons p2 (.cons p11 (.cons p769 .nil))) (by decide +kernel)
private theorem p5299549243 : Nat.Prime 5299549243 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (251, 1), (270689, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p251 (.cons p270689 .nil))))) (by decide +kernel)
private theorem row18198 : Covered 18198 18199 :=
  one (certified_pair (j:=18198) (d:=441) p5299548361 p5299549243 (by decide +kernel))
private theorem p389029 : Nat.Prime 389029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1907 .nil)))) (by decide +kernel)
private theorem p5300131097 : Nat.Prime 5300131097 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (131, 1), (389029, 1)]) (.cons p2 (.cons p13 (.cons p131 (.cons p389029 .nil)))) (by decide +kernel)
private theorem p44916367 : Nat.Prime 44916367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (617, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p617 (.cons p1103 .nil))))) (by decide +kernel)
private theorem p5300131307 : Nat.Prime 5300131307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (44916367, 1)]) (.cons p2 (.cons p59 (.cons p44916367 .nil))) (by decide +kernel)
private theorem row18199 : Covered 18199 18200 :=
  one (certified_pair (j:=18199) (d:=105) p5300131097 p5300131307 (by decide +kernel))
private theorem p5300713601 : Nat.Prime 5300713601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (5, 2), (7, 1), (13, 1), (109, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p109 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p15629 : Nat.Prime 15629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3907, 1)]) (.cons p2 (.cons p3907 .nil)) (by decide +kernel)
private theorem p31259 : Nat.Prime 31259 :=
  certified_prime (a:=2) (f:=[(2, 1), (15629, 1)]) (.cons p2 (.cons p15629 .nil)) (by decide +kernel)
private theorem p84787 : Nat.Prime 84787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (1087, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1087 .nil)))) (by decide +kernel)
private theorem p5300713667 : Nat.Prime 5300713667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31259, 1), (84787, 1)]) (.cons p2 (.cons p31259 (.cons p84787 .nil))) (by decide +kernel)
private theorem row18200 : Covered 18200 18201 :=
  one (certified_pair (j:=18200) (d:=33) p5300713601 p5300713667 (by decide +kernel))
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p49727 : Nat.Prime 49727 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 2), (47, 1)]) (.cons p2 (.cons p23 (.cons p47 .nil))) (by decide +kernel)
private theorem p5301296017 : Nat.Prime 5301296017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (2221, 1), (49727, 1)]) (.cons p2 (.cons p3 (.cons p2221 (.cons p49727 .nil)))) (by decide +kernel)
private theorem p242201 : Nat.Prime 242201 :=
  certified_prime (a:=12) (f:=[(2, 3), (5, 2), (7, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p7750433 : Nat.Prime 7750433 :=
  certified_prime (a:=3) (f:=[(2, 5), (242201, 1)]) (.cons p2 (.cons p242201 .nil)) (by decide +kernel)
private theorem p883549363 : Nat.Prime 883549363 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (7750433, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p7750433 .nil)))) (by decide +kernel)
private theorem p5301296179 : Nat.Prime 5301296179 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (883549363, 1)]) (.cons p2 (.cons p3 (.cons p883549363 .nil))) (by decide +kernel)
private theorem row18201 : Covered 18201 18202 :=
  one (certified_pair (j:=18201) (d:=81) p5301296017 p5301296179 (by decide +kernel))
private theorem p211129 : Nat.Prime 211129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p463 .nil)))) (by decide +kernel)
private theorem p844517 : Nat.Prime 844517 :=
  certified_prime (a:=2) (f:=[(2, 2), (211129, 1)]) (.cons p2 (.cons p211129 .nil)) (by decide +kernel)
private theorem p5301877727 : Nat.Prime 5301877727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (73, 1), (844517, 1)]) (.cons p2 (.cons p43 (.cons p73 (.cons p844517 .nil)))) (by decide +kernel)
private theorem p196657 : Nat.Prime 196657 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p241 .nil)))) (by decide +kernel)
private theorem p786629 : Nat.Prime 786629 :=
  certified_prime (a:=2) (f:=[(2, 2), (196657, 1)]) (.cons p2 (.cons p196657 .nil)) (by decide +kernel)
private theorem p5301879461 : Nat.Prime 5301879461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (337, 1), (786629, 1)]) (.cons p2 (.cons p5 (.cons p337 (.cons p786629 .nil)))) (by decide +kernel)
private theorem row18202 : Covered 18202 18203 :=
  one (certified_pair (j:=18202) (d:=867) p5301877727 p5301879461 (by decide +kernel))
private theorem p6066889 : Nat.Prime 6066889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (449, 1), (563, 1)]) (.cons p2 (.cons p3 (.cons p449 (.cons p563 .nil)))) (by decide +kernel)
private theorem p5302460987 : Nat.Prime 5302460987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (23, 1), (6066889, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p6066889 .nil)))) (by decide +kernel)
private theorem p10177 : Nat.Prime 10177 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p662807657 : Nat.Prime 662807657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1163, 1), (10177, 1)]) (.cons p2 (.cons p7 (.cons p1163 (.cons p10177 .nil)))) (by decide +kernel)
private theorem p5302461257 : Nat.Prime 5302461257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (662807657, 1)]) (.cons p2 (.cons p662807657 .nil)) (by decide +kernel)
private theorem row18203 : Covered 18203 18204 :=
  one (certified_pair (j:=18203) (d:=135) p5302460987 p5302461257 (by decide +kernel))
private theorem p1627 : Nat.Prime 1627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p416513 : Nat.Prime 416513 :=
  certified_prime (a:=3) (f:=[(2, 8), (1627, 1)]) (.cons p2 (.cons p1627 .nil)) (by decide +kernel)
private theorem p5303043517 : Nat.Prime 5303043517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1061, 1), (416513, 1)]) (.cons p2 (.cons p3 (.cons p1061 (.cons p416513 .nil)))) (by decide +kernel)
private theorem p15907 : Nat.Prime 15907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p241 .nil)))) (by decide +kernel)
private theorem p5303043847 : Nat.Prime 5303043847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (15907, 1), (18521, 1)]) (.cons p2 (.cons p3 (.cons p15907 (.cons p18521 .nil)))) (by decide +kernel)
private theorem row18204 : Covered 18204 18205 :=
  one (certified_pair (j:=18204) (d:=165) p5303043517 p5303043847 (by decide +kernel))
private theorem p7283 : Nat.Prime 7283 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (331, 1)]) (.cons p2 (.cons p11 (.cons p331 .nil))) (by decide +kernel)
private theorem p530362627 : Nat.Prime 530362627 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (229, 1), (7283, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p229 (.cons p7283 .nil))))) (by decide +kernel)
private theorem p5303626271 : Nat.Prime 5303626271 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (530362627, 1)]) (.cons p2 (.cons p5 (.cons p530362627 .nil))) (by decide +kernel)
private theorem p5303626277 : Nat.Prime 5303626277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 2), (2801, 2)]) (.cons p2 (.cons p13 (.cons p2801 .nil))) (by decide +kernel)
private theorem row18205 : Covered 18205 18206 :=
  one (certified_pair (j:=18205) (d:=3) p5303626271 p5303626277 (by decide +kernel))
private theorem p10859 : Nat.Prime 10859 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (89, 1)]) (.cons p2 (.cons p61 (.cons p89 .nil))) (by decide +kernel)
private theorem p18787 : Nat.Prime 18787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p101 .nil)))) (by decide +kernel)
private theorem p5304208859 : Nat.Prime 5304208859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (10859, 1), (18787, 1)]) (.cons p2 (.cons p13 (.cons p10859 (.cons p18787 .nil)))) (by decide +kernel)
private theorem p21313 : Nat.Prime 21313 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p5304208937 : Nat.Prime 5304208937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (2393, 1), (21313, 1)]) (.cons p2 (.cons p13 (.cons p2393 (.cons p21313 .nil)))) (by decide +kernel)
private theorem row18206 : Covered 18206 18207 :=
  one (certified_pair (j:=18206) (d:=39) p5304208859 p5304208937 (by decide +kernel))
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5304791071 : Nat.Prime 5304791071 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (23, 1), (29, 1), (4651, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p23 (.cons p29 (.cons p4651 .nil))))))) (by decide +kernel)
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p10883 : Nat.Prime 10883 :=
  certified_prime (a:=2) (f:=[(2, 1), (5441, 1)]) (.cons p2 (.cons p5441 .nil)) (by decide +kernel)
private theorem p21767 : Nat.Prime 21767 :=
  certified_prime (a:=5) (f:=[(2, 1), (10883, 1)]) (.cons p2 (.cons p10883 .nil)) (by decide +kernel)
private theorem p5304792037 : Nat.Prime 5304792037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (883, 1), (21767, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p883 (.cons p21767 .nil))))) (by decide +kernel)
private theorem row18207 : Covered 18207 18208 :=
  one (certified_pair (j:=18207) (d:=483) p5304791071 p5304792037 (by decide +kernel))
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p383891 : Nat.Prime 383891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (2953, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p2953 .nil)))) (by decide +kernel)
private theorem p5305373621 : Nat.Prime 5305373621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (691, 1), (383891, 1)]) (.cons p2 (.cons p5 (.cons p691 (.cons p383891 .nil)))) (by decide +kernel)
private theorem p21341 : Nat.Prime 21341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p2347511 : Nat.Prime 2347511 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (11, 1), (21341, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p21341 .nil)))) (by decide +kernel)
private theorem p2652687431 : Nat.Prime 2652687431 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (113, 1), (2347511, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p2347511 .nil)))) (by decide +kernel)
private theorem p5305374863 : Nat.Prime 5305374863 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2652687431, 1)]) (.cons p2 (.cons p2652687431 .nil)) (by decide +kernel)
private theorem row18208 : Covered 18208 18209 :=
  one (certified_pair (j:=18208) (d:=621) p5305373621 p5305374863 (by decide +kernel))
private theorem p15413 : Nat.Prime 15413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3853, 1)]) (.cons p2 (.cons p3853 .nil)) (by decide +kernel)
private theorem p5305956077 : Nat.Prime 5305956077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (89, 1), (967, 1), (15413, 1)]) (.cons p2 (.cons p89 (.cons p967 (.cons p15413 .nil)))) (by decide +kernel)
private theorem p5305957847 : Nat.Prime 5305957847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (41, 1), (313, 1), (4219, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p313 (.cons p4219 .nil))))) (by decide +kernel)
private theorem row18209 : Covered 18209 18210 :=
  one (certified_pair (j:=18209) (d:=885) p5305956077 p5305957847 (by decide +kernel))
private theorem p1426489 : Nat.Prime 1426489 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (7, 2), (1213, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1213 .nil)))) (by decide +kernel)
private theorem p5306539081 : Nat.Prime 5306539081 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (1426489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1426489 .nil))))) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p5306540347 : Nat.Prime 5306540347 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (367, 1), (503, 1), (1597, 1)]) (.cons p2 (.cons p3 (.cons p367 (.cons p503 (.cons p1597 .nil))))) (by decide +kernel)
private theorem row18210 : Covered 18210 18211 :=
  one (certified_pair (j:=18210) (d:=633) p5306539081 p5306540347 (by decide +kernel))
private theorem p5307122333 : Nat.Prime 5307122333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (89, 1), (389, 1), (2017, 1)]) (.cons p2 (.cons p19 (.cons p89 (.cons p389 (.cons p2017 .nil))))) (by decide +kernel)
private theorem p6067 : Nat.Prime 6067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p2329729 : Nat.Prime 2329729 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (6067, 1)]) (.cons p2 (.cons p3 (.cons p6067 .nil))) (by decide +kernel)
private theorem p5307122663 : Nat.Prime 5307122663 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (67, 1), (2329729, 1)]) (.cons p2 (.cons p17 (.cons p67 (.cons p2329729 .nil)))) (by decide +kernel)
private theorem row18211 : Covered 18211 18212 :=
  one (certified_pair (j:=18211) (d:=165) p5307122333 p5307122663 (by decide +kernel))
private theorem p31249 : Nat.Prime 31249 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p42463 : Nat.Prime 42463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p337 .nil)))) (by decide +kernel)
private theorem p5307705149 : Nat.Prime 5307705149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31249, 1), (42463, 1)]) (.cons p2 (.cons p31249 (.cons p42463 .nil))) (by decide +kernel)
private theorem p49201 : Nat.Prime 49201 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p53939 : Nat.Prime 53939 :=
  certified_prime (a:=2) (f:=[(2, 1), (149, 1), (181, 1)]) (.cons p2 (.cons p149 (.cons p181 .nil))) (by decide +kernel)
private theorem p5307705479 : Nat.Prime 5307705479 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (49201, 1), (53939, 1)]) (.cons p2 (.cons p49201 (.cons p53939 .nil))) (by decide +kernel)
private theorem row18212 : Covered 18212 18213 :=
  one (certified_pair (j:=18212) (d:=165) p5307705149 p5307705479 (by decide +kernel))
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p4114951 : Nat.Prime 4114951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (3919, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3919 .nil))))) (by decide +kernel)
private theorem p5308286791 : Nat.Prime 5308286791 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (4114951, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p4114951 .nil))))) (by decide +kernel)
private theorem p33757 : Nat.Prime 33757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p97 .nil)))) (by decide +kernel)
private theorem p135029 : Nat.Prime 135029 :=
  certified_prime (a:=2) (f:=[(2, 2), (33757, 1)]) (.cons p2 (.cons p33757 .nil)) (by decide +kernel)
private theorem p270059 : Nat.Prime 270059 :=
  certified_prime (a:=2) (f:=[(2, 1), (135029, 1)]) (.cons p2 (.cons p135029 .nil)) (by decide +kernel)
private theorem p540119 : Nat.Prime 540119 :=
  certified_prime (a:=13) (f:=[(2, 1), (270059, 1)]) (.cons p2 (.cons p270059 .nil)) (by decide +kernel)
private theorem p5308289533 : Nat.Prime 5308289533 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (13, 1), (540119, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p540119 .nil))))) (by decide +kernel)
private theorem row18213 : Covered 18213 18214 :=
  one (certified_pair (j:=18213) (d:=1371) p5308286791 p5308289533 (by decide +kernel))
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p461801 : Nat.Prime 461801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (2309, 1)]) (.cons p2 (.cons p5 (.cons p2309 .nil))) (by decide +kernel)
private theorem p923603 : Nat.Prime 923603 :=
  certified_prime (a:=2) (f:=[(2, 1), (461801, 1)]) (.cons p2 (.cons p461801 .nil)) (by decide +kernel)
private theorem p5541619 : Nat.Prime 5541619 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (923603, 1)]) (.cons p2 (.cons p3 (.cons p923603 .nil))) (by decide +kernel)
private theorem p5308871003 : Nat.Prime 5308871003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (479, 1), (5541619, 1)]) (.cons p2 (.cons p479 (.cons p5541619 .nil))) (by decide +kernel)
private theorem p5308871081 : Nat.Prime 5308871081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (101, 1), (113, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p101 (.cons p113 (.cons p401 .nil)))))) (by decide +kernel)
private theorem row18214 : Covered 18214 18215 :=
  one (certified_pair (j:=18214) (d:=39) p5308871003 p5308871081 (by decide +kernel))
private theorem p10357 : Nat.Prime 10357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p5309453909 : Nat.Prime 5309453909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (61, 1), (191, 1), (10357, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p191 (.cons p10357 .nil))))) (by decide +kernel)
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p5309453999 : Nat.Prime 5309453999 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (23, 1), (41, 1), (389, 1), (7237, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p389 (.cons p7237 .nil))))) (by decide +kernel)
private theorem row18215 : Covered 18215 18216 :=
  one (certified_pair (j:=18215) (d:=45) p5309453909 p5309453999 (by decide +kernel))
private theorem p442061 : Nat.Prime 442061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (31, 2)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5310036733 : Nat.Prime 5310036733 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (13, 1), (442061, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p442061 .nil)))))) (by decide +kernel)
private theorem p34649 : Nat.Prime 34649 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (71, 1)]) (.cons p2 (.cons p61 (.cons p71 .nil))) (by decide +kernel)
private theorem p623683 : Nat.Prime 623683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (34649, 1)]) (.cons p2 (.cons p3 (.cons p34649 .nil))) (by decide +kernel)
private theorem p5310037063 : Nat.Prime 5310037063 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (43, 1), (623683, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 (.cons p623683 .nil))))) (by decide +kernel)
private theorem row18216 : Covered 18216 18217 :=
  one (certified_pair (j:=18216) (d:=165) p5310036733 p5310037063 (by decide +kernel))
private theorem p9156241 : Nat.Prime 9156241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 6), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5310619781 : Nat.Prime 5310619781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (9156241, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p9156241 .nil)))) (by decide +kernel)
private theorem p9839 : Nat.Prime 9839 :=
  certified_prime (a:=7) (f:=[(2, 1), (4919, 1)]) (.cons p2 (.cons p4919 .nil)) (by decide +kernel)
private theorem p139753157 : Nat.Prime 139753157 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (67, 1), (9839, 1)]) (.cons p2 (.cons p53 (.cons p67 (.cons p9839 .nil)))) (by decide +kernel)
private theorem p5310619967 : Nat.Prime 5310619967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (139753157, 1)]) (.cons p2 (.cons p19 (.cons p139753157 .nil))) (by decide +kernel)
private theorem row18217 : Covered 18217 18218 :=
  one (certified_pair (j:=18217) (d:=93) p5310619781 p5310619967 (by decide +kernel))
private theorem p14411 : Nat.Prime 14411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p5311202873 : Nat.Prime 5311202873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (2003, 1), (14411, 1)]) (.cons p2 (.cons p23 (.cons p2003 (.cons p14411 .nil)))) (by decide +kernel)
private theorem p3313 : Nat.Prime 3313 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p75874327 : Nat.Prime 75874327 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (347, 1), (3313, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p347 (.cons p3313 .nil))))) (by decide +kernel)
private theorem p5311202891 : Nat.Prime 5311202891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (75874327, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p75874327 .nil)))) (by decide +kernel)
private theorem row18218 : Covered 18218 18219 :=
  one (certified_pair (j:=18218) (d:=9) p5311202873 p5311202891 (by decide +kernel))
private theorem p17921 : Nat.Prime 17921 :=
  certified_prime (a:=3) (f:=[(2, 9), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p3584201 : Nat.Prime 3584201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (17921, 1)]) (.cons p2 (.cons p5 (.cons p17921 .nil))) (by decide +kernel)
private theorem p5311785883 : Nat.Prime 5311785883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (3584201, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p3584201 .nil))))) (by decide +kernel)
private theorem p11701 : Nat.Prime 11701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p5311785961 : Nat.Prime 5311785961 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (97, 1), (11701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p97 (.cons p11701 .nil)))))) (by decide +kernel)
private theorem row18219 : Covered 18219 18220 :=
  one (certified_pair (j:=18219) (d:=39) p5311785883 p5311785961 (by decide +kernel))
private theorem p2354773 : Nat.Prime 2354773 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p97 .nil))))) (by decide +kernel)
private theorem p9419093 : Nat.Prime 9419093 :=
  certified_prime (a:=2) (f:=[(2, 2), (2354773, 1)]) (.cons p2 (.cons p2354773 .nil)) (by decide +kernel)
private theorem p56514559 : Nat.Prime 56514559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (9419093, 1)]) (.cons p2 (.cons p3 (.cons p9419093 .nil))) (by decide +kernel)
private theorem p5312368547 : Nat.Prime 5312368547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (47, 1), (56514559, 1)]) (.cons p2 (.cons p47 (.cons p56514559 .nil))) (by decide +kernel)
private theorem p5312369441 : Nat.Prime 5312369441 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (17, 1), (59, 1), (4729, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p59 (.cons p4729 .nil)))))) (by decide +kernel)
private theorem row18220 : Covered 18220 18221 :=
  one (certified_pair (j:=18220) (d:=447) p5312368547 p5312369441 (by decide +kernel))
private theorem p16673 : Nat.Prime 16673 :=
  certified_prime (a:=3) (f:=[(2, 5), (521, 1)]) (.cons p2 (.cons p521 .nil)) (by decide +kernel)
private theorem p5312951489 : Nat.Prime 5312951489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (13, 1), (383, 1), (16673, 1)]) (.cons p2 (.cons p13 (.cons p383 (.cons p16673 .nil)))) (by decide +kernel)
private theorem p11702539 : Nat.Prime 11702539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 2), (1229, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p5312952707 : Nat.Prime 5312952707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (227, 1), (11702539, 1)]) (.cons p2 (.cons p227 (.cons p11702539 .nil))) (by decide +kernel)
private theorem row18221 : Covered 18221 18222 :=
  one (certified_pair (j:=18221) (d:=609) p5312951489 p5312952707 (by decide +kernel))
private theorem p5313535177 : Nat.Prime 5313535177 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (223, 1), (233, 1), (4261, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p233 (.cons p4261 .nil))))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8963 : Nat.Prime 8963 :=
  certified_prime (a:=2) (f:=[(2, 1), (4481, 1)]) (.cons p2 (.cons p4481 .nil)) (by decide +kernel)
private theorem p5313535291 : Nat.Prime 5313535291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (941, 1), (8963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p941 (.cons p8963 .nil)))))) (by decide +kernel)
private theorem row18222 : Covered 18222 18223 :=
  one (certified_pair (j:=18222) (d:=57) p5313535177 p5313535291 (by decide +kernel))
private theorem p99181 : Nat.Prime 99181 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p27969043 : Nat.Prime 27969043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (99181, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p99181 .nil)))) (by decide +kernel)
private theorem p5314118171 : Nat.Prime 5314118171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (27969043, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p27969043 .nil)))) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p90697 : Nat.Prime 90697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (3779, 1)]) (.cons p2 (.cons p3 (.cons p3779 .nil))) (by decide +kernel)
private theorem p664264829 : Nat.Prime 664264829 :=
  certified_prime (a:=2) (f:=[(2, 2), (1831, 1), (90697, 1)]) (.cons p2 (.cons p1831 (.cons p90697 .nil))) (by decide +kernel)
private theorem p5314118633 : Nat.Prime 5314118633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (664264829, 1)]) (.cons p2 (.cons p664264829 .nil)) (by decide +kernel)
private theorem row18223 : Covered 18223 18224 :=
  one (certified_pair (j:=18223) (d:=231) p5314118171 p5314118633 (by decide +kernel))
private theorem p15859 : Nat.Prime 15859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (881, 1)]) (.cons p2 (.cons p3 (.cons p881 .nil))) (by decide +kernel)
private theorem p158591 : Nat.Prime 158591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (15859, 1)]) (.cons p2 (.cons p5 (.cons p15859 .nil))) (by decide +kernel)
private theorem p5314701593 : Nat.Prime 5314701593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (59, 1), (71, 1), (158591, 1)]) (.cons p2 (.cons p59 (.cons p71 (.cons p158591 .nil)))) (by decide +kernel)
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p211741 : Nat.Prime 211741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (3529, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3529 .nil)))) (by decide +kernel)
private theorem p2117411 : Nat.Prime 2117411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (211741, 1)]) (.cons p2 (.cons p5 (.cons p211741 .nil))) (by decide +kernel)
private theorem p5314701611 : Nat.Prime 5314701611 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (251, 1), (2117411, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p2117411 .nil)))) (by decide +kernel)
private theorem row18224 : Covered 18224 18225 :=
  one (certified_pair (j:=18224) (d:=9) p5314701593 p5314701611 (by decide +kernel))
private theorem p9323 : Nat.Prime 9323 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (79, 1)]) (.cons p2 (.cons p59 (.cons p79 .nil))) (by decide +kernel)
private theorem p95021 : Nat.Prime 95021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4751, 1)]) (.cons p2 (.cons p5 (.cons p4751 .nil))) (by decide +kernel)
private theorem p5315284699 : Nat.Prime 5315284699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (9323, 1), (95021, 1)]) (.cons p2 (.cons p3 (.cons p9323 (.cons p95021 .nil)))) (by decide +kernel)
private theorem p31638601 : Nat.Prime 31638601 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 6), (5, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p5315284969 : Nat.Prime 5315284969 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (31638601, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31638601 .nil)))) (by decide +kernel)
private theorem row18225 : Covered 18225 18226 :=
  one (certified_pair (j:=18225) (d:=135) p5315284699 p5315284969 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p10547357 : Nat.Prime 10547357 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (137, 1), (1013, 1)]) (.cons p2 (.cons p19 (.cons p137 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p1328966983 : Nat.Prime 1328966983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (10547357, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p10547357 .nil)))) (by decide +kernel)
private theorem p5315867933 : Nat.Prime 5315867933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1328966983, 1)]) (.cons p2 (.cons p1328966983 .nil)) (by decide +kernel)
private theorem p297641 : Nat.Prime 297641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (1063, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p2657934131 : Nat.Prime 2657934131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (47, 1), (297641, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p297641 .nil))))) (by decide +kernel)
private theorem p5315868263 : Nat.Prime 5315868263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2657934131, 1)]) (.cons p2 (.cons p2657934131 .nil)) (by decide +kernel)
private theorem row18226 : Covered 18226 18227 :=
  one (certified_pair (j:=18226) (d:=165) p5315867933 p5315868263 (by decide +kernel))
private theorem p5316451061 : Nat.Prime 5316451061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (47, 1), (59, 1), (257, 1), (373, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p59 (.cons p257 (.cons p373 .nil)))))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p5316451727 : Nat.Prime 5316451727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (193, 1), (2969, 1), (4639, 1)]) (.cons p2 (.cons p193 (.cons p2969 (.cons p4639 .nil)))) (by decide +kernel)
private theorem row18227 : Covered 18227 18228 :=
  one (certified_pair (j:=18227) (d:=333) p5316451061 p5316451727 (by decide +kernel))
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p443086141 : Nat.Prime 443086141 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (857, 1), (1231, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p857 (.cons p1231 .nil)))))) (by decide +kernel)
private theorem p5317033693 : Nat.Prime 5317033693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (443086141, 1)]) (.cons p2 (.cons p3 (.cons p443086141 .nil))) (by decide +kernel)
private theorem p5317035751 : Nat.Prime 5317035751 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (5, 3), (13, 2), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p59 (.cons p79 .nil)))))) (by decide +kernel)
private theorem row18228 : Covered 18228 18229 :=
  one (certified_pair (j:=18228) (d:=1029) p5317033693 p5317035751 (by decide +kernel))
private theorem p5471 : Nat.Prime 5471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p1871083 : Nat.Prime 1871083 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (5471, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p5471 .nil)))) (by decide +kernel)
private theorem p5317617887 : Nat.Prime 5317617887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (29, 1), (1871083, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p1871083 .nil)))) (by decide +kernel)
private theorem p1329404569 : Nat.Prime 1329404569 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (71, 1), (331, 1), (2357, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p331 (.cons p2357 .nil))))) (by decide +kernel)
private theorem p5317618277 : Nat.Prime 5317618277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1329404569, 1)]) (.cons p2 (.cons p1329404569 .nil)) (by decide +kernel)
private theorem row18229 : Covered 18229 18230 :=
  one (certified_pair (j:=18229) (d:=195) p5317617887 p5317618277 (by decide +kernel))
private theorem p7499 : Nat.Prime 7499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p23 (.cons p163 .nil))) (by decide +kernel)
private theorem p23531863 : Nat.Prime 23531863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (523, 1), (7499, 1)]) (.cons p2 (.cons p3 (.cons p523 (.cons p7499 .nil)))) (by decide +kernel)
private theorem p5318201039 : Nat.Prime 5318201039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (113, 1), (23531863, 1)]) (.cons p2 (.cons p113 (.cons p23531863 .nil))) (by decide +kernel)
private theorem p16453 : Nat.Prime 16453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (457, 1)]) (.cons p2 (.cons p3 (.cons p457 .nil))) (by decide +kernel)
private theorem p80809 : Nat.Prime 80809 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p37 .nil))))) (by decide +kernel)
private theorem p5318201909 : Nat.Prime 5318201909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (16453, 1), (80809, 1)]) (.cons p2 (.cons p16453 (.cons p80809 .nil))) (by decide +kernel)
private theorem row18230 : Covered 18230 18231 :=
  one (certified_pair (j:=18230) (d:=435) p5318201039 p5318201909 (by decide +kernel))
private theorem p26171 : Nat.Prime 26171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2617, 1)]) (.cons p2 (.cons p5 (.cons p2617 .nil))) (by decide +kernel)
private theorem p5318784673 : Nat.Prime 5318784673 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (29, 1), (73, 1), (26171, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 (.cons p26171 .nil))))) (by decide +kernel)
private theorem p14969 : Nat.Prime 14969 :=
  certified_prime (a:=3) (f:=[(2, 3), (1871, 1)]) (.cons p2 (.cons p1871 .nil)) (by decide +kernel)
private theorem p126637741 : Nat.Prime 126637741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (47, 1), (14969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p14969 .nil))))) (by decide +kernel)
private theorem p5318785123 : Nat.Prime 5318785123 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (126637741, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p126637741 .nil)))) (by decide +kernel)
private theorem row18231 : Covered 18231 18232 :=
  one (certified_pair (j:=18231) (d:=225) p5318784673 p5318785123 (by decide +kernel))
private theorem p18671 : Nat.Prime 18671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (1867, 1)]) (.cons p2 (.cons p5 (.cons p1867 .nil))) (by decide +kernel)
private theorem p5319367901 : Nat.Prime 5319367901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (37, 1), (18671, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p37 (.cons p18671 .nil)))))) (by decide +kernel)
private theorem p32579 : Nat.Prime 32579 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (13, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p179 .nil)))) (by decide +kernel)
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p40819 : Nat.Prime 40819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6803, 1)]) (.cons p2 (.cons p3 (.cons p6803 .nil))) (by decide +kernel)
private theorem p2659684403 : Nat.Prime 2659684403 :=
  certified_prime (a:=2) (f:=[(2, 1), (32579, 1), (40819, 1)]) (.cons p2 (.cons p32579 (.cons p40819 .nil))) (by decide +kernel)
private theorem p5319368807 : Nat.Prime 5319368807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2659684403, 1)]) (.cons p2 (.cons p2659684403 .nil)) (by decide +kernel)
private theorem row18232 : Covered 18232 18233 :=
  one (certified_pair (j:=18232) (d:=453) p5319367901 p5319368807 (by decide +kernel))
private theorem p58979 : Nat.Prime 58979 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (797, 1)]) (.cons p2 (.cons p37 (.cons p797 .nil))) (by decide +kernel)
private theorem p117959 : Nat.Prime 117959 :=
  certified_prime (a:=7) (f:=[(2, 1), (58979, 1)]) (.cons p2 (.cons p58979 .nil)) (by decide +kernel)
private theorem p12975491 : Nat.Prime 12975491 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (117959, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p117959 .nil)))) (by decide +kernel)
private theorem p5319951311 : Nat.Prime 5319951311 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (41, 1), (12975491, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p12975491 .nil)))) (by decide +kernel)
private theorem p86011 : Nat.Prime 86011 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p61 .nil))))) (by decide +kernel)
private theorem p5319952373 : Nat.Prime 5319952373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (47, 2), (86011, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p86011 .nil)))) (by decide +kernel)
private theorem row18233 : Covered 18233 18234 :=
  one (certified_pair (j:=18233) (d:=531) p5319951311 p5319952373 (by decide +kernel))
private theorem p60937 : Nat.Prime 60937 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (2539, 1)]) (.cons p2 (.cons p3 (.cons p2539 .nil))) (by decide +kernel)
private theorem p2071859 : Nat.Prime 2071859 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (60937, 1)]) (.cons p2 (.cons p17 (.cons p60937 .nil))) (by decide +kernel)
private theorem p4143719 : Nat.Prime 4143719 :=
  certified_prime (a:=13) (f:=[(2, 1), (2071859, 1)]) (.cons p2 (.cons p2071859 .nil)) (by decide +kernel)
private theorem p5320535197 : Nat.Prime 5320535197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (107, 1), (4143719, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p4143719 .nil)))) (by decide +kernel)
private theorem p5320535527 : Nat.Prime 5320535527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (17, 1), (67, 1), (139, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 (.cons p139 (.cons p1867 .nil)))))) (by decide +kernel)
private theorem row18234 : Covered 18234 18235 :=
  one (certified_pair (j:=18234) (d:=165) p5320535197 p5320535527 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p38007989 : Nat.Prime 38007989 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (367, 1), (1523, 1)]) (.cons p2 (.cons p17 (.cons p367 (.cons p1523 .nil)))) (by decide +kernel)
private theorem p5321118461 : Nat.Prime 5321118461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (38007989, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p38007989 .nil)))) (by decide +kernel)
private theorem p232607 : Nat.Prime 232607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (97, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p109 .nil)))) (by decide +kernel)
private theorem p3256499 : Nat.Prime 3256499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (232607, 1)]) (.cons p2 (.cons p7 (.cons p232607 .nil))) (by decide +kernel)
private theorem p5321119367 : Nat.Prime 5321119367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (43, 1), (3256499, 1)]) (.cons p2 (.cons p19 (.cons p43 (.cons p3256499 .nil)))) (by decide +kernel)
private theorem row18235 : Covered 18235 18236 :=
  one (certified_pair (j:=18235) (d:=453) p5321118461 p5321119367 (by decide +kernel))
private theorem p314113 : Nat.Prime 314113 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p5321702447 : Nat.Prime 5321702447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (43, 1), (197, 1), (314113, 1)]) (.cons p2 (.cons p43 (.cons p197 (.cons p314113 .nil)))) (by decide +kernel)
private theorem p3576413 : Nat.Prime 3576413 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (71, 1), (257, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p257 .nil)))) (by decide +kernel)
private theorem p1330425637 : Nat.Prime 1330425637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (3576413, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p3576413 .nil)))) (by decide +kernel)
private theorem p5321702549 : Nat.Prime 5321702549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1330425637, 1)]) (.cons p2 (.cons p1330425637 .nil)) (by decide +kernel)
private theorem row18236 : Covered 18236 18237 :=
  one (certified_pair (j:=18236) (d:=51) p5321702447 p5321702549 (by decide +kernel))
private theorem p5322285961 : Nat.Prime 5322285961 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (149, 1), (197, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p197 (.cons p1511 .nil)))))) (by decide +kernel)
private theorem p3659 : Nat.Prime 3659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p31 (.cons p59 .nil))) (by decide +kernel)
private theorem p22039 : Nat.Prime 22039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (3673, 1)]) (.cons p2 (.cons p3 (.cons p3673 .nil))) (by decide +kernel)
private theorem p5322286267 : Nat.Prime 5322286267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (3659, 1), (22039, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3659 (.cons p22039 .nil))))) (by decide +kernel)
private theorem row18237 : Covered 18237 18238 :=
  one (certified_pair (j:=18237) (d:=153) p5322285961 p5322286267 (by decide +kernel))
private theorem p196271 : Nat.Prime 196271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (19, 1), (1033, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p133071739 : Nat.Prime 133071739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (196271, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p196271 .nil)))) (by decide +kernel)
private theorem p5322869561 : Nat.Prime 5322869561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (133071739, 1)]) (.cons p2 (.cons p5 (.cons p133071739 .nil))) (by decide +kernel)
private theorem p6373 : Nat.Prime 6373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p38239 : Nat.Prime 38239 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (6373, 1)]) (.cons p2 (.cons p3 (.cons p6373 .nil))) (by decide +kernel)
private theorem p4588681 : Nat.Prime 4588681 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (38239, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p38239 .nil)))) (by decide +kernel)
private theorem p2661434981 : Nat.Prime 2661434981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (4588681, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p4588681 .nil)))) (by decide +kernel)
private theorem p5322869963 : Nat.Prime 5322869963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2661434981, 1)]) (.cons p2 (.cons p2661434981 .nil)) (by decide +kernel)
private theorem row18238 : Covered 18238 18239 :=
  one (certified_pair (j:=18238) (d:=201) p5322869561 p5322869963 (by decide +kernel))
private theorem p27617 : Nat.Prime 27617 :=
  certified_prime (a:=3) (f:=[(2, 5), (863, 1)]) (.cons p2 (.cons p863 .nil)) (by decide +kernel)
private theorem p43634861 : Nat.Prime 43634861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (79, 1), (27617, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p27617 .nil)))) (by decide +kernel)
private theorem p5323453043 : Nat.Prime 5323453043 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (43634861, 1)]) (.cons p2 (.cons p61 (.cons p43634861 .nil))) (by decide +kernel)
private theorem p16635793 : Nat.Prime 16635793 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (17, 1), (19, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p29 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p66543173 : Nat.Prime 66543173 :=
  certified_prime (a:=2) (f:=[(2, 2), (16635793, 1)]) (.cons p2 (.cons p16635793 .nil)) (by decide +kernel)
private theorem p5323453841 : Nat.Prime 5323453841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (66543173, 1)]) (.cons p2 (.cons p5 (.cons p66543173 .nil))) (by decide +kernel)
private theorem row18239 : Covered 18239 18240 :=
  one (certified_pair (j:=18239) (d:=399) p5323453043 p5323453841 (by decide +kernel))
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p4694917 : Nat.Prime 4694917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (239, 1), (1637, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p1637 .nil)))) (by decide +kernel)
private theorem p5324035879 : Nat.Prime 5324035879 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 4), (7, 1), (4694917, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4694917 .nil)))) (by decide +kernel)
private theorem p47809 : Nat.Prime 47809 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p191237 : Nat.Prime 191237 :=
  certified_prime (a:=2) (f:=[(2, 2), (47809, 1)]) (.cons p2 (.cons p47809 .nil)) (by decide +kernel)
private theorem p15298961 : Nat.Prime 15298961 :=
  certified_prime (a:=7) (f:=[(2, 4), (5, 1), (191237, 1)]) (.cons p2 (.cons p5 (.cons p191237 .nil))) (by decide +kernel)
private theorem p5324038429 : Nat.Prime 5324038429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (15298961, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p15298961 .nil)))) (by decide +kernel)
private theorem row18240 : Covered 18240 18241 :=
  one (certified_pair (j:=18240) (d:=1275) p5324035879 p5324038429 (by decide +kernel))
private theorem p2467 : Nat.Prime 2467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p24671 : Nat.Prime 24671 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (2467, 1)]) (.cons p2 (.cons p5 (.cons p2467 .nil))) (by decide +kernel)
private theorem p197369 : Nat.Prime 197369 :=
  certified_prime (a:=3) (f:=[(2, 3), (24671, 1)]) (.cons p2 (.cons p24671 .nil)) (by decide +kernel)
private theorem p5324620883 : Nat.Prime 5324620883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (47, 1), (197369, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p47 (.cons p197369 .nil))))) (by decide +kernel)
private theorem p25599139 : Nat.Prime 25599139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (61, 1), (3041, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p61 (.cons p3041 .nil))))) (by decide +kernel)
private theorem p5324620913 : Nat.Prime 5324620913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (25599139, 1)]) (.cons p2 (.cons p13 (.cons p25599139 .nil))) (by decide +kernel)
private theorem row18241 : Covered 18241 18242 :=
  one (certified_pair (j:=18241) (d:=15) p5324620883 p5324620913 (by decide +kernel))
private theorem p242054713 : Nat.Prime 242054713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1741, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p1741 (.cons p1931 .nil)))) (by decide +kernel)
private theorem p5325203687 : Nat.Prime 5325203687 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (242054713, 1)]) (.cons p2 (.cons p11 (.cons p242054713 .nil))) (by decide +kernel)
private theorem p87701 : Nat.Prime 87701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (877, 1)]) (.cons p2 (.cons p5 (.cons p877 .nil))) (by decide +kernel)
private theorem p5788267 : Nat.Prime 5788267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (87701, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p87701 .nil)))) (by decide +kernel)
private theorem p266260283 : Nat.Prime 266260283 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (5788267, 1)]) (.cons p2 (.cons p23 (.cons p5788267 .nil))) (by decide +kernel)
private theorem p5325205661 : Nat.Prime 5325205661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (266260283, 1)]) (.cons p2 (.cons p5 (.cons p266260283 .nil))) (by decide +kernel)
private theorem row18242 : Covered 18242 18243 :=
  one (certified_pair (j:=18242) (d:=987) p5325203687 p5325205661 (by decide +kernel))
private theorem p25360897 : Nat.Prime 25360897 :=
  certified_prime (a:=5) (f:=[(2, 9), (3, 1), (11, 1), (19, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p79 .nil))))) (by decide +kernel)
private theorem p5325788371 : Nat.Prime 5325788371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (25360897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p25360897 .nil))))) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5325788593 : Nat.Prime 5325788593 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (31, 1), (409, 1), (2917, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p409 (.cons p2917 .nil))))) (by decide +kernel)
private theorem row18243 : Covered 18243 18244 :=
  one (certified_pair (j:=18243) (d:=111) p5325788371 p5325788593 (by decide +kernel))
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p5121511 : Nat.Prime 5121511 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (5507, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p5507 .nil))))) (by decide +kernel)
private theorem p204860441 : Nat.Prime 204860441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (5121511, 1)]) (.cons p2 (.cons p5 (.cons p5121511 .nil))) (by decide +kernel)
private theorem p5326371467 : Nat.Prime 5326371467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (204860441, 1)]) (.cons p2 (.cons p13 (.cons p204860441 .nil))) (by decide +kernel)
private theorem p665796647 : Nat.Prime 665796647 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (101, 1), (163, 1), (277, 1)]) (.cons p2 (.cons p73 (.cons p101 (.cons p163 (.cons p277 .nil))))) (by decide +kernel)
private theorem p5326373177 : Nat.Prime 5326373177 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (665796647, 1)]) (.cons p2 (.cons p665796647 .nil)) (by decide +kernel)
private theorem row18244 : Covered 18244 18245 :=
  one (certified_pair (j:=18244) (d:=855) p5326371467 p5326373177 (by decide +kernel))
private theorem p532695619 : Nat.Prime 532695619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (13, 1), (401, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p401 (.cons p811 .nil)))))) (by decide +kernel)
private theorem p5326956191 : Nat.Prime 5326956191 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (532695619, 1)]) (.cons p2 (.cons p5 (.cons p532695619 .nil))) (by decide +kernel)
private theorem p36493 : Nat.Prime 36493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3041, 1)]) (.cons p2 (.cons p3 (.cons p3041 .nil))) (by decide +kernel)
private theorem p5326956197 : Nat.Prime 5326956197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (36493, 2)]) (.cons p2 (.cons p36493 .nil)) (by decide +kernel)
private theorem row18245 : Covered 18245 18246 :=
  one (certified_pair (j:=18245) (d:=3) p5326956191 p5326956197 (by decide +kernel))
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p15855773 : Nat.Prime 15855773 :=
  certified_prime (a:=2) (f:=[(2, 2), (1747, 1), (2269, 1)]) (.cons p2 (.cons p1747 (.cons p2269 .nil))) (by decide +kernel)
private theorem p5327539729 : Nat.Prime 5327539729 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (15855773, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p15855773 .nil)))) (by decide +kernel)
private theorem p887923411 : Nat.Prime 887923411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 3), (37, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p601 .nil)))))) (by decide +kernel)
private theorem p5327540467 : Nat.Prime 5327540467 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (887923411, 1)]) (.cons p2 (.cons p3 (.cons p887923411 .nil))) (by decide +kernel)
private theorem row18246 : Covered 18246 18247 :=
  one (certified_pair (j:=18246) (d:=369) p5327539729 p5327540467 (by decide +kernel))
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p5328123551 : Nat.Prime 5328123551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (43, 1), (331, 1), (7487, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p331 (.cons p7487 .nil))))) (by decide +kernel)
private theorem p716531 : Nat.Prime 716531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (79, 1), (907, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p907 .nil)))) (by decide +kernel)
private theorem p5328124517 : Nat.Prime 5328124517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 2), (716531, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p716531 .nil)))) (by decide +kernel)
private theorem row18247 : Covered 18247 18248 :=
  one (certified_pair (j:=18247) (d:=483) p5328123551 p5328124517 (by decide +kernel))
private theorem p43399 : Nat.Prime 43399 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (2411, 1)]) (.cons p2 (.cons p3 (.cons p2411 .nil))) (by decide +kernel)
private theorem p1041577 : Nat.Prime 1041577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43399, 1)]) (.cons p2 (.cons p3 (.cons p43399 .nil))) (by decide +kernel)
private theorem p5328707933 : Nat.Prime 5328707933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1279, 1), (1041577, 1)]) (.cons p2 (.cons p1279 (.cons p1041577 .nil))) (by decide +kernel)
private theorem p5328708071 : Nat.Prime 5328708071 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (61, 1), (107, 2), (109, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 (.cons p107 (.cons p109 .nil)))))) (by decide +kernel)
private theorem row18248 : Covered 18248 18249 :=
  one (certified_pair (j:=18248) (d:=69) p5328707933 p5328708071 (by decide +kernel))
private theorem p80447 : Nat.Prime 80447 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p5329291963 : Nat.Prime 5329291963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (181, 1), (80447, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p181 (.cons p80447 .nil))))) (by decide +kernel)
private theorem p7549 : Nat.Prime 7549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5329292041 : Nat.Prime 5329292041 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (37, 1), (53, 1), (7549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p53 (.cons p7549 .nil)))))) (by decide +kernel)
private theorem row18249 : Covered 18249 18250 :=
  one (certified_pair (j:=18249) (d:=39) p5329291963 p5329292041 (by decide +kernel))
private theorem p5329875869 : Nat.Prime 5329875869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (107, 2), (181, 1), (643, 1)]) (.cons p2 (.cons p107 (.cons p181 (.cons p643 .nil)))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p5329876199 : Nat.Prime 5329876199 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (113, 1), (4729, 1), (4987, 1)]) (.cons p2 (.cons p113 (.cons p4729 (.cons p4987 .nil)))) (by decide +kernel)
private theorem row18250 : Covered 18250 18251 :=
  one (certified_pair (j:=18250) (d:=165) p5329875869 p5329876199 (by decide +kernel))
private theorem p5330459933 : Nat.Prime 5330459933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (347, 1), (523, 1), (1049, 1)]) (.cons p2 (.cons p7 (.cons p347 (.cons p523 (.cons p1049 .nil))))) (by decide +kernel)
private theorem p444131 : Nat.Prime 444131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (1931, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p1931 .nil)))) (by decide +kernel)
private theorem p5330460263 : Nat.Prime 5330460263 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (353, 1), (444131, 1)]) (.cons p2 (.cons p17 (.cons p353 (.cons p444131 .nil)))) (by decide +kernel)
private theorem row18251 : Covered 18251 18252 :=
  one (certified_pair (j:=18251) (d:=165) p5330459933 p5330460263 (by decide +kernel))
private theorem p126839 : Nat.Prime 126839 :=
  certified_prime (a:=11) (f:=[(2, 1), (63419, 1)]) (.cons p2 (.cons p63419 .nil)) (by decide +kernel)
private theorem p5331043171 : Nat.Prime 5331043171 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (467, 1), (126839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 (.cons p126839 .nil))))) (by decide +kernel)
private theorem p5393 : Nat.Prime 5393 :=
  certified_prime (a:=3) (f:=[(2, 4), (337, 1)]) (.cons p2 (.cons p337 .nil)) (by decide +kernel)
private theorem p5331045217 : Nat.Prime 5331045217 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (1471, 1), (5393, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1471 (.cons p5393 .nil))))) (by decide +kernel)
private theorem row18252 : Covered 18252 18253 :=
  one (certified_pair (j:=18252) (d:=1023) p5331043171 p5331045217 (by decide +kernel))
private theorem p87911 : Nat.Prime 87911 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (59, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p149 .nil)))) (by decide +kernel)
private theorem p3692263 : Nat.Prime 3692263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (87911, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p87911 .nil)))) (by decide +kernel)
private theorem p5331627773 : Nat.Prime 5331627773 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 2), (3692263, 1)]) (.cons p2 (.cons p19 (.cons p3692263 .nil))) (by decide +kernel)
private theorem p460417 : Nat.Prime 460417 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p109 .nil)))) (by decide +kernel)
private theorem p533162887 : Nat.Prime 533162887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (193, 1), (460417, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p460417 .nil)))) (by decide +kernel)
private theorem p5331628871 : Nat.Prime 5331628871 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (533162887, 1)]) (.cons p2 (.cons p5 (.cons p533162887 .nil))) (by decide +kernel)
private theorem row18253 : Covered 18253 18254 :=
  one (certified_pair (j:=18253) (d:=549) p5331627773 p5331628871 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p5332212293 : Nat.Prime 5332212293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (73, 1), (947, 1), (1753, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p947 (.cons p1753 .nil))))) (by decide +kernel)
private theorem p58231 : Nat.Prime 58231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p647 .nil)))) (by decide +kernel)
private theorem p5332212671 : Nat.Prime 5332212671 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (9157, 1), (58231, 1)]) (.cons p2 (.cons p5 (.cons p9157 (.cons p58231 .nil)))) (by decide +kernel)
private theorem row18254 : Covered 18254 18255 :=
  one (certified_pair (j:=18254) (d:=189) p5332212293 p5332212671 (by decide +kernel))
private theorem p501863 : Nat.Prime 501863 :=
  certified_prime (a:=5) (f:=[(2, 1), (349, 1), (719, 1)]) (.cons p2 (.cons p349 (.cons p719 .nil))) (by decide +kernel)
private theorem p5332796239 : Nat.Prime 5332796239 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (23, 1), (501863, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p23 (.cons p501863 .nil)))))) (by decide +kernel)
private theorem p216569 : Nat.Prime 216569 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (23, 1), (107, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2598829 : Nat.Prime 2598829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (216569, 1)]) (.cons p2 (.cons p3 (.cons p216569 .nil))) (by decide +kernel)
private theorem p5332797109 : Nat.Prime 5332797109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (19, 1), (2598829, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2598829 .nil)))) (by decide +kernel)
private theorem row18255 : Covered 18255 18256 :=
  one (certified_pair (j:=18255) (d:=435) p5332796239 p5332797109 (by decide +kernel))
private theorem p9433 : Nat.Prime 9433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p5333380469 : Nat.Prime 5333380469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (83, 1), (131, 1), (9433, 1)]) (.cons p2 (.cons p13 (.cons p83 (.cons p131 (.cons p9433 .nil))))) (by decide +kernel)
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p29304293 : Nat.Prime 29304293 :=
  certified_prime (a:=2) (f:=[(2, 2), (2011, 1), (3643, 1)]) (.cons p2 (.cons p2011 (.cons p3643 .nil))) (by decide +kernel)
private theorem p5333381327 : Nat.Prime 5333381327 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29304293, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29304293 .nil)))) (by decide +kernel)
private theorem row18256 : Covered 18256 18257 :=
  one (certified_pair (j:=18256) (d:=429) p5333380469 p5333381327 (by decide +kernel))
private theorem p12743 : Nat.Prime 12743 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (277, 1)]) (.cons p2 (.cons p23 (.cons p277 .nil))) (by decide +kernel)
private theorem p20929 : Nat.Prime 20929 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p5333964941 : Nat.Prime 5333964941 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (12743, 1), (20929, 1)]) (.cons p2 (.cons p5 (.cons p12743 (.cons p20929 .nil)))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p9137 : Nat.Prime 9137 :=
  certified_prime (a:=3) (f:=[(2, 4), (571, 1)]) (.cons p2 (.cons p571 .nil)) (by decide +kernel)
private theorem p1315729 : Nat.Prime 1315729 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (9137, 1)]) (.cons p2 (.cons p3 (.cons p9137 .nil))) (by decide +kernel)
private theorem p5333965367 : Nat.Prime 5333965367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2027, 1), (1315729, 1)]) (.cons p2 (.cons p2027 (.cons p1315729 .nil))) (by decide +kernel)
private theorem row18257 : Covered 18257 18258 :=
  one (certified_pair (j:=18257) (d:=213) p5333964941 p5333965367 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p71597 : Nat.Prime 71597 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (2557, 1)]) (.cons p2 (.cons p7 (.cons p2557 .nil))) (by decide +kernel)
private theorem p5334549277 : Nat.Prime 5334549277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (887, 1), (71597, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p887 (.cons p71597 .nil))))) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p5334549607 : Nat.Prime 5334549607 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (73, 1), (83, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p73 (.cons p83 (.cons p1193 .nil)))))) (by decide +kernel)
private theorem row18258 : Covered 18258 18259 :=
  one (certified_pair (j:=18258) (d:=165) p5334549277 p5334549607 (by decide +kernel))
private theorem p20747 : Nat.Prime 20747 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4647329 : Nat.Prime 4647329 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (20747, 1)]) (.cons p2 (.cons p7 (.cons p20747 .nil))) (by decide +kernel)
private theorem p5335133693 : Nat.Prime 5335133693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (4647329, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p4647329 .nil)))) (by decide +kernel)
private theorem p28901 : Nat.Prime 28901 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (17, 2)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p578021 : Nat.Prime 578021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (28901, 1)]) (.cons p2 (.cons p5 (.cons p28901 .nil))) (by decide +kernel)
private theorem p5335133831 : Nat.Prime 5335133831 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (13, 1), (71, 1), (578021, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p71 (.cons p578021 .nil))))) (by decide +kernel)
private theorem row18259 : Covered 18259 18260 :=
  one (certified_pair (j:=18259) (d:=69) p5335133693 p5335133831 (by decide +kernel))
private theorem p7039 : Nat.Prime 7039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p126703 : Nat.Prime 126703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7039, 1)]) (.cons p2 (.cons p3 (.cons p7039 .nil))) (by decide +kernel)
private theorem p11910083 : Nat.Prime 11910083 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (126703, 1)]) (.cons p2 (.cons p47 (.cons p126703 .nil))) (by decide +kernel)
private theorem p2667858593 : Nat.Prime 2667858593 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (11910083, 1)]) (.cons p2 (.cons p7 (.cons p11910083 .nil))) (by decide +kernel)
private theorem p5335717187 : Nat.Prime 5335717187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2667858593, 1)]) (.cons p2 (.cons p2667858593 .nil)) (by decide +kernel)
private theorem p15439 : Nat.Prime 15439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 .nil)))) (by decide +kernel)
private theorem p8337061 : Nat.Prime 8337061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (15439, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15439 .nil)))) (by decide +kernel)
private theorem p5335719041 : Nat.Prime 5335719041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (5, 1), (8337061, 1)]) (.cons p2 (.cons p5 (.cons p8337061 .nil))) (by decide +kernel)
private theorem row18260 : Covered 18260 18261 :=
  one (certified_pair (j:=18260) (d:=927) p5335717187 p5335719041 (by decide +kernel))
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p837461 : Nat.Prime 837461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (3221, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3221 .nil)))) (by decide +kernel)
private theorem p15074299 : Nat.Prime 15074299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (837461, 1)]) (.cons p2 (.cons p3 (.cons p837461 .nil))) (by decide +kernel)
private theorem p5336301847 : Nat.Prime 5336301847 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (15074299, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p15074299 .nil)))) (by decide +kernel)
private theorem p16657 : Nat.Prime 16657 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p5336303149 : Nat.Prime 5336303149 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (809, 1), (16657, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p809 (.cons p16657 .nil))))) (by decide +kernel)
private theorem row18261 : Covered 18261 18262 :=
  one (certified_pair (j:=18261) (d:=651) p5336301847 p5336303149 (by decide +kernel))
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p667110853 : Nat.Prime 667110853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2029, 1), (9133, 1)]) (.cons p2 (.cons p3 (.cons p2029 (.cons p9133 .nil)))) (by decide +kernel)
private theorem p2668443413 : Nat.Prime 2668443413 :=
  certified_prime (a:=2) (f:=[(2, 2), (667110853, 1)]) (.cons p2 (.cons p667110853 .nil)) (by decide +kernel)
private theorem p5336886827 : Nat.Prime 5336886827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2668443413, 1)]) (.cons p2 (.cons p2668443413 .nil)) (by decide +kernel)
private theorem p889481 : Nat.Prime 889481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (601, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p601 .nil)))) (by decide +kernel)
private theorem p5336887 : Nat.Prime 5336887 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (889481, 1)]) (.cons p2 (.cons p3 (.cons p889481 .nil))) (by decide +kernel)
private theorem p5336887001 : Nat.Prime 5336887001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 3), (5336887, 1)]) (.cons p2 (.cons p5 (.cons p5336887 .nil))) (by decide +kernel)
private theorem row18262 : Covered 18262 18263 :=
  one (certified_pair (j:=18262) (d:=87) p5336886827 p5336887001 (by decide +kernel))
private theorem p5337471341 : Nat.Prime 5337471341 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (5, 1), (47, 1), (1609, 1), (3529, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p1609 (.cons p3529 .nil))))) (by decide +kernel)
private theorem p34273 : Nat.Prime 34273 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9733 : Nat.Prime 9733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p811 .nil))) (by decide +kernel)
private theorem p38933 : Nat.Prime 38933 :=
  certified_prime (a:=2) (f:=[(2, 2), (9733, 1)]) (.cons p2 (.cons p9733 .nil)) (by decide +kernel)
private theorem p77867 : Nat.Prime 77867 :=
  certified_prime (a:=2) (f:=[(2, 1), (38933, 1)]) (.cons p2 (.cons p38933 .nil)) (by decide +kernel)
private theorem p5337471383 : Nat.Prime 5337471383 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (34273, 1), (77867, 1)]) (.cons p2 (.cons p34273 (.cons p77867 .nil))) (by decide +kernel)
private theorem row18263 : Covered 18263 18264 :=
  one (certified_pair (j:=18263) (d:=21) p5337471341 p5337471383 (by decide +kernel))
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p24713219 : Nat.Prime 24713219 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (67, 1), (4289, 1)]) (.cons p2 (.cons p43 (.cons p67 (.cons p4289 .nil)))) (by decide +kernel)
private theorem p49426439 : Nat.Prime 49426439 :=
  certified_prime (a:=17) (f:=[(2, 1), (24713219, 1)]) (.cons p2 (.cons p24713219 .nil)) (by decide +kernel)
private theorem p5338055413 : Nat.Prime 5338055413 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 3), (49426439, 1)]) (.cons p2 (.cons p3 (.cons p49426439 .nil))) (by decide +kernel)
private theorem p9337 : Nat.Prime 9337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p389 .nil))) (by decide +kernel)
private theorem p5338056271 : Nat.Prime 5338056271 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (19, 1), (59, 1), (9337, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p59 (.cons p9337 .nil))))))) (by decide +kernel)
private theorem row18264 : Covered 18264 18265 :=
  one (certified_pair (j:=18264) (d:=429) p5338055413 p5338056271 (by decide +kernel))
private theorem p20854063 : Nat.Prime 20854063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (571, 1), (2029, 1)]) (.cons p2 (.cons p3 (.cons p571 (.cons p2029 .nil)))) (by decide +kernel)
private theorem p5338640129 : Nat.Prime 5338640129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (20854063, 1)]) (.cons p2 (.cons p20854063 .nil)) (by decide +kernel)
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p20477 : Nat.Prime 20477 :=
  certified_prime (a:=2) (f:=[(2, 2), (5119, 1)]) (.cons p2 (.cons p5119 .nil)) (by decide +kernel)
private theorem p5338640579 : Nat.Prime 5338640579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (61, 1), (2137, 1), (20477, 1)]) (.cons p2 (.cons p61 (.cons p2137 (.cons p20477 .nil)))) (by decide +kernel)
private theorem row18265 : Covered 18265 18266 :=
  one (certified_pair (j:=18265) (d:=225) p5338640129 p5338640579 (by decide +kernel))
private theorem p534671 : Nat.Prime 534671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (127, 1), (421, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p421 .nil)))) (by decide +kernel)
private theorem p5339224607 : Nat.Prime 5339224607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4993, 1), (534671, 1)]) (.cons p2 (.cons p4993 (.cons p534671 .nil))) (by decide +kernel)
private theorem p5339225189 : Nat.Prime 5339225189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (19, 1), (139, 1), (4177, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p139 (.cons p4177 .nil))))) (by decide +kernel)
private theorem row18266 : Covered 18266 18267 :=
  one (certified_pair (j:=18266) (d:=291) p5339224607 p5339225189 (by decide +kernel))
private theorem p59351 : Nat.Prime 59351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (1187, 1)]) (.cons p2 (.cons p5 (.cons p1187 .nil))) (by decide +kernel)
private theorem p5339809471 : Nat.Prime 5339809471 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2999, 1), (59351, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2999 (.cons p59351 .nil))))) (by decide +kernel)
private theorem p5339809477 : Nat.Prime 5339809477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (19, 2), (641, 2)]) (.cons p2 (.cons p3 (.cons p19 (.cons p641 .nil)))) (by decide +kernel)
private theorem row18267 : Covered 18267 18268 :=
  one (certified_pair (j:=18267) (d:=3) p5339809471 p5339809477 (by decide +kernel))
private theorem p68819 : Nat.Prime 68819 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1811, 1)]) (.cons p2 (.cons p19 (.cons p1811 .nil))) (by decide +kernel)
private theorem p137639 : Nat.Prime 137639 :=
  certified_prime (a:=13) (f:=[(2, 1), (68819, 1)]) (.cons p2 (.cons p68819 .nil)) (by decide +kernel)
private theorem p6881951 : Nat.Prime 6881951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (137639, 1)]) (.cons p2 (.cons p5 (.cons p137639 .nil))) (by decide +kernel)
private theorem p5340393977 : Nat.Prime 5340393977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (97, 1), (6881951, 1)]) (.cons p2 (.cons p97 (.cons p6881951 .nil))) (by decide +kernel)
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p13967 : Nat.Prime 13967 :=
  certified_prime (a:=5) (f:=[(2, 1), (6983, 1)]) (.cons p2 (.cons p6983 .nil)) (by decide +kernel)
private theorem p5340394187 : Nat.Prime 5340394187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (5167, 1), (13967, 1)]) (.cons p2 (.cons p37 (.cons p5167 (.cons p13967 .nil)))) (by decide +kernel)
private theorem row18268 : Covered 18268 18269 :=
  one (certified_pair (j:=18268) (d:=105) p5340393977 p5340394187 (by decide +kernel))
private theorem p25013 : Nat.Prime 25013 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (37, 1)]) (.cons p2 (.cons p13 (.cons p37 .nil))) (by decide +kernel)
private theorem p2101093 : Nat.Prime 2101093 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (25013, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p25013 .nil)))) (by decide +kernel)
private theorem p5340978407 : Nat.Prime 5340978407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (41, 1), (2101093, 1)]) (.cons p2 (.cons p31 (.cons p41 (.cons p2101093 .nil)))) (by decide +kernel)
private theorem p3433 : Nat.Prime 3433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p222540793 : Nat.Prime 222540793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (37, 1), (73, 1), (3433, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p73 (.cons p3433 .nil))))) (by decide +kernel)
private theorem p1335244759 : Nat.Prime 1335244759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (222540793, 1)]) (.cons p2 (.cons p3 (.cons p222540793 .nil))) (by decide +kernel)
private theorem p5340979037 : Nat.Prime 5340979037 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1335244759, 1)]) (.cons p2 (.cons p1335244759 .nil)) (by decide +kernel)
private theorem row18269 : Covered 18269 18270 :=
  one (certified_pair (j:=18269) (d:=315) p5340978407 p5340979037 (by decide +kernel))
private theorem p5341563091 : Nat.Prime 5341563091 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (37, 1), (151, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p151 (.cons p3541 .nil)))))) (by decide +kernel)
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p324439 : Nat.Prime 324439 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (23, 1), (2351, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p2351 .nil)))) (by decide +kernel)
private theorem p5341563697 : Nat.Prime 5341563697 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 3), (324439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p324439 .nil)))) (by decide +kernel)
private theorem row18270 : Covered 18270 18271 :=
  one (certified_pair (j:=18270) (d:=303) p5341563091 p5341563697 (by decide +kernel))
private theorem p4567 : Nat.Prime 4567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p5342147777 : Nat.Prime 5342147777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (7, 2), (373, 1), (4567, 1)]) (.cons p2 (.cons p7 (.cons p373 (.cons p4567 .nil)))) (by decide +kernel)
private theorem p6911 : Nat.Prime 6911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p691 .nil))) (by decide +kernel)
private theorem p7588279 : Nat.Prime 7588279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (61, 1), (6911, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p6911 .nil)))) (by decide +kernel)
private theorem p2671074209 : Nat.Prime 2671074209 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (7588279, 1)]) (.cons p2 (.cons p11 (.cons p7588279 .nil))) (by decide +kernel)
private theorem p5342148419 : Nat.Prime 5342148419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2671074209, 1)]) (.cons p2 (.cons p2671074209 .nil)) (by decide +kernel)
private theorem row18271 : Covered 18271 18272 :=
  one (certified_pair (j:=18271) (d:=321) p5342147777 p5342148419 (by decide +kernel))
private theorem p18061 : Nat.Prime 18061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p5342732777 : Nat.Prime 5342732777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (103, 1), (359, 1), (18061, 1)]) (.cons p2 (.cons p103 (.cons p359 (.cons p18061 .nil)))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p48570299 : Nat.Prime 48570299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (883, 1), (3929, 1)]) (.cons p2 (.cons p7 (.cons p883 (.cons p3929 .nil)))) (by decide +kernel)
private theorem p5342732891 : Nat.Prime 5342732891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (48570299, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p48570299 .nil)))) (by decide +kernel)
private theorem row18272 : Covered 18272 18273 :=
  one (certified_pair (j:=18272) (d:=57) p5342732777 p5342732891 (by decide +kernel))
private theorem p73369 : Nat.Prime 73369 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (1019, 1)]) (.cons p2 (.cons p3 (.cons p1019 .nil))) (by decide +kernel)
private theorem p5343317533 : Nat.Prime 5343317533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (17, 2), (73369, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p73369 .nil))))) (by decide +kernel)
private theorem p5343317671 : Nat.Prime 5343317671 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (67, 1), (163, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p67 (.cons p163 (.cons p347 .nil))))))) (by decide +kernel)
private theorem row18273 : Covered 18273 18274 :=
  one (certified_pair (j:=18273) (d:=69) p5343317533 p5343317671 (by decide +kernel))
private theorem p11719 : Nat.Prime 11719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p140629 : Nat.Prime 140629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11719, 1)]) (.cons p2 (.cons p3 (.cons p11719 .nil))) (by decide +kernel)
private theorem p14062901 : Nat.Prime 14062901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (140629, 1)]) (.cons p2 (.cons p5 (.cons p140629 .nil))) (by decide +kernel)
private theorem p5343902381 : Nat.Prime 5343902381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (14062901, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p14062901 .nil)))) (by decide +kernel)
private theorem p1475401 : Nat.Prime 1475401 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 1), (5, 2), (2459, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2459 .nil)))) (by decide +kernel)
private theorem p5343902423 : Nat.Prime 5343902423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1811, 1), (1475401, 1)]) (.cons p2 (.cons p1811 (.cons p1475401 .nil))) (by decide +kernel)
private theorem row18274 : Covered 18274 18275 :=
  one (certified_pair (j:=18274) (d:=21) p5343902381 p5343902423 (by decide +kernel))
private theorem p28549 : Nat.Prime 28549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5344486997 : Nat.Prime 5344486997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (2753, 1), (28549, 1)]) (.cons p2 (.cons p17 (.cons p2753 (.cons p28549 .nil)))) (by decide +kernel)
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p13009 : Nat.Prime 13009 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p5344487471 : Nat.Prime 5344487471 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (5869, 1), (13009, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5869 (.cons p13009 .nil))))) (by decide +kernel)
private theorem row18275 : Covered 18275 18276 :=
  one (certified_pair (j:=18275) (d:=237) p5344486997 p5344487471 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p8501 : Nat.Prime 8501 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 3), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p5345071759 : Nat.Prime 5345071759 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (13, 1), (2687, 1), (8501, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2687 (.cons p8501 .nil))))) (by decide +kernel)
private theorem p63073 : Nat.Prime 63073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p378439 : Nat.Prime 378439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (63073, 1)]) (.cons p2 (.cons p3 (.cons p63073 .nil))) (by decide +kernel)
private theorem p5345072437 : Nat.Prime 5345072437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (107, 1), (378439, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 (.cons p378439 .nil))))) (by decide +kernel)
private theorem row18276 : Covered 18276 18277 :=
  one (certified_pair (j:=18276) (d:=339) p5345071759 p5345072437 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p12809 : Nat.Prime 12809 :=
  certified_prime (a:=3) (f:=[(2, 3), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p17389 : Nat.Prime 17389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1336414207 : Nat.Prime 1336414207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (12809, 1), (17389, 1)]) (.cons p2 (.cons p3 (.cons p12809 (.cons p17389 .nil)))) (by decide +kernel)
private theorem p5345656829 : Nat.Prime 5345656829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1336414207, 1)]) (.cons p2 (.cons p1336414207 .nil)) (by decide +kernel)
private theorem p11353 : Nat.Prime 11353 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p45413 : Nat.Prime 45413 :=
  certified_prime (a:=2) (f:=[(2, 2), (11353, 1)]) (.cons p2 (.cons p11353 .nil)) (by decide +kernel)
private theorem p2543129 : Nat.Prime 2543129 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (45413, 1)]) (.cons p2 (.cons p7 (.cons p45413 .nil))) (by decide +kernel)
private theorem p5345657159 : Nat.Prime 5345657159 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (1051, 1), (2543129, 1)]) (.cons p2 (.cons p1051 (.cons p2543129 .nil))) (by decide +kernel)
private theorem row18277 : Covered 18277 18278 :=
  one (certified_pair (j:=18277) (d:=165) p5345656829 p5345657159 (by decide +kernel))
private theorem p626317 : Nat.Prime 626317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41 (.cons p67 .nil))))) (by decide +kernel)
private theorem p5346241913 : Nat.Prime 5346241913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (97, 1), (626317, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p626317 .nil)))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5346241931 : Nat.Prime 5346241931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (59, 1), (271, 1), (1153, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p59 (.cons p271 (.cons p1153 .nil)))))) (by decide +kernel)
private theorem row18278 : Covered 18278 18279 :=
  one (certified_pair (j:=18278) (d:=9) p5346241913 p5346241931 (by decide +kernel))
private theorem p891137771 : Nat.Prime 891137771 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (59, 1), (809, 1), (1867, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p809 (.cons p1867 .nil))))) (by decide +kernel)
private theorem p5346826627 : Nat.Prime 5346826627 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (891137771, 1)]) (.cons p2 (.cons p3 (.cons p891137771 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p9209 : Nat.Prime 9209 :=
  certified_prime (a:=3) (f:=[(2, 3), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p663049 : Nat.Prime 663049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (9209, 1)]) (.cons p2 (.cons p3 (.cons p9209 .nil))) (by decide +kernel)
private theorem p5346827137 : Nat.Prime 5346827137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 7), (3, 2), (7, 1), (663049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p663049 .nil)))) (by decide +kernel)
private theorem row18279 : Covered 18279 18280 :=
  one (certified_pair (j:=18279) (d:=255) p5346826627 p5346827137 (by decide +kernel))
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5347411709 : Nat.Prime 5347411709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (127, 1), (2381, 1), (4421, 1)]) (.cons p2 (.cons p127 (.cons p2381 (.cons p4421 .nil)))) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p59617 : Nat.Prime 59617 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p953873 : Nat.Prime 953873 :=
  certified_prime (a:=3) (f:=[(2, 4), (59617, 1)]) (.cons p2 (.cons p59617 .nil)) (by decide +kernel)
private theorem p5347412039 : Nat.Prime 5347412039 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2803, 1), (953873, 1)]) (.cons p2 (.cons p2803 (.cons p953873 .nil))) (by decide +kernel)
private theorem row18280 : Covered 18280 18281 :=
  one (certified_pair (j:=18280) (d:=165) p5347411709 p5347412039 (by decide +kernel))
private theorem p2013553 : Nat.Prime 2013553 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (59, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p79 .nil)))) (by decide +kernel)
private theorem p5347996769 : Nat.Prime 5347996769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (83, 1), (2013553, 1)]) (.cons p2 (.cons p83 (.cons p2013553 .nil))) (by decide +kernel)
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p23039 : Nat.Prime 23039 :=
  certified_prime (a:=7) (f:=[(2, 1), (11519, 1)]) (.cons p2 (.cons p11519 .nil)) (by decide +kernel)
private theorem p167124907 : Nat.Prime 167124907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (31, 1), (23039, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p23039 .nil))))) (by decide +kernel)
private theorem p2673998513 : Nat.Prime 2673998513 :=
  certified_prime (a:=3) (f:=[(2, 4), (167124907, 1)]) (.cons p2 (.cons p167124907 .nil)) (by decide +kernel)
private theorem p5347997027 : Nat.Prime 5347997027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2673998513, 1)]) (.cons p2 (.cons p2673998513 .nil)) (by decide +kernel)
private theorem row18281 : Covered 18281 18282 :=
  one (certified_pair (j:=18281) (d:=129) p5347996769 p5347997027 (by decide +kernel))
private theorem p2345869 : Nat.Prime 2345869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1), (29, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p107 .nil))))) (by decide +kernel)
private theorem p9383477 : Nat.Prime 9383477 :=
  certified_prime (a:=2) (f:=[(2, 2), (2345869, 1)]) (.cons p2 (.cons p2345869 .nil)) (by decide +kernel)
private theorem p5348581891 : Nat.Prime 5348581891 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (9383477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p9383477 .nil))))) (by decide +kernel)
private theorem p10789 : Nat.Prime 10789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5348582017 : Nat.Prime 5348582017 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 7), (3, 1), (1291, 1), (10789, 1)]) (.cons p2 (.cons p3 (.cons p1291 (.cons p10789 .nil)))) (by decide +kernel)
private theorem row18282 : Covered 18282 18283 :=
  one (certified_pair (j:=18282) (d:=63) p5348581891 p5348582017 (by decide +kernel))
private theorem p66701 : Nat.Prime 66701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p400207 : Nat.Prime 400207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (66701, 1)]) (.cons p2 (.cons p3 (.cons p66701 .nil))) (by decide +kernel)
private theorem p5349166763 : Nat.Prime 5349166763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (41, 1), (163, 1), (400207, 1)]) (.cons p2 (.cons p41 (.cons p163 (.cons p400207 .nil)))) (by decide +kernel)
private theorem p9067 : Nat.Prime 9067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p1511 .nil))) (by decide +kernel)
private theorem p5349167321 : Nat.Prime 5349167321 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (7, 3), (43, 1), (9067, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p9067 .nil))))) (by decide +kernel)
private theorem row18283 : Covered 18283 18284 :=
  one (certified_pair (j:=18283) (d:=279) p5349166763 p5349167321 (by decide +kernel))
private theorem p73613 : Nat.Prime 73613 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p239 .nil)))) (by decide +kernel)
private theorem p5349751163 : Nat.Prime 5349751163 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (29, 1), (179, 1), (73613, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p179 (.cons p73613 .nil))))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p17107 : Nat.Prime 17107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p2851 .nil))) (by decide +kernel)
private theorem p102643 : Nat.Prime 102643 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (17107, 1)]) (.cons p2 (.cons p3 (.cons p17107 .nil))) (by decide +kernel)
private theorem p5349753161 : Nat.Prime 5349753161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (1303, 1), (102643, 1)]) (.cons p2 (.cons p5 (.cons p1303 (.cons p102643 .nil)))) (by decide +kernel)
private theorem row18284 : Covered 18284 18285 :=
  one (certified_pair (j:=18284) (d:=999) p5349751163 p5349753161 (by decide +kernel))
private theorem p13113571 : Nat.Prime 13113571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (521, 1), (839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p521 (.cons p839 .nil))))) (by decide +kernel)
private theorem p5350336969 : Nat.Prime 5350336969 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (13113571, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p13113571 .nil)))) (by decide +kernel)
private theorem p3416563 : Nat.Prime 3416563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (347, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p547 .nil)))) (by decide +kernel)
private theorem p5350337659 : Nat.Prime 5350337659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (29, 1), (3416563, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p3416563 .nil)))) (by decide +kernel)
private theorem row18285 : Covered 18285 18286 :=
  one (certified_pair (j:=18285) (d:=345) p5350336969 p5350337659 (by decide +kernel))
private theorem p397897 : Nat.Prime 397897 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (59, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p281 .nil)))) (by decide +kernel)
private theorem p1591589 : Nat.Prime 1591589 :=
  certified_prime (a:=2) (f:=[(2, 2), (397897, 1)]) (.cons p2 (.cons p397897 .nil)) (by decide +kernel)
private theorem p5350922219 : Nat.Prime 5350922219 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (41, 2), (1591589, 1)]) (.cons p2 (.cons p41 (.cons p1591589 .nil))) (by decide +kernel)
private theorem p4463 : Nat.Prime 4463 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p23 (.cons p97 .nil))) (by decide +kernel)
private theorem p5350922777 : Nat.Prime 5350922777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (73, 1), (2053, 1), (4463, 1)]) (.cons p2 (.cons p73 (.cons p2053 (.cons p4463 .nil)))) (by decide +kernel)
private theorem row18286 : Covered 18286 18287 :=
  one (certified_pair (j:=18286) (d:=279) p5350922219 p5350922777 (by decide +kernel))
private theorem p899413 : Nat.Prime 899413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (241, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p311 .nil)))) (by decide +kernel)
private theorem p5351507351 : Nat.Prime 5351507351 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (17, 1), (899413, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p899413 .nil))))) (by decide +kernel)
private theorem p14983 : Nat.Prime 14983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p89293 : Nat.Prime 89293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1063 .nil)))) (by decide +kernel)
private theorem p5351508077 : Nat.Prime 5351508077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (14983, 1), (89293, 1)]) (.cons p2 (.cons p14983 (.cons p89293 .nil))) (by decide +kernel)
private theorem row18287 : Covered 18287 18288 :=
  one (certified_pair (j:=18287) (d:=363) p5351507351 p5351508077 (by decide +kernel))
private theorem p19727 : Nat.Prime 19727 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1409, 1)]) (.cons p2 (.cons p7 (.cons p1409 .nil))) (by decide +kernel)
private theorem p5352092917 : Nat.Prime 5352092917 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (23, 1), (983, 1), (19727, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p983 (.cons p19727 .nil))))) (by decide +kernel)
private theorem p68616577 : Nat.Prime 68616577 :=
  certified_prime (a:=10) (f:=[(2, 7), (3, 2), (7, 1), (67, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p127 .nil))))) (by decide +kernel)
private theorem p5352093007 : Nat.Prime 5352093007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (68616577, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p68616577 .nil)))) (by decide +kernel)
private theorem row18288 : Covered 18288 18289 :=
  one (certified_pair (j:=18288) (d:=45) p5352092917 p5352093007 (by decide +kernel))
private theorem p18457 : Nat.Prime 18457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p769 .nil))) (by decide +kernel)
private theorem p36251 : Nat.Prime 36251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 4), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p5352677657 : Nat.Prime 5352677657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (18457, 1), (36251, 1)]) (.cons p2 (.cons p18457 (.cons p36251 .nil))) (by decide +kernel)
private theorem p268547 : Nat.Prime 268547 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (37, 1), (191, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p191 .nil)))) (by decide +kernel)
private theorem p243303583 : Nat.Prime 243303583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (151, 1), (268547, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p268547 .nil)))) (by decide +kernel)
private theorem p5352678827 : Nat.Prime 5352678827 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (243303583, 1)]) (.cons p2 (.cons p11 (.cons p243303583 .nil))) (by decide +kernel)
private theorem row18289 : Covered 18289 18290 :=
  one (certified_pair (j:=18289) (d:=585) p5352677657 p5352678827 (by decide +kernel))
private theorem p8599 : Nat.Prime 8599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p1433 .nil))) (by decide +kernel)
private theorem p705119 : Nat.Prime 705119 :=
  certified_prime (a:=7) (f:=[(2, 1), (41, 1), (8599, 1)]) (.cons p2 (.cons p41 (.cons p8599 .nil))) (by decide +kernel)
private theorem p5353263449 : Nat.Prime 5353263449 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (13, 1), (73, 1), (705119, 1)]) (.cons p2 (.cons p13 (.cons p73 (.cons p705119 .nil)))) (by decide +kernel)
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p5353263659 : Nat.Prime 5353263659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (283, 1), (2659, 1), (3557, 1)]) (.cons p2 (.cons p283 (.cons p2659 (.cons p3557 .nil)))) (by decide +kernel)
private theorem row18290 : Covered 18290 18291 :=
  one (certified_pair (j:=18290) (d:=105) p5353263449 p5353263659 (by decide +kernel))
private theorem p68261 : Nat.Prime 68261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3413, 1)]) (.cons p2 (.cons p5 (.cons p3413 .nil))) (by decide +kernel)
private theorem p2593919 : Nat.Prime 2593919 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (68261, 1)]) (.cons p2 (.cons p19 (.cons p68261 .nil))) (by decide +kernel)
private theorem p5353848817 : Nat.Prime 5353848817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (43, 1), (2593919, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2593919 .nil)))) (by decide +kernel)
private theorem p8017 : Nat.Prime 8017 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p30769247 : Nat.Prime 30769247 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (101, 1), (8017, 1)]) (.cons p2 (.cons p19 (.cons p101 (.cons p8017 .nil)))) (by decide +kernel)
private theorem p5353848979 : Nat.Prime 5353848979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (30769247, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p30769247 .nil)))) (by decide +kernel)
private theorem row18291 : Covered 18291 18292 :=
  one (certified_pair (j:=18291) (d:=81) p5353848817 p5353848979 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5354434181 : Nat.Prime 5354434181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (1583, 1), (3191, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p1583 (.cons p3191 .nil))))) (by decide +kernel)
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p29629 : Nat.Prime 29629 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (823, 1)]) (.cons p2 (.cons p3 (.cons p823 .nil))) (by decide +kernel)
private theorem p45179 : Nat.Prime 45179 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (461, 1)]) (.cons p2 (.cons p7 (.cons p461 .nil))) (by decide +kernel)
private theorem p2677217183 : Nat.Prime 2677217183 :=
  certified_prime (a:=5) (f:=[(2, 1), (29629, 1), (45179, 1)]) (.cons p2 (.cons p29629 (.cons p45179 .nil))) (by decide +kernel)
private theorem p5354434367 : Nat.Prime 5354434367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2677217183, 1)]) (.cons p2 (.cons p2677217183 .nil)) (by decide +kernel)
private theorem row18292 : Covered 18292 18293 :=
  one (certified_pair (j:=18292) (d:=93) p5354434181 p5354434367 (by decide +kernel))
private theorem p8053 : Nat.Prime 8053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p5355019517 : Nat.Prime 5355019517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (17, 1), (127, 1), (8053, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p127 (.cons p8053 .nil)))))) (by decide +kernel)
private theorem p24179 : Nat.Prime 24179 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (157, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5355019847 : Nat.Prime 5355019847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (10067, 1), (24179, 1)]) (.cons p2 (.cons p11 (.cons p10067 (.cons p24179 .nil)))) (by decide +kernel)
private theorem row18293 : Covered 18293 18294 :=
  one (certified_pair (j:=18293) (d:=165) p5355019517 p5355019847 (by decide +kernel))
private theorem p31657 : Nat.Prime 31657 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p1319 .nil))) (by decide +kernel)
private theorem p5355604633 : Nat.Prime 5355604633 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (53, 1), (31657, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p53 (.cons p31657 .nil)))))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p59506729 : Nat.Prime 59506729 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (1087, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p1087 (.cons p2281 .nil)))) (by decide +kernel)
private theorem p5355605611 : Nat.Prime 5355605611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (59506729, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59506729 .nil)))) (by decide +kernel)
private theorem row18294 : Covered 18294 18295 :=
  one (certified_pair (j:=18294) (d:=489) p5355604633 p5355605611 (by decide +kernel))
private theorem p2678095253 : Nat.Prime 2678095253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (1021, 1), (4073, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p1021 (.cons p4073 .nil))))) (by decide +kernel)
private theorem p5356190507 : Nat.Prime 5356190507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2678095253, 1)]) (.cons p2 (.cons p2678095253 .nil)) (by decide +kernel)
private theorem p9883 : Nat.Prime 9883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p5356190681 : Nat.Prime 5356190681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (797, 1), (9883, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p797 (.cons p9883 .nil))))) (by decide +kernel)
private theorem row18295 : Covered 18295 18296 :=
  one (certified_pair (j:=18295) (d:=87) p5356190507 p5356190681 (by decide +kernel))
private theorem p34261 : Nat.Prime 34261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p571 .nil)))) (by decide +kernel)
private theorem p5356775873 : Nat.Prime 5356775873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (349, 1), (34261, 1)]) (.cons p2 (.cons p7 (.cons p349 (.cons p34261 .nil)))) (by decide +kernel)
private theorem p30094249 : Nat.Prime 30094249 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (53, 1), (59, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p59 (.cons p401 .nil))))) (by decide +kernel)
private theorem p5356776323 : Nat.Prime 5356776323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (89, 1), (30094249, 1)]) (.cons p2 (.cons p89 (.cons p30094249 .nil))) (by decide +kernel)
private theorem row18296 : Covered 18296 18297 :=
  one (certified_pair (j:=18296) (d:=225) p5356775873 p5356776323 (by decide +kernel))
private theorem p110261 : Nat.Prime 110261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p149 .nil)))) (by decide +kernel)
private theorem p5357361469 : Nat.Prime 5357361469 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (4049, 1), (110261, 1)]) (.cons p2 (.cons p3 (.cons p4049 (.cons p110261 .nil)))) (by decide +kernel)
private theorem p5357361799 : Nat.Prime 5357361799 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (97, 1), (1609, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1609 (.cons p1907 .nil))))) (by decide +kernel)
private theorem row18297 : Covered 18297 18298 :=
  one (certified_pair (j:=18297) (d:=165) p5357361469 p5357361799 (by decide +kernel))
private theorem p8959777 : Nat.Prime 8959777 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (67, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p199 .nil))))) (by decide +kernel)
private theorem p5357946647 : Nat.Prime 5357946647 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (23, 1), (8959777, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p8959777 .nil)))) (by decide +kernel)
private theorem p18287 : Nat.Prime 18287 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (223, 1)]) (.cons p2 (.cons p41 (.cons p223 .nil))) (by decide +kernel)
private theorem p1755553 : Nat.Prime 1755553 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (18287, 1)]) (.cons p2 (.cons p3 (.cons p18287 .nil))) (by decide +kernel)
private theorem p5357947757 : Nat.Prime 5357947757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (109, 1), (1755553, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p1755553 .nil)))) (by decide +kernel)
private theorem row18298 : Covered 18298 18299 :=
  one (certified_pair (j:=18298) (d:=555) p5357946647 p5357947757 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p260629 : Nat.Prime 260629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (587, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p587 .nil)))) (by decide +kernel)
private theorem p5358532241 : Nat.Prime 5358532241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (257, 1), (260629, 1)]) (.cons p2 (.cons p5 (.cons p257 (.cons p260629 .nil)))) (by decide +kernel)
private theorem p6121 : Nat.Prime 6121 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p61211 : Nat.Prime 61211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6121, 1)]) (.cons p2 (.cons p5 (.cons p6121 .nil))) (by decide +kernel)
private theorem p5358533363 : Nat.Prime 5358533363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (13, 2), (37, 1), (61211, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p61211 .nil))))) (by decide +kernel)
private theorem row18299 : Covered 18299 18300 :=
  one (certified_pair (j:=18299) (d:=561) p5358532241 p5358533363 (by decide +kernel))
private theorem p223296589 : Nat.Prime 223296589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (19, 1), (107, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107 (.cons p113 .nil))))) (by decide +kernel)
private theorem p5359118137 : Nat.Prime 5359118137 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (223296589, 1)]) (.cons p2 (.cons p3 (.cons p223296589 .nil))) (by decide +kernel)
private theorem p3645659 : Nat.Prime 3645659 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (163, 1), (211, 1)]) (.cons p2 (.cons p53 (.cons p163 (.cons p211 .nil)))) (by decide +kernel)
private theorem p5359118731 : Nat.Prime 5359118731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (3645659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3645659 .nil))))) (by decide +kernel)
private theorem row18300 : Covered 18300 18301 :=
  one (certified_pair (j:=18300) (d:=297) p5359118137 p5359118731 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p36599 : Nat.Prime 36599 :=
  certified_prime (a:=19) (f:=[(2, 1), (29, 1), (631, 1)]) (.cons p2 (.cons p29 (.cons p631 .nil))) (by decide +kernel)
private theorem p5359703957 : Nat.Prime 5359703957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (1181, 1), (36599, 1)]) (.cons p2 (.cons p31 (.cons p1181 (.cons p36599 .nil)))) (by decide +kernel)
private theorem p22901 : Nat.Prime 22901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (229, 1)]) (.cons p2 (.cons p5 (.cons p229 .nil))) (by decide +kernel)
private theorem p5359704239 : Nat.Prime 5359704239 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (73, 1), (229, 1), (22901, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p229 (.cons p22901 .nil))))) (by decide +kernel)
private theorem row18301 : Covered 18301 18302 :=
  one (certified_pair (j:=18301) (d:=141) p5359703957 p5359704239 (by decide +kernel))
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p27733 : Nat.Prime 27733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2311, 1)]) (.cons p2 (.cons p3 (.cons p2311 .nil))) (by decide +kernel)
private theorem p5360289707 : Nat.Prime 5360289707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (241, 1), (401, 1), (27733, 1)]) (.cons p2 (.cons p241 (.cons p401 (.cons p27733 .nil)))) (by decide +kernel)
private theorem p5360289881 : Nat.Prime 5360289881 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (19, 1), (421, 1), (1523, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p421 (.cons p1523 .nil)))))) (by decide +kernel)
private theorem row18302 : Covered 18302 18303 :=
  one (certified_pair (j:=18302) (d:=87) p5360289707 p5360289881 (by decide +kernel))
private theorem p100267 : Nat.Prime 100267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p983 .nil)))) (by decide +kernel)
private theorem p5360875423 : Nat.Prime 5360875423 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (67, 1), (100267, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p67 (.cons p100267 .nil)))))) (by decide +kernel)
private theorem p1540481 : Nat.Prime 1540481 :=
  certified_prime (a:=6) (f:=[(2, 7), (5, 1), (29, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p83 .nil)))) (by decide +kernel)
private theorem p3080963 : Nat.Prime 3080963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1540481, 1)]) (.cons p2 (.cons p1540481 .nil)) (by decide +kernel)
private theorem p5360875621 : Nat.Prime 5360875621 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (3080963, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p3080963 .nil))))) (by decide +kernel)
private theorem row18303 : Covered 18303 18304 :=
  one (certified_pair (j:=18303) (d:=99) p5360875423 p5360875621 (by decide +kernel))
private theorem p830719 : Nat.Prime 830719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (19, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p347 .nil))))) (by decide +kernel)
private theorem p5361460427 : Nat.Prime 5361460427 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (461, 1), (830719, 1)]) (.cons p2 (.cons p7 (.cons p461 (.cons p830719 .nil)))) (by decide +kernel)
private theorem p1070579 : Nat.Prime 1070579 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (3851, 1)]) (.cons p2 (.cons p139 (.cons p3851 .nil))) (by decide +kernel)
private theorem p2141159 : Nat.Prime 2141159 :=
  certified_prime (a:=11) (f:=[(2, 1), (1070579, 1)]) (.cons p2 (.cons p1070579 .nil)) (by decide +kernel)
private theorem p5361462137 : Nat.Prime 5361462137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (313, 1), (2141159, 1)]) (.cons p2 (.cons p313 (.cons p2141159 .nil))) (by decide +kernel)
private theorem row18304 : Covered 18304 18305 :=
  one (certified_pair (j:=18304) (d:=855) p5361460427 p5361462137 (by decide +kernel))
private theorem p16349 : Nat.Prime 16349 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (67, 1)]) (.cons p2 (.cons p61 (.cons p67 .nil))) (by decide +kernel)
private theorem p163987 : Nat.Prime 163987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p181 .nil)))) (by decide +kernel)
private theorem p5362046927 : Nat.Prime 5362046927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (16349, 1), (163987, 1)]) (.cons p2 (.cons p16349 (.cons p163987 .nil))) (by decide +kernel)
private theorem p85601 : Nat.Prime 85601 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p9244909 : Nat.Prime 9244909 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (85601, 1)]) (.cons p2 (.cons p3 (.cons p85601 .nil))) (by decide +kernel)
private theorem p5362047221 : Nat.Prime 5362047221 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (5, 1), (29, 1), (9244909, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p9244909 .nil)))) (by decide +kernel)
private theorem row18305 : Covered 18305 18306 :=
  one (certified_pair (j:=18305) (d:=147) p5362046927 p5362047221 (by decide +kernel))
private theorem p89101 : Nat.Prime 89101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p5362632787 : Nat.Prime 5362632787 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1433, 1), (89101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1433 (.cons p89101 .nil))))) (by decide +kernel)
private theorem p37240507 : Nat.Prime 37240507 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (17, 1), (113, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p113 (.cons p359 .nil))))) (by decide +kernel)
private theorem p5362633009 : Nat.Prime 5362633009 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 2), (37240507, 1)]) (.cons p2 (.cons p3 (.cons p37240507 .nil))) (by decide +kernel)
private theorem row18306 : Covered 18306 18307 :=
  one (certified_pair (j:=18306) (d:=111) p5362632787 p5362633009 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1182889 : Nat.Prime 1182889 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (7, 1), (2347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2347 .nil)))) (by decide +kernel)
private theorem p5363218727 : Nat.Prime 5363218727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2267, 1), (1182889, 1)]) (.cons p2 (.cons p2267 (.cons p1182889 .nil))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p5363218781 : Nat.Prime 5363218781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (107, 1), (659, 1), (3803, 1)]) (.cons p2 (.cons p5 (.cons p107 (.cons p659 (.cons p3803 .nil))))) (by decide +kernel)
private theorem row18307 : Covered 18307 18308 :=
  one (certified_pair (j:=18307) (d:=27) p5363218727 p5363218781 (by decide +kernel))
private theorem p8719 : Nat.Prime 8719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p1453 .nil))) (by decide +kernel)
private theorem p34877 : Nat.Prime 34877 :=
  certified_prime (a:=2) (f:=[(2, 2), (8719, 1)]) (.cons p2 (.cons p8719 .nil)) (by decide +kernel)
private theorem p7533433 : Nat.Prime 7533433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (34877, 1)]) (.cons p2 (.cons p3 (.cons p34877 .nil))) (by decide +kernel)
private theorem p5363804297 : Nat.Prime 5363804297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (89, 1), (7533433, 1)]) (.cons p2 (.cons p89 (.cons p7533433 .nil))) (by decide +kernel)
private theorem p1174213 : Nat.Prime 1174213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p193 .nil)))) (by decide +kernel)
private theorem p2681902493 : Nat.Prime 2681902493 :=
  certified_prime (a:=2) (f:=[(2, 2), (571, 1), (1174213, 1)]) (.cons p2 (.cons p571 (.cons p1174213 .nil))) (by decide +kernel)
private theorem p5363804987 : Nat.Prime 5363804987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2681902493, 1)]) (.cons p2 (.cons p2681902493 .nil)) (by decide +kernel)
private theorem row18308 : Covered 18308 18309 :=
  one (certified_pair (j:=18308) (d:=345) p5363804297 p5363804987 (by decide +kernel))
private theorem p63337 : Nat.Prime 63337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 .nil))))) (by decide +kernel)
private theorem p5364390553 : Nat.Prime 5364390553 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (3529, 1), (63337, 1)]) (.cons p2 (.cons p3 (.cons p3529 (.cons p63337 .nil)))) (by decide +kernel)
private theorem p5364390571 : Nat.Prime 5364390571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (2322247, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p2322247 .nil)))))) (by decide +kernel)
private theorem row18309 : Covered 18309 18310 :=
  one (certified_pair (j:=18309) (d:=9) p5364390553 p5364390571 (by decide +kernel))
private theorem p269029 : Nat.Prime 269029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (47, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5364976319 : Nat.Prime 5364976319 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (13, 2), (59, 1), (269029, 1)]) (.cons p2 (.cons p13 (.cons p59 (.cons p269029 .nil)))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p5387 : Nat.Prime 5387 :=
  certified_prime (a:=2) (f:=[(2, 1), (2693, 1)]) (.cons p2 (.cons p2693 .nil)) (by decide +kernel)
private theorem p129289 : Nat.Prime 129289 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5387, 1)]) (.cons p2 (.cons p3 (.cons p5387 .nil))) (by decide +kernel)
private theorem p14738947 : Nat.Prime 14738947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (129289, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p129289 .nil)))) (by decide +kernel)
private theorem p5364976709 : Nat.Prime 5364976709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (14738947, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p14738947 .nil)))) (by decide +kernel)
private theorem row18310 : Covered 18310 18311 :=
  one (certified_pair (j:=18310) (d:=195) p5364976319 p5364976709 (by decide +kernel))
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p14831 : Nat.Prime 14831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1483, 1)]) (.cons p2 (.cons p5 (.cons p1483 .nil))) (by decide +kernel)
private theorem p29663 : Nat.Prime 29663 :=
  certified_prime (a:=5) (f:=[(2, 1), (14831, 1)]) (.cons p2 (.cons p14831 .nil)) (by decide +kernel)
private theorem p5365562093 : Nat.Prime 5365562093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (4111, 1), (29663, 1)]) (.cons p2 (.cons p11 (.cons p4111 (.cons p29663 .nil)))) (by decide +kernel)
private theorem p58889 : Nat.Prime 58889 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (433, 1)]) (.cons p2 (.cons p17 (.cons p433 .nil))) (by decide +kernel)
private theorem p117779 : Nat.Prime 117779 :=
  certified_prime (a:=2) (f:=[(2, 1), (58889, 1)]) (.cons p2 (.cons p58889 .nil)) (by decide +kernel)
private theorem p235559 : Nat.Prime 235559 :=
  certified_prime (a:=7) (f:=[(2, 1), (117779, 1)]) (.cons p2 (.cons p117779 .nil)) (by decide +kernel)
private theorem p5365562903 : Nat.Prime 5365562903 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (7, 1), (1627, 1), (235559, 1)]) (.cons p2 (.cons p7 (.cons p1627 (.cons p235559 .nil)))) (by decide +kernel)
private theorem row18311 : Covered 18311 18312 :=
  one (certified_pair (j:=18311) (d:=405) p5365562093 p5365562903 (by decide +kernel))
private theorem p12421639 : Nat.Prime 12421639 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (31, 1), (113, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p113 (.cons p197 .nil))))) (by decide +kernel)
private theorem p49686557 : Nat.Prime 49686557 :=
  certified_prime (a:=2) (f:=[(2, 2), (12421639, 1)]) (.cons p2 (.cons p12421639 .nil)) (by decide +kernel)
private theorem p5366148157 : Nat.Prime 5366148157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (49686557, 1)]) (.cons p2 (.cons p3 (.cons p49686557 .nil))) (by decide +kernel)
private theorem p178871629 : Nat.Prime 178871629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 2), (193, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p193 (.cons p457 .nil))))) (by decide +kernel)
private theorem p5366148871 : Nat.Prime 5366148871 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (178871629, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p178871629 .nil)))) (by decide +kernel)
private theorem row18312 : Covered 18312 18313 :=
  one (certified_pair (j:=18312) (d:=357) p5366148157 p5366148871 (by decide +kernel))
private theorem p12619 : Nat.Prime 12619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p5366734511 : Nat.Prime 5366734511 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (71, 1), (599, 1), (12619, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p599 (.cons p12619 .nil))))) (by decide +kernel)
private theorem p3056227 : Nat.Prime 3056227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (19, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p83 .nil))))) (by decide +kernel)
private theorem p5366734613 : Nat.Prime 5366734613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (439, 1), (3056227, 1)]) (.cons p2 (.cons p439 (.cons p3056227 .nil))) (by decide +kernel)
private theorem row18313 : Covered 18313 18314 :=
  one (certified_pair (j:=18313) (d:=51) p5366734511 p5366734613 (by decide +kernel))
private theorem p4078511 : Nat.Prime 4078511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (37, 1), (73, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p73 (.cons p151 .nil))))) (by decide +kernel)
private theorem p5367320477 : Nat.Prime 5367320477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (47, 1), (4078511, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p4078511 .nil)))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p27583 : Nat.Prime 27583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p4597 .nil))) (by decide +kernel)
private theorem p2683660403 : Nat.Prime 2683660403 :=
  certified_prime (a:=2) (f:=[(2, 1), (27583, 1), (48647, 1)]) (.cons p2 (.cons p27583 (.cons p48647 .nil))) (by decide +kernel)
private theorem p5367320807 : Nat.Prime 5367320807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2683660403, 1)]) (.cons p2 (.cons p2683660403 .nil)) (by decide +kernel)
private theorem row18314 : Covered 18314 18315 :=
  one (certified_pair (j:=18314) (d:=165) p5367320477 p5367320807 (by decide +kernel))
private theorem p63903649 : Nat.Prime 63903649 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (31, 1), (109, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p109 (.cons p197 .nil))))) (by decide +kernel)
private theorem p5367906517 : Nat.Prime 5367906517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (63903649, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p63903649 .nil)))) (by decide +kernel)
private theorem p641327 : Nat.Prime 641327 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (19, 1), (2411, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p2411 .nil)))) (by decide +kernel)
private theorem p5367906991 : Nat.Prime 5367906991 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (31, 1), (641327, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p641327 .nil))))) (by decide +kernel)
private theorem row18315 : Covered 18315 18316 :=
  one (certified_pair (j:=18315) (d:=237) p5367906517 p5367906991 (by decide +kernel))
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p41177 : Nat.Prime 41177 :=
  certified_prime (a:=3) (f:=[(2, 3), (5147, 1)]) (.cons p2 (.cons p5147 .nil)) (by decide +kernel)
private theorem p5368492553 : Nat.Prime 5368492553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (43, 1), (379, 1), (41177, 1)]) (.cons p2 (.cons p43 (.cons p379 (.cons p41177 .nil)))) (by decide +kernel)
private theorem p753367 : Nat.Prime 753367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (241, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p521 .nil)))) (by decide +kernel)
private theorem p5368493243 : Nat.Prime 5368493243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (509, 1), (753367, 1)]) (.cons p2 (.cons p7 (.cons p509 (.cons p753367 .nil)))) (by decide +kernel)
private theorem row18316 : Covered 18316 18317 :=
  one (certified_pair (j:=18316) (d:=345) p5368492553 p5368493243 (by decide +kernel))
private theorem p19175281 : Nat.Prime 19175281 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (109, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p733 .nil))))) (by decide +kernel)
private theorem p5369078681 : Nat.Prime 5369078681 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (19175281, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19175281 .nil)))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p95876419 : Nat.Prime 95876419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (419, 1), (3467, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p419 (.cons p3467 .nil))))) (by decide +kernel)
private theorem p2684539733 : Nat.Prime 2684539733 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (95876419, 1)]) (.cons p2 (.cons p7 (.cons p95876419 .nil))) (by decide +kernel)
private theorem p5369079467 : Nat.Prime 5369079467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2684539733, 1)]) (.cons p2 (.cons p2684539733 .nil)) (by decide +kernel)
private theorem row18317 : Covered 18317 18318 :=
  one (certified_pair (j:=18317) (d:=393) p5369078681 p5369079467 (by decide +kernel))
private theorem p99571 : Nat.Prime 99571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (3319, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3319 .nil)))) (by decide +kernel)
private theorem p63924583 : Nat.Prime 63924583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (107, 1), (99571, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p99571 .nil)))) (by decide +kernel)
private theorem p5369664973 : Nat.Prime 5369664973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (63924583, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p63924583 .nil)))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p237701 : Nat.Prime 237701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (2377, 1)]) (.cons p2 (.cons p5 (.cons p2377 .nil))) (by decide +kernel)
private theorem p5369665591 : Nat.Prime 5369665591 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (251, 1), (237701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 (.cons p237701 .nil))))) (by decide +kernel)
private theorem row18318 : Covered 18318 18319 :=
  one (certified_pair (j:=18318) (d:=309) p5369664973 p5369665591 (by decide +kernel))
private theorem p1065949 : Nat.Prime 1065949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (6833, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p6833 .nil)))) (by decide +kernel)
private theorem p5370251063 : Nat.Prime 5370251063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (229, 1), (1065949, 1)]) (.cons p2 (.cons p11 (.cons p229 (.cons p1065949 .nil)))) (by decide +kernel)
private theorem p4551061 : Nat.Prime 4551061 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (101, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 (.cons p751 .nil))))) (by decide +kernel)
private theorem p5370251981 : Nat.Prime 5370251981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (59, 1), (4551061, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p4551061 .nil)))) (by decide +kernel)
private theorem row18319 : Covered 18319 18320 :=
  one (certified_pair (j:=18319) (d:=459) p5370251063 p5370251981 (by decide +kernel))
private theorem p92419 : Nat.Prime 92419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p211 .nil)))) (by decide +kernel)
private theorem p5370837767 : Nat.Prime 5370837767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (593, 1), (92419, 1)]) (.cons p2 (.cons p7 (.cons p593 (.cons p92419 .nil)))) (by decide +kernel)
private theorem p26854189 : Nat.Prime 26854189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (71, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p71 (.cons p733 .nil))))) (by decide +kernel)
private theorem p268541891 : Nat.Prime 268541891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (26854189, 1)]) (.cons p2 (.cons p5 (.cons p26854189 .nil))) (by decide +kernel)
private theorem p5370837821 : Nat.Prime 5370837821 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (268541891, 1)]) (.cons p2 (.cons p5 (.cons p268541891 .nil))) (by decide +kernel)
private theorem row18320 : Covered 18320 18321 :=
  one (certified_pair (j:=18320) (d:=27) p5370837767 p5370837821 (by decide +kernel))
private theorem p149057 : Nat.Prime 149057 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (137, 1)]) (.cons p2 (.cons p17 (.cons p137 .nil))) (by decide +kernel)
private theorem p894343 : Nat.Prime 894343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (149057, 1)]) (.cons p2 (.cons p3 (.cons p149057 .nil))) (by decide +kernel)
private theorem p5371424059 : Nat.Prime 5371424059 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (894343, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p894343 .nil)))))) (by decide +kernel)
private theorem p7541 : Nat.Prime 7541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5371424137 : Nat.Prime 5371424137 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (13, 1), (761, 1), (7541, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p761 (.cons p7541 .nil))))) (by decide +kernel)
private theorem row18321 : Covered 18321 18322 :=
  one (certified_pair (j:=18321) (d:=39) p5371424059 p5371424137 (by decide +kernel))
private theorem p128819 : Nat.Prime 128819 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (2221, 1)]) (.cons p2 (.cons p29 (.cons p2221 .nil))) (by decide +kernel)
private theorem p5372009939 : Nat.Prime 5372009939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (29, 1), (719, 1), (128819, 1)]) (.cons p2 (.cons p29 (.cons p719 (.cons p128819 .nil)))) (by decide +kernel)
private theorem p532093 : Nat.Prime 532093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p139 .nil))))) (by decide +kernel)
private theorem p5372010929 : Nat.Prime 5372010929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (631, 1), (532093, 1)]) (.cons p2 (.cons p631 (.cons p532093 .nil))) (by decide +kernel)
private theorem row18322 : Covered 18322 18323 :=
  one (certified_pair (j:=18322) (d:=495) p5372009939 p5372010929 (by decide +kernel))
private theorem p68111 : Nat.Prime 68111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (139, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p5448881 : Nat.Prime 5448881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (68111, 1)]) (.cons p2 (.cons p5 (.cons p68111 .nil))) (by decide +kernel)
private theorem p5372596667 : Nat.Prime 5372596667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (29, 1), (5448881, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p5448881 .nil)))) (by decide +kernel)
private theorem p10601 : Nat.Prime 10601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p530051 : Nat.Prime 530051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (10601, 1)]) (.cons p2 (.cons p5 (.cons p10601 .nil))) (by decide +kernel)
private theorem p5372596937 : Nat.Prime 5372596937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (181, 1), (530051, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p530051 .nil)))) (by decide +kernel)
private theorem row18323 : Covered 18323 18324 :=
  one (certified_pair (j:=18323) (d:=135) p5372596667 p5372596937 (by decide +kernel))
private theorem p356501 : Nat.Prime 356501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (23, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5373183073 : Nat.Prime 5373183073 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (157, 1), (356501, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p356501 .nil)))) (by decide +kernel)
private theorem p19900679 : Nat.Prime 19900679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (349, 1), (4073, 1)]) (.cons p2 (.cons p7 (.cons p349 (.cons p4073 .nil)))) (by decide +kernel)
private theorem p5373183331 : Nat.Prime 5373183331 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 3), (5, 1), (19900679, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19900679 .nil)))) (by decide +kernel)
private theorem row18324 : Covered 18324 18325 :=
  one (certified_pair (j:=18324) (d:=129) p5373183073 p5373183331 (by decide +kernel))
private theorem p2437 : Nat.Prime 2437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p112103 : Nat.Prime 112103 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (2437, 1)]) (.cons p2 (.cons p23 (.cons p2437 .nil))) (by decide +kernel)
private theorem p5373769409 : Nat.Prime 5373769409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (107, 1), (112103, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p112103 .nil)))) (by decide +kernel)
private theorem p7069 : Nat.Prime 7069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p6065203 : Nat.Prime 6065203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (7069, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p7069 .nil))))) (by decide +kernel)
private theorem p5373769859 : Nat.Prime 5373769859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (443, 1), (6065203, 1)]) (.cons p2 (.cons p443 (.cons p6065203 .nil))) (by decide +kernel)
private theorem row18325 : Covered 18325 18326 :=
  one (certified_pair (j:=18325) (d:=225) p5373769409 p5373769859 (by decide +kernel))
private theorem p9161 : Nat.Prime 9161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p229 .nil))) (by decide +kernel)
private theorem p47985319 : Nat.Prime 47985319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (97, 1), (9161, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p9161 .nil)))) (by decide +kernel)
private theorem p5374355729 : Nat.Prime 5374355729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (47985319, 1)]) (.cons p2 (.cons p7 (.cons p47985319 .nil))) (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p47591 : Nat.Prime 47591 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (4759, 1)]) (.cons p2 (.cons p5 (.cons p4759 .nil))) (by decide +kernel)
private theorem p335897279 : Nat.Prime 335897279 :=
  certified_prime (a:=7) (f:=[(2, 1), (3529, 1), (47591, 1)]) (.cons p2 (.cons p3529 (.cons p47591 .nil))) (by decide +kernel)
private theorem p2687178233 : Nat.Prime 2687178233 :=
  certified_prime (a:=3) (f:=[(2, 3), (335897279, 1)]) (.cons p2 (.cons p335897279 .nil)) (by decide +kernel)
private theorem p5374356467 : Nat.Prime 5374356467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2687178233, 1)]) (.cons p2 (.cons p2687178233 .nil)) (by decide +kernel)
private theorem row18326 : Covered 18326 18327 :=
  one (certified_pair (j:=18326) (d:=369) p5374355729 p5374356467 (by decide +kernel))
private theorem p298607921 : Nat.Prime 298607921 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (41, 1), (47, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 (.cons p47 (.cons p149 .nil)))))) (by decide +kernel)
private theorem p5374942579 : Nat.Prime 5374942579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (298607921, 1)]) (.cons p2 (.cons p3 (.cons p298607921 .nil))) (by decide +kernel)
private theorem p238759 : Nat.Prime 238759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (3061, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3061 .nil)))) (by decide +kernel)
private theorem p5374942609 : Nat.Prime 5374942609 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (7, 1), (67, 1), (238759, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p238759 .nil))))) (by decide +kernel)
private theorem row18327 : Covered 18327 18328 :=
  one (certified_pair (j:=18327) (d:=15) p5374942579 p5374942609 (by decide +kernel))
private theorem p38917 : Nat.Prime 38917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p6927227 : Nat.Prime 6927227 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (38917, 1)]) (.cons p2 (.cons p89 (.cons p38917 .nil))) (by decide +kernel)
private theorem p5375528153 : Nat.Prime 5375528153 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (97, 1), (6927227, 1)]) (.cons p2 (.cons p97 (.cons p6927227 .nil))) (by decide +kernel)
private theorem p6101 : Nat.Prime 6101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p5375530091 : Nat.Prime 5375530091 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (307, 1), (6101, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p307 (.cons p6101 .nil)))))) (by decide +kernel)
private theorem row18328 : Covered 18328 18329 :=
  one (certified_pair (j:=18328) (d:=969) p5375528153 p5375530091 (by decide +kernel))
private theorem p5376115457 : Nat.Prime 5376115457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (71, 1), (227, 1), (1303, 1)]) (.cons p2 (.cons p71 (.cons p227 (.cons p1303 .nil)))) (by decide +kernel)
private theorem p10105481 : Nat.Prime 10105481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (17, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p193 .nil)))))) (by decide +kernel)
private theorem p384008279 : Nat.Prime 384008279 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (10105481, 1)]) (.cons p2 (.cons p19 (.cons p10105481 .nil))) (by decide +kernel)
private theorem p5376115907 : Nat.Prime 5376115907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (384008279, 1)]) (.cons p2 (.cons p7 (.cons p384008279 .nil))) (by decide +kernel)
private theorem row18329 : Covered 18329 18330 :=
  one (certified_pair (j:=18329) (d:=225) p5376115457 p5376115907 (by decide +kernel))
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p10007 : Nat.Prime 10007 :=
  certified_prime (a:=5) (f:=[(2, 1), (5003, 1)]) (.cons p2 (.cons p5003 .nil)) (by decide +kernel)
private theorem p5376701059 : Nat.Prime 5376701059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (149, 1), (601, 1), (10007, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p601 (.cons p10007 .nil))))) (by decide +kernel)
private theorem p5376703489 : Nat.Prime 5376703489 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 10), (3, 1), (13, 1), (31, 1), (43, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p43 (.cons p101 .nil)))))) (by decide +kernel)
private theorem row18330 : Covered 18330 18331 :=
  one (certified_pair (j:=18330) (d:=1215) p5376701059 p5376703489 (by decide +kernel))
private theorem p79687 : Nat.Prime 79687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p233 .nil)))) (by decide +kernel)
private theorem p796871 : Nat.Prime 796871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (79687, 1)]) (.cons p2 (.cons p5 (.cons p79687 .nil))) (by decide +kernel)
private theorem p1593743 : Nat.Prime 1593743 :=
  certified_prime (a:=5) (f:=[(2, 1), (796871, 1)]) (.cons p2 (.cons p796871 .nil)) (by decide +kernel)
private theorem p5377288883 : Nat.Prime 5377288883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (241, 1), (1593743, 1)]) (.cons p2 (.cons p7 (.cons p241 (.cons p1593743 .nil)))) (by decide +kernel)
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p336080557 : Nat.Prime 336080557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (7, 1), (97, 1), (4583, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p4583 .nil))))) (by decide +kernel)
private theorem p5377288913 : Nat.Prime 5377288913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (336080557, 1)]) (.cons p2 (.cons p336080557 .nil)) (by decide +kernel)
private theorem row18331 : Covered 18331 18332 :=
  one (certified_pair (j:=18331) (d:=15) p5377288883 p5377288913 (by decide +kernel))
private theorem p1500523 : Nat.Prime 1500523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (47, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 (.cons p313 .nil))))) (by decide +kernel)
private theorem p6002093 : Nat.Prime 6002093 :=
  certified_prime (a:=2) (f:=[(2, 2), (1500523, 1)]) (.cons p2 (.cons p1500523 .nil)) (by decide +kernel)
private theorem p5377875329 : Nat.Prime 5377875329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (7, 1), (6002093, 1)]) (.cons p2 (.cons p7 (.cons p6002093 .nil))) (by decide +kernel)
private theorem p5377875779 : Nat.Prime 5377875779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (23, 1), (37, 1), (61, 1), (277, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p23 (.cons p37 (.cons p61 (.cons p277 .nil))))))) (by decide +kernel)
private theorem row18332 : Covered 18332 18333 :=
  one (certified_pair (j:=18332) (d:=225) p5377875329 p5377875779 (by decide +kernel))
private theorem p1003819 : Nat.Prime 1003819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (293, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p571 .nil)))) (by decide +kernel)
private theorem p5378462203 : Nat.Prime 5378462203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (47, 1), (1003819, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p47 (.cons p1003819 .nil))))) (by decide +kernel)
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p14940173 : Nat.Prime 14940173 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (47, 1), (6113, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p6113 .nil)))) (by decide +kernel)
private theorem p5378462281 : Nat.Prime 5378462281 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (14940173, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14940173 .nil)))) (by decide +kernel)
private theorem row18333 : Covered 18333 18334 :=
  one (certified_pair (j:=18333) (d:=39) p5378462203 p5378462281 (by decide +kernel))
private theorem p122251109 : Nat.Prime 122251109 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (197, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p197 (.cons p599 .nil))))) (by decide +kernel)
private theorem p5379048797 : Nat.Prime 5379048797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (122251109, 1)]) (.cons p2 (.cons p11 (.cons p122251109 .nil))) (by decide +kernel)
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p81203 : Nat.Prime 81203 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (3691, 1)]) (.cons p2 (.cons p11 (.cons p3691 .nil))) (by decide +kernel)
private theorem p5379049127 : Nat.Prime 5379049127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (3011, 1), (81203, 1)]) (.cons p2 (.cons p11 (.cons p3011 (.cons p81203 .nil)))) (by decide +kernel)
private theorem row18334 : Covered 18334 18335 :=
  one (certified_pair (j:=18334) (d:=165) p5379048797 p5379049127 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2093243 : Nat.Prime 2093243 :=
  certified_prime (a:=2) (f:=[(2, 1), (587, 1), (1783, 1)]) (.cons p2 (.cons p587 (.cons p1783 .nil))) (by decide +kernel)
private theorem p5379634511 : Nat.Prime 5379634511 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (257, 1), (2093243, 1)]) (.cons p2 (.cons p5 (.cons p257 (.cons p2093243 .nil)))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p5379636917 : Nat.Prime 5379636917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (541, 1), (1087, 1), (2287, 1)]) (.cons p2 (.cons p541 (.cons p1087 (.cons p2287 .nil)))) (by decide +kernel)
private theorem row18335 : Covered 18335 18336 :=
  one (certified_pair (j:=18335) (d:=1203) p5379634511 p5379636917 (by decide +kernel))
private theorem p17713 : Nat.Prime 17713 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 3), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p1133633 : Nat.Prime 1133633 :=
  certified_prime (a:=3) (f:=[(2, 6), (17713, 1)]) (.cons p2 (.cons p17713 .nil)) (by decide +kernel)
private theorem p5380222219 : Nat.Prime 5380222219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (113, 1), (1133633, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p1133633 .nil))))) (by decide +kernel)
private theorem p18681329 : Nat.Prime 18681329 :=
  certified_prime (a:=3) (f:=[(2, 4), (191, 1), (6113, 1)]) (.cons p2 (.cons p191 (.cons p6113 .nil))) (by decide +kernel)
private theorem p224175949 : Nat.Prime 224175949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (18681329, 1)]) (.cons p2 (.cons p3 (.cons p18681329 .nil))) (by decide +kernel)
private theorem p5380222777 : Nat.Prime 5380222777 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (224175949, 1)]) (.cons p2 (.cons p3 (.cons p224175949 .nil))) (by decide +kernel)
private theorem row18336 : Covered 18336 18337 :=
  one (certified_pair (j:=18336) (d:=279) p5380222219 p5380222777 (by decide +kernel))
private theorem p594959 : Nat.Prime 594959 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (13, 1), (467, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p467 .nil)))) (by decide +kernel)
private theorem p5380809197 : Nat.Prime 5380809197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (19, 1), (594959, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p594959 .nil))))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p1104889 : Nat.Prime 1104889 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1), (2423, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p2423 .nil)))) (by decide +kernel)
private theorem p5380809431 : Nat.Prime 5380809431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (487, 1), (1104889, 1)]) (.cons p2 (.cons p5 (.cons p487 (.cons p1104889 .nil)))) (by decide +kernel)
private theorem row18337 : Covered 18337 18338 :=
  one (certified_pair (j:=18337) (d:=117) p5380809197 p5380809431 (by decide +kernel))
private theorem p3823 : Nat.Prime 3823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p38231 : Nat.Prime 38231 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (3823, 1)]) (.cons p2 (.cons p5 (.cons p3823 .nil))) (by decide +kernel)
private theorem p538139557 : Nat.Prime 538139557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (23, 1), (38231, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p38231 .nil))))) (by decide +kernel)
private theorem p5381395571 : Nat.Prime 5381395571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (538139557, 1)]) (.cons p2 (.cons p5 (.cons p538139557 .nil))) (by decide +kernel)
private theorem p5381396753 : Nat.Prime 5381396753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (163, 1), (223, 1), (487, 1)]) (.cons p2 (.cons p19 (.cons p163 (.cons p223 (.cons p487 .nil))))) (by decide +kernel)
private theorem row18338 : Covered 18338 18339 :=
  one (certified_pair (j:=18338) (d:=591) p5381395571 p5381396753 (by decide +kernel))
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p4339 : Nat.Prime 4339 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p5381982787 : Nat.Prime 5381982787 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (3389, 1), (4339, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p3389 (.cons p4339 .nil))))) (by decide +kernel)
private theorem p252533 : Nat.Prime 252533 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (311, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p311 .nil)))) (by decide +kernel)
private theorem p5381983297 : Nat.Prime 5381983297 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 6), (3, 2), (37, 1), (252533, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p252533 .nil)))) (by decide +kernel)
private theorem row18339 : Covered 18339 18340 :=
  one (certified_pair (j:=18339) (d:=255) p5381982787 p5381983297 (by decide +kernel))
private theorem p44131 : Nat.Prime 44131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1471, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p96117319 : Nat.Prime 96117319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 2), (44131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p44131 .nil)))) (by decide +kernel)
private theorem p384469277 : Nat.Prime 384469277 :=
  certified_prime (a:=2) (f:=[(2, 2), (96117319, 1)]) (.cons p2 (.cons p96117319 .nil)) (by decide +kernel)
private theorem p5382569879 : Nat.Prime 5382569879 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (384469277, 1)]) (.cons p2 (.cons p7 (.cons p384469277 .nil))) (by decide +kernel)
private theorem p20947 : Nat.Prime 20947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3491, 1)]) (.cons p2 (.cons p3 (.cons p3491 .nil))) (by decide +kernel)
private theorem p209471 : Nat.Prime 209471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (20947, 1)]) (.cons p2 (.cons p5 (.cons p20947 .nil))) (by decide +kernel)
private theorem p1675769 : Nat.Prime 1675769 :=
  certified_prime (a:=3) (f:=[(2, 3), (209471, 1)]) (.cons p2 (.cons p209471 .nil)) (by decide +kernel)
private theorem p5382570029 : Nat.Prime 5382570029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (73, 1), (1675769, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p1675769 .nil)))) (by decide +kernel)
private theorem row18340 : Covered 18340 18341 :=
  one (certified_pair (j:=18340) (d:=75) p5382569879 p5382570029 (by decide +kernel))
private theorem p18541 : Nat.Prime 18541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 .nil)))) (by decide +kernel)
private theorem p5383156859 : Nat.Prime 5383156859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (179, 1), (811, 1), (18541, 1)]) (.cons p2 (.cons p179 (.cons p811 (.cons p18541 .nil)))) (by decide +kernel)
private theorem p909317 : Nat.Prime 909317 :=
  certified_prime (a:=2) (f:=[(2, 2), (281, 1), (809, 1)]) (.cons p2 (.cons p281 (.cons p809 .nil))) (by decide +kernel)
private theorem p18186341 : Nat.Prime 18186341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (909317, 1)]) (.cons p2 (.cons p5 (.cons p909317 .nil))) (by decide +kernel)
private theorem p5383156937 : Nat.Prime 5383156937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (18186341, 1)]) (.cons p2 (.cons p37 (.cons p18186341 .nil))) (by decide +kernel)
private theorem row18341 : Covered 18341 18342 :=
  one (certified_pair (j:=18341) (d:=39) p5383156859 p5383156937 (by decide +kernel))
private theorem p5383742911 : Nat.Prime 5383742911 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1), (19, 1), (271, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p271 (.cons p383 .nil)))))))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p419687 : Nat.Prime 419687 :=
  certified_prime (a:=5) (f:=[(2, 1), (223, 1), (941, 1)]) (.cons p2 (.cons p223 (.cons p941 .nil))) (by decide +kernel)
private theorem p5383744837 : Nat.Prime 5383744837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1069, 1), (419687, 1)]) (.cons p2 (.cons p3 (.cons p1069 (.cons p419687 .nil)))) (by decide +kernel)
private theorem row18342 : Covered 18342 18343 :=
  one (certified_pair (j:=18342) (d:=963) p5383742911 p5383744837 (by decide +kernel))
private theorem p12527 : Nat.Prime 12527 :=
  certified_prime (a:=5) (f:=[(2, 1), (6263, 1)]) (.cons p2 (.cons p6263 .nil)) (by decide +kernel)
private theorem p5384330087 : Nat.Prime 5384330087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (11311, 1), (12527, 1)]) (.cons p2 (.cons p19 (.cons p11311 (.cons p12527 .nil)))) (by decide +kernel)
private theorem p85303 : Nat.Prime 85303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p677 .nil)))) (by decide +kernel)
private theorem p853031 : Nat.Prime 853031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (85303, 1)]) (.cons p2 (.cons p5 (.cons p85303 .nil))) (by decide +kernel)
private theorem p1346082919 : Nat.Prime 1346082919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1), (853031, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p853031 .nil)))) (by decide +kernel)
private theorem p5384331677 : Nat.Prime 5384331677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1346082919, 1)]) (.cons p2 (.cons p1346082919 .nil)) (by decide +kernel)
private theorem row18343 : Covered 18343 18344 :=
  one (certified_pair (j:=18343) (d:=795) p5384330087 p5384331677 (by decide +kernel))
private theorem p38317 : Nat.Prime 38317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p103 .nil)))) (by decide +kernel)
private theorem p5384917913 : Nat.Prime 5384917913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (1597, 1), (38317, 1)]) (.cons p2 (.cons p11 (.cons p1597 (.cons p38317 .nil)))) (by decide +kernel)
private theorem p4129 : Nat.Prime 4129 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p5384917931 : Nat.Prime 5384917931 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (31, 1), (601, 1), (4129, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p601 (.cons p4129 .nil)))))) (by decide +kernel)
private theorem row18344 : Covered 18344 18345 :=
  one (certified_pair (j:=18344) (d:=9) p5384917913 p5384917931 (by decide +kernel))
private theorem p42742103 : Nat.Prime 42742103 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (941, 1), (1747, 1)]) (.cons p2 (.cons p13 (.cons p941 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p5385504979 : Nat.Prime 5385504979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (42742103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p42742103 .nil)))) (by decide +kernel)
private theorem p14653 : Nat.Prime 14653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5385505009 : Nat.Prime 5385505009 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (19, 1), (31, 1), (14653, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p31 (.cons p14653 .nil)))))) (by decide +kernel)
private theorem row18345 : Covered 18345 18346 :=
  one (certified_pair (j:=18345) (d:=15) p5385504979 p5385505009 (by decide +kernel))
private theorem p2484359 : Nat.Prime 2484359 :=
  certified_prime (a:=11) (f:=[(2, 1), (137, 1), (9067, 1)]) (.cons p2 (.cons p137 (.cons p9067 .nil))) (by decide +kernel)
private theorem p5386090313 : Nat.Prime 5386090313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (271, 1), (2484359, 1)]) (.cons p2 (.cons p271 (.cons p2484359 .nil))) (by decide +kernel)
private theorem p24821 : Nat.Prime 24821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p73 .nil)))) (by decide +kernel)
private theorem p148927 : Nat.Prime 148927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (24821, 1)]) (.cons p2 (.cons p3 (.cons p24821 .nil))) (by decide +kernel)
private theorem p5386093883 : Nat.Prime 5386093883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 2), (107, 1), (148927, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p148927 .nil)))) (by decide +kernel)
private theorem row18346 : Covered 18346 18347 :=
  one (certified_pair (j:=18346) (d:=1785) p5386090313 p5386093883 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p28350943 : Nat.Prime 28350943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (1931, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p1931 (.cons p2447 .nil)))) (by decide +kernel)
private theorem p5386679171 : Nat.Prime 5386679171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (28350943, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p28350943 .nil)))) (by decide +kernel)
private theorem p12893 : Nat.Prime 12893 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (293, 1)]) (.cons p2 (.cons p11 (.cons p293 .nil))) (by decide +kernel)
private theorem p77359 : Nat.Prime 77359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (12893, 1)]) (.cons p2 (.cons p3 (.cons p12893 .nil))) (by decide +kernel)
private theorem p309437 : Nat.Prime 309437 :=
  certified_prime (a:=2) (f:=[(2, 2), (77359, 1)]) (.cons p2 (.cons p77359 .nil)) (by decide +kernel)
private theorem p5386679297 : Nat.Prime 5386679297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 10), (17, 1), (309437, 1)]) (.cons p2 (.cons p17 (.cons p309437 .nil))) (by decide +kernel)
private theorem row18347 : Covered 18347 18348 :=
  one (certified_pair (j:=18347) (d:=63) p5386679171 p5386679297 (by decide +kernel))
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p80347 : Nat.Prime 80347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p5387266351 : Nat.Prime 5387266351 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 2), (5, 2), (149, 1), (80347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p80347 .nil))))) (by decide +kernel)
private theorem p44773 : Nat.Prime 44773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p5387266453 : Nat.Prime 5387266453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (271, 1), (44773, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p271 (.cons p44773 .nil))))) (by decide +kernel)
private theorem row18348 : Covered 18348 18349 :=
  one (certified_pair (j:=18348) (d:=51) p5387266351 p5387266453 (by decide +kernel))
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p207225131 : Nat.Prime 207225131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (829, 1), (3571, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p829 (.cons p3571 .nil))))) (by decide +kernel)
private theorem p5387853407 : Nat.Prime 5387853407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (207225131, 1)]) (.cons p2 (.cons p13 (.cons p207225131 .nil))) (by decide +kernel)
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p22777 : Nat.Prime 22777 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p5387853797 : Nat.Prime 5387853797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (4549, 1), (22777, 1)]) (.cons p2 (.cons p13 (.cons p4549 (.cons p22777 .nil)))) (by decide +kernel)
private theorem row18349 : Covered 18349 18350 :=
  one (certified_pair (j:=18349) (d:=195) p5387853407 p5387853797 (by decide +kernel))
private theorem p36469 : Nat.Prime 36469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p73877 : Nat.Prime 73877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p73 .nil)))) (by decide +kernel)
private theorem p5388440627 : Nat.Prime 5388440627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (36469, 1), (73877, 1)]) (.cons p2 (.cons p36469 (.cons p73877 .nil))) (by decide +kernel)
private theorem p5388441041 : Nat.Prime 5388441041 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (17, 1), (19, 1), (151, 1), (1381, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p151 (.cons p1381 .nil)))))) (by decide +kernel)
private theorem row18350 : Covered 18350 18351 :=
  one (certified_pair (j:=18350) (d:=207) p5388440627 p5388441041 (by decide +kernel))
private theorem p5389027339 : Nat.Prime 5389027339 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (607, 1), (647, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p607 (.cons p647 (.cons p2287 .nil))))) (by decide +kernel)
private theorem p120917 : Nat.Prime 120917 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (37, 1), (43, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p43 .nil)))) (by decide +kernel)
private theorem p5389028857 : Nat.Prime 5389028857 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 3), (3, 2), (619, 1), (120917, 1)]) (.cons p2 (.cons p3 (.cons p619 (.cons p120917 .nil)))) (by decide +kernel)
private theorem row18351 : Covered 18351 18352 :=
  one (certified_pair (j:=18351) (d:=759) p5389027339 p5389028857 (by decide +kernel))
private theorem p89591 : Nat.Prime 89591 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (17, 2), (31, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5389615379 : Nat.Prime 5389615379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (4297, 1), (89591, 1)]) (.cons p2 (.cons p7 (.cons p4297 (.cons p89591 .nil)))) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p111577 : Nat.Prime 111577 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (4649, 1)]) (.cons p2 (.cons p3 (.cons p4649 .nil))) (by decide +kernel)
private theorem p5389615409 : Nat.Prime 5389615409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (3019, 1), (111577, 1)]) (.cons p2 (.cons p3019 (.cons p111577 .nil))) (by decide +kernel)
private theorem row18352 : Covered 18352 18353 :=
  one (certified_pair (j:=18352) (d:=15) p5389615379 p5389615409 (by decide +kernel))
private theorem p8609 : Nat.Prime 8609 :=
  certified_prime (a:=3) (f:=[(2, 5), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p1239697 : Nat.Prime 1239697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (8609, 1)]) (.cons p2 (.cons p3 (.cons p8609 .nil))) (by decide +kernel)
private theorem p5390202557 : Nat.Prime 5390202557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1087, 1), (1239697, 1)]) (.cons p2 (.cons p1087 (.cons p1239697 .nil))) (by decide +kernel)
private theorem p8807521 : Nat.Prime 8807521 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (59, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p311 .nil))))) (by decide +kernel)
private theorem p158535379 : Nat.Prime 158535379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (8807521, 1)]) (.cons p2 (.cons p3 (.cons p8807521 .nil))) (by decide +kernel)
private theorem p5390202887 : Nat.Prime 5390202887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (158535379, 1)]) (.cons p2 (.cons p17 (.cons p158535379 .nil))) (by decide +kernel)
private theorem row18353 : Covered 18353 18354 :=
  one (certified_pair (j:=18353) (d:=165) p5390202557 p5390202887 (by decide +kernel))
private theorem p71143 : Nat.Prime 71143 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (71, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p167 .nil)))) (by decide +kernel)
private theorem p5390789683 : Nat.Prime 5390789683 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (173, 1), (71143, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p173 (.cons p71143 .nil))))) (by decide +kernel)
private theorem p202357 : Nat.Prime 202357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p73 .nil))))) (by decide +kernel)
private theorem p5390790481 : Nat.Prime 5390790481 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (37, 1), (202357, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p202357 .nil))))) (by decide +kernel)
private theorem row18354 : Covered 18354 18355 :=
  one (certified_pair (j:=18354) (d:=399) p5390789683 p5390790481 (by decide +kernel))
private theorem p18353 : Nat.Prime 18353 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (37, 1)]) (.cons p2 (.cons p31 (.cons p37 .nil))) (by decide +kernel)
private theorem p39642481 : Nat.Prime 39642481 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 3), (5, 1), (18353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p18353 .nil)))) (by decide +kernel)
private theorem p5391377417 : Nat.Prime 5391377417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (39642481, 1)]) (.cons p2 (.cons p17 (.cons p39642481 .nil))) (by decide +kernel)
private theorem p241441 : Nat.Prime 241441 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (5, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 .nil)))) (by decide +kernel)
private theorem p5391377531 : Nat.Prime 5391377531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (29, 1), (241441, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p29 (.cons p241441 .nil)))))) (by decide +kernel)
private theorem row18355 : Covered 18355 18356 :=
  one (certified_pair (j:=18355) (d:=57) p5391377417 p5391377531 (by decide +kernel))
private theorem p6221 : Nat.Prime 6221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p103691629 : Nat.Prime 103691629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (463, 1), (6221, 1)]) (.cons p2 (.cons p3 (.cons p463 (.cons p6221 .nil)))) (by decide +kernel)
private theorem p5391964709 : Nat.Prime 5391964709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (103691629, 1)]) (.cons p2 (.cons p13 (.cons p103691629 .nil))) (by decide +kernel)
private theorem p7057 : Nat.Prime 7057 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p28229 : Nat.Prime 28229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7057, 1)]) (.cons p2 (.cons p7057 .nil)) (by decide +kernel)
private theorem p21228209 : Nat.Prime 21228209 :=
  certified_prime (a:=3) (f:=[(2, 4), (47, 1), (28229, 1)]) (.cons p2 (.cons p47 (.cons p28229 .nil))) (by decide +kernel)
private theorem p5391965087 : Nat.Prime 5391965087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (127, 1), (21228209, 1)]) (.cons p2 (.cons p127 (.cons p21228209 .nil))) (by decide +kernel)
private theorem row18356 : Covered 18356 18357 :=
  one (certified_pair (j:=18356) (d:=189) p5391964709 p5391965087 (by decide +kernel))
private theorem p224689669 : Nat.Prime 224689669 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (23, 1), (6121, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p23 (.cons p6121 .nil)))))) (by decide +kernel)
private theorem p5392552057 : Nat.Prime 5392552057 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (224689669, 1)]) (.cons p2 (.cons p3 (.cons p224689669 .nil))) (by decide +kernel)
private theorem p33073 : Nat.Prime 33073 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p5392552651 : Nat.Prime 5392552651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (1087, 1), (33073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1087 (.cons p33073 .nil))))) (by decide +kernel)
private theorem row18357 : Covered 18357 18358 :=
  one (certified_pair (j:=18357) (d:=297) p5392552057 p5392552651 (by decide +kernel))
private theorem p13723 : Nat.Prime 13723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p2287 .nil))) (by decide +kernel)
private theorem p10292251 : Nat.Prime 10292251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (13723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13723 .nil)))) (by decide +kernel)
private theorem p2696569763 : Nat.Prime 2696569763 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (10292251, 1)]) (.cons p2 (.cons p131 (.cons p10292251 .nil))) (by decide +kernel)
private theorem p5393139527 : Nat.Prime 5393139527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2696569763, 1)]) (.cons p2 (.cons p2696569763 .nil)) (by decide +kernel)
private theorem p1348285039 : Nat.Prime 1348285039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (103, 1), (113, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p103 (.cons p113 (.cons p449 .nil)))))) (by decide +kernel)
private theorem p5393140157 : Nat.Prime 5393140157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1348285039, 1)]) (.cons p2 (.cons p1348285039 .nil)) (by decide +kernel)
private theorem row18358 : Covered 18358 18359 :=
  one (certified_pair (j:=18358) (d:=315) p5393139527 p5393140157 (by decide +kernel))
private theorem p10477 : Nat.Prime 10477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p5393727233 : Nat.Prime 5393727233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (2011, 1), (10477, 1)]) (.cons p2 (.cons p2011 (.cons p10477 .nil))) (by decide +kernel)
private theorem p914191 : Nat.Prime 914191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p983 .nil))))) (by decide +kernel)
private theorem p9141911 : Nat.Prime 9141911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (914191, 1)]) (.cons p2 (.cons p5 (.cons p914191 .nil))) (by decide +kernel)
private theorem p5393727491 : Nat.Prime 5393727491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (9141911, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p9141911 .nil)))) (by decide +kernel)
private theorem row18359 : Covered 18359 18360 :=
  one (certified_pair (j:=18359) (d:=129) p5393727233 p5393727491 (by decide +kernel))
private theorem p237217 : Nat.Prime 237217 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 .nil)))) (by decide +kernel)
private theorem p5394314581 : Nat.Prime 5394314581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (379, 1), (237217, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p379 (.cons p237217 .nil))))) (by decide +kernel)
private theorem p552583 : Nat.Prime 552583 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 6), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p5394315247 : Nat.Prime 5394315247 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (3, 1), (1627, 1), (552583, 1)]) (.cons p2 (.cons p3 (.cons p1627 (.cons p552583 .nil)))) (by decide +kernel)
private theorem row18360 : Covered 18360 18361 :=
  one (certified_pair (j:=18360) (d:=333) p5394314581 p5394315247 (by decide +kernel))
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5394902453 : Nat.Prime 5394902453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (157, 1), (2593, 1), (3313, 1)]) (.cons p2 (.cons p157 (.cons p2593 (.cons p3313 .nil)))) (by decide +kernel)
private theorem p36721 : Nat.Prime 36721 :=
  certified_prime (a:=37) (f:=[(2, 4), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p50895307 : Nat.Prime 50895307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (36721, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p36721 .nil))))) (by decide +kernel)
private theorem p5394902543 : Nat.Prime 5394902543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (50895307, 1)]) (.cons p2 (.cons p53 (.cons p50895307 .nil))) (by decide +kernel)
private theorem row18361 : Covered 18361 18362 :=
  one (certified_pair (j:=18361) (d:=45) p5394902453 p5394902543 (by decide +kernel))
private theorem p805297 : Nat.Prime 805297 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (19, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p883 .nil)))) (by decide +kernel)
private theorem p5395489901 : Nat.Prime 5395489901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (67, 1), (805297, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p805297 .nil)))) (by decide +kernel)
private theorem p23873851 : Nat.Prime 23873851 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (11, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p53 .nil))))))) (by decide +kernel)
private theorem p5395490327 : Nat.Prime 5395490327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (113, 1), (23873851, 1)]) (.cons p2 (.cons p113 (.cons p23873851 .nil))) (by decide +kernel)
private theorem row18362 : Covered 18362 18363 :=
  one (certified_pair (j:=18362) (d:=213) p5395489901 p5395490327 (by decide +kernel))
private theorem p5396076397 : Nat.Prime 5396076397 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (71, 1), (223, 1), (9467, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p223 (.cons p9467 .nil))))) (by decide +kernel)
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5396079127 : Nat.Prime 5396079127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (29, 1), (41, 1), (101, 1), (7489, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p41 (.cons p101 (.cons p7489 .nil)))))) (by decide +kernel)
private theorem row18363 : Covered 18363 18364 :=
  one (certified_pair (j:=18363) (d:=1365) p5396076397 p5396079127 (by decide +kernel))
private theorem p2627393 : Nat.Prime 2627393 :=
  certified_prime (a:=3) (f:=[(2, 6), (61, 1), (673, 1)]) (.cons p2 (.cons p61 (.cons p673 .nil))) (by decide +kernel)
private theorem p5396665223 : Nat.Prime 5396665223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (79, 1), (2627393, 1)]) (.cons p2 (.cons p13 (.cons p79 (.cons p2627393 .nil)))) (by decide +kernel)
private theorem p5396665661 : Nat.Prime 5396665661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (251, 2), (4283, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p4283 .nil)))) (by decide +kernel)
private theorem row18364 : Covered 18364 18365 :=
  one (certified_pair (j:=18364) (d:=219) p5396665223 p5396665661 (by decide +kernel))
private theorem p354383 : Nat.Prime 354383 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1), (1489, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p5397253091 : Nat.Prime 5397253091 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (1523, 1), (354383, 1)]) (.cons p2 (.cons p5 (.cons p1523 (.cons p354383 .nil)))) (by decide +kernel)
private theorem p9421 : Nat.Prime 9421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 .nil)))) (by decide +kernel)
private theorem p5397253217 : Nat.Prime 5397253217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (9421, 1), (17903, 1)]) (.cons p2 (.cons p9421 (.cons p17903 .nil))) (by decide +kernel)
private theorem row18365 : Covered 18365 18366 :=
  one (certified_pair (j:=18365) (d:=63) p5397253091 p5397253217 (by decide +kernel))
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p197203 : Nat.Prime 197203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p5397840517 : Nat.Prime 5397840517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (2281, 1), (197203, 1)]) (.cons p2 (.cons p3 (.cons p2281 (.cons p197203 .nil)))) (by decide +kernel)
private theorem p32713 : Nat.Prime 32713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p5397841279 : Nat.Prime 5397841279 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (89, 1), (103, 1), (32713, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p103 (.cons p32713 .nil))))) (by decide +kernel)
private theorem row18366 : Covered 18366 18367 :=
  one (certified_pair (j:=18366) (d:=381) p5397840517 p5397841279 (by decide +kernel))
private theorem p1892857 : Nat.Prime 1892857 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p593 .nil))))) (by decide +kernel)
private theorem p87071423 : Nat.Prime 87071423 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (1892857, 1)]) (.cons p2 (.cons p23 (.cons p1892857 .nil))) (by decide +kernel)
private theorem p5398428227 : Nat.Prime 5398428227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 1), (87071423, 1)]) (.cons p2 (.cons p31 (.cons p87071423 .nil))) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p5398429121 : Nat.Prime 5398429121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (673, 1), (3581, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p673 (.cons p3581 .nil))))) (by decide +kernel)
private theorem row18367 : Covered 18367 18368 :=
  one (certified_pair (j:=18367) (d:=447) p5398428227 p5398429121 (by decide +kernel))
private theorem p5399015891 : Nat.Prime 5399015891 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (17, 1), (103, 1), (503, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p103 (.cons p503 (.cons p613 .nil)))))) (by decide +kernel)
private theorem p30367 : Nat.Prime 30367 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p241 .nil)))) (by decide +kernel)
private theorem p728809 : Nat.Prime 728809 :=
  certified_prime (a:=29) (f:=[(2, 3), (3, 1), (30367, 1)]) (.cons p2 (.cons p3 (.cons p30367 .nil))) (by decide +kernel)
private theorem p5399017073 : Nat.Prime 5399017073 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (463, 1), (728809, 1)]) (.cons p2 (.cons p463 (.cons p728809 .nil))) (by decide +kernel)
private theorem row18368 : Covered 18368 18369 :=
  one (certified_pair (j:=18368) (d:=591) p5399015891 p5399017073 (by decide +kernel))
private theorem p4999633 : Nat.Prime 4999633 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (11, 1), (17, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p557 .nil))))) (by decide +kernel)
private theorem p899933941 : Nat.Prime 899933941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (4999633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4999633 .nil)))) (by decide +kernel)
private theorem p5399603647 : Nat.Prime 5399603647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (899933941, 1)]) (.cons p2 (.cons p3 (.cons p899933941 .nil))) (by decide +kernel)
private theorem p6949 : Nat.Prime 6949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p83389 : Nat.Prime 83389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (6949, 1)]) (.cons p2 (.cons p3 (.cons p6949 .nil))) (by decide +kernel)
private theorem p11841239 : Nat.Prime 11841239 :=
  certified_prime (a:=7) (f:=[(2, 1), (71, 1), (83389, 1)]) (.cons p2 (.cons p71 (.cons p83389 .nil))) (by decide +kernel)
private theorem p449967083 : Nat.Prime 449967083 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (11841239, 1)]) (.cons p2 (.cons p19 (.cons p11841239 .nil))) (by decide +kernel)
private theorem p5399604997 : Nat.Prime 5399604997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (449967083, 1)]) (.cons p2 (.cons p3 (.cons p449967083 .nil))) (by decide +kernel)
private theorem row18369 : Covered 18369 18370 :=
  one (certified_pair (j:=18369) (d:=675) p5399603647 p5399604997 (by decide +kernel))
private theorem p36229 : Nat.Prime 36229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p3019 .nil))) (by decide +kernel)
private theorem p144917 : Nat.Prime 144917 :=
  certified_prime (a:=2) (f:=[(2, 2), (36229, 1)]) (.cons p2 (.cons p36229 .nil)) (by decide +kernel)
private theorem p1159337 : Nat.Prime 1159337 :=
  certified_prime (a:=3) (f:=[(2, 3), (144917, 1)]) (.cons p2 (.cons p144917 .nil)) (by decide +kernel)
private theorem p5400191747 : Nat.Prime 5400191747 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (137, 1), (1159337, 1)]) (.cons p2 (.cons p17 (.cons p137 (.cons p1159337 .nil)))) (by decide +kernel)
private theorem p12211 : Nat.Prime 12211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 .nil))))) (by decide +kernel)
private theorem p5400192641 : Nat.Prime 5400192641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (5, 1), (691, 1), (12211, 1)]) (.cons p2 (.cons p5 (.cons p691 (.cons p12211 .nil)))) (by decide +kernel)
private theorem row18370 : Covered 18370 18371 :=
  one (certified_pair (j:=18370) (d:=447) p5400191747 p5400192641 (by decide +kernel))
private theorem p5400780059 : Nat.Prime 5400780059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (47, 1), (61, 1), (89, 1), (557, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p61 (.cons p89 (.cons p557 .nil)))))) (by decide +kernel)
private theorem p12737689 : Nat.Prime 12737689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (269, 1), (1973, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p1973 .nil)))) (by decide +kernel)
private theorem p5400780137 : Nat.Prime 5400780137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (53, 1), (12737689, 1)]) (.cons p2 (.cons p53 (.cons p12737689 .nil))) (by decide +kernel)
private theorem row18371 : Covered 18371 18372 :=
  one (certified_pair (j:=18371) (d:=39) p5400780059 p5400780137 (by decide +kernel))
private theorem p5401367947 : Nat.Prime 5401367947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (1249, 1), (18481, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1249 (.cons p18481 .nil))))) (by decide +kernel)
private theorem p45011401 : Nat.Prime 45011401 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (7, 2), (1531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1531 .nil))))) (by decide +kernel)
private theorem p5401368121 : Nat.Prime 5401368121 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (45011401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p45011401 .nil)))) (by decide +kernel)
private theorem row18372 : Covered 18372 18373 :=
  one (certified_pair (j:=18372) (d:=87) p5401367947 p5401368121 (by decide +kernel))
private theorem p30161 : Nat.Prime 30161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p675244469 : Nat.Prime 675244469 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (193, 1), (30161, 1)]) (.cons p2 (.cons p29 (.cons p193 (.cons p30161 .nil)))) (by decide +kernel)
private theorem p5401955753 : Nat.Prime 5401955753 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (675244469, 1)]) (.cons p2 (.cons p675244469 .nil)) (by decide +kernel)
private theorem p5401956251 : Nat.Prime 5401956251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 5), (421, 1), (2053, 1)]) (.cons p2 (.cons p5 (.cons p421 (.cons p2053 .nil)))) (by decide +kernel)
private theorem row18373 : Covered 18373 18374 :=
  one (certified_pair (j:=18373) (d:=249) p5401955753 p5401956251 (by decide +kernel))
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p358973 : Nat.Prime 358973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (5279, 1)]) (.cons p2 (.cons p17 (.cons p5279 .nil))) (by decide +kernel)
private theorem p5402543651 : Nat.Prime 5402543651 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (43, 1), (358973, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p358973 .nil))))) (by decide +kernel)
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p627619 : Nat.Prime 627619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (3607, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p3607 .nil)))) (by decide +kernel)
private theorem p5402544353 : Nat.Prime 5402544353 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (269, 1), (627619, 1)]) (.cons p2 (.cons p269 (.cons p627619 .nil))) (by decide +kernel)
private theorem row18374 : Covered 18374 18375 :=
  one (certified_pair (j:=18374) (d:=351) p5402543651 p5402544353 (by decide +kernel))
private theorem p4502609 : Nat.Prime 4502609 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (25583, 1)]) (.cons p2 (.cons p11 (.cons p25583 .nil))) (by decide +kernel)
private theorem p9005219 : Nat.Prime 9005219 :=
  certified_prime (a:=2) (f:=[(2, 1), (4502609, 1)]) (.cons p2 (.cons p4502609 .nil)) (by decide +kernel)
private theorem p5403131401 : Nat.Prime 5403131401 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (9005219, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p9005219 .nil)))) (by decide +kernel)
private theorem p12507251 : Nat.Prime 12507251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 2), (1021, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p25014503 : Nat.Prime 25014503 :=
  certified_prime (a:=5) (f:=[(2, 1), (12507251, 1)]) (.cons p2 (.cons p12507251 .nil)) (by decide +kernel)
private theorem p300174037 : Nat.Prime 300174037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (25014503, 1)]) (.cons p2 (.cons p3 (.cons p25014503 .nil))) (by decide +kernel)
private theorem p5403132667 : Nat.Prime 5403132667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (300174037, 1)]) (.cons p2 (.cons p3 (.cons p300174037 .nil))) (by decide +kernel)
private theorem row18375 : Covered 18375 18376 :=
  one (certified_pair (j:=18375) (d:=633) p5403131401 p5403132667 (by decide +kernel))
private theorem p220057 : Nat.Prime 220057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p173 .nil)))) (by decide +kernel)
private theorem p5403719693 : Nat.Prime 5403719693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (877, 1), (220057, 1)]) (.cons p2 (.cons p7 (.cons p877 (.cons p220057 .nil)))) (by decide +kernel)
private theorem p5403720503 : Nat.Prime 5403720503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (1031, 1), (42961, 1)]) (.cons p2 (.cons p61 (.cons p1031 (.cons p42961 .nil)))) (by decide +kernel)
private theorem row18376 : Covered 18376 18377 :=
  one (certified_pair (j:=18376) (d:=405) p5403719693 p5403720503 (by decide +kernel))
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p7417 : Nat.Prime 7417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p5404308047 : Nat.Prime 5404308047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (139, 1), (2621, 1), (7417, 1)]) (.cons p2 (.cons p139 (.cons p2621 (.cons p7417 .nil)))) (by decide +kernel)
private theorem p20389 : Nat.Prime 20389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p1699 .nil))) (by decide +kernel)
private theorem p5404308341 : Nat.Prime 5404308341 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (457, 1), (20389, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p457 (.cons p20389 .nil))))) (by decide +kernel)
private theorem row18377 : Covered 18377 18378 :=
  one (certified_pair (j:=18377) (d:=147) p5404308047 p5404308341 (by decide +kernel))
private theorem p691871 : Nat.Prime 691871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (43, 1), (1609, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p1609 .nil)))) (by decide +kernel)
private theorem p5404896253 : Nat.Prime 5404896253 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (7, 1), (31, 1), (691871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p691871 .nil))))) (by decide +kernel)
private theorem p2280547 : Nat.Prime 2280547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 1), (61, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p61 (.cons p67 .nil))))) (by decide +kernel)
private theorem p5404896391 : Nat.Prime 5404896391 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (79, 1), (2280547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p2280547 .nil))))) (by decide +kernel)
private theorem row18378 : Covered 18378 18379 :=
  one (certified_pair (j:=18378) (d:=69) p5404896253 p5404896391 (by decide +kernel))
private theorem p2579 : Nat.Prime 2579 :=
  certified_prime (a:=2) (f:=[(2, 1), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p82529 : Nat.Prime 82529 :=
  certified_prime (a:=3) (f:=[(2, 5), (2579, 1)]) (.cons p2 (.cons p2579 .nil)) (by decide +kernel)
private theorem p5405484443 : Nat.Prime 5405484443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (32749, 1), (82529, 1)]) (.cons p2 (.cons p32749 (.cons p82529 .nil))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p135137113 : Nat.Prime 135137113 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (557, 1), (919, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p557 (.cons p919 .nil))))) (by decide +kernel)
private theorem p5405484521 : Nat.Prime 5405484521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (135137113, 1)]) (.cons p2 (.cons p5 (.cons p135137113 .nil))) (by decide +kernel)
private theorem row18379 : Covered 18379 18380 :=
  one (certified_pair (j:=18379) (d:=39) p5405484443 p5405484521 (by decide +kernel))
private theorem p12157 : Nat.Prime 12157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p27793 : Nat.Prime 27793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (193, 1)]) (.cons p2 (.cons p3 (.cons p193 .nil))) (by decide +kernel)
private theorem p5406072017 : Nat.Prime 5406072017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (12157, 1), (27793, 1)]) (.cons p2 (.cons p12157 (.cons p27793 .nil))) (by decide +kernel)
private theorem p2087287 : Nat.Prime 2087287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (331, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p1051 .nil)))) (by decide +kernel)
private theorem p5406073331 : Nat.Prime 5406073331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (2087287, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p2087287 .nil))))) (by decide +kernel)
private theorem row18380 : Covered 18380 18381 :=
  one (certified_pair (j:=18380) (d:=657) p5406072017 p5406073331 (by decide +kernel))
private theorem p1185671 : Nat.Prime 1185671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (139, 1), (853, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p853 .nil)))) (by decide +kernel)
private theorem p23713421 : Nat.Prime 23713421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1185671, 1)]) (.cons p2 (.cons p5 (.cons p1185671 .nil))) (by decide +kernel)
private theorem p5406659989 : Nat.Prime 5406659989 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (23713421, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23713421 .nil)))) (by decide +kernel)
private theorem p341459 : Nat.Prime 341459 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (571, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p571 .nil)))) (by decide +kernel)
private theorem p5406661807 : Nat.Prime 5406661807 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (29, 1), (341459, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 (.cons p341459 .nil)))))) (by decide +kernel)
private theorem row18381 : Covered 18381 18382 :=
  one (certified_pair (j:=18381) (d:=909) p5406659989 p5406661807 (by decide +kernel))
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p1950667 : Nat.Prime 1950667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (83, 1), (3917, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p3917 .nil)))) (by decide +kernel)
private theorem p245784043 : Nat.Prime 245784043 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (7, 1), (1950667, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1950667 .nil)))) (by decide +kernel)
private theorem p5407248947 : Nat.Prime 5407248947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (245784043, 1)]) (.cons p2 (.cons p11 (.cons p245784043 .nil))) (by decide +kernel)
private theorem p67590617 : Nat.Prime 67590617 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1), (281, 2)]) (.cons p2 (.cons p107 (.cons p281 .nil))) (by decide +kernel)
private theorem p5407249361 : Nat.Prime 5407249361 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (67590617, 1)]) (.cons p2 (.cons p5 (.cons p67590617 .nil))) (by decide +kernel)
private theorem row18382 : Covered 18382 18383 :=
  one (certified_pair (j:=18382) (d:=207) p5407248947 p5407249361 (by decide +kernel))
private theorem p81043 : Nat.Prime 81043 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p2703918653 : Nat.Prime 2703918653 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (439, 1), (81043, 1)]) (.cons p2 (.cons p19 (.cons p439 (.cons p81043 .nil)))) (by decide +kernel)
private theorem p5407837307 : Nat.Prime 5407837307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2703918653, 1)]) (.cons p2 (.cons p2703918653 .nil)) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p11457283 : Nat.Prime 11457283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1279, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p1279 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p5407837577 : Nat.Prime 5407837577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (59, 1), (11457283, 1)]) (.cons p2 (.cons p59 (.cons p11457283 .nil))) (by decide +kernel)
private theorem row18383 : Covered 18383 18384 :=
  one (certified_pair (j:=18383) (d:=135) p5407837307 p5407837577 (by decide +kernel))
private theorem p4312939 : Nat.Prime 4312939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p3541 .nil))))) (by decide +kernel)
private theorem p5408425507 : Nat.Prime 5408425507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (4312939, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p4312939 .nil))))) (by decide +kernel)
private theorem p2682751 : Nat.Prime 2682751 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 3), (7, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p73 .nil))))) (by decide +kernel)
private theorem p5408426017 : Nat.Prime 5408426017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (7, 1), (2682751, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2682751 .nil)))) (by decide +kernel)
private theorem row18384 : Covered 18384 18385 :=
  one (certified_pair (j:=18384) (d:=255) p5408425507 p5408426017 (by decide +kernel))
private theorem p5409013451 : Nat.Prime 5409013451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (137, 1), (233, 1), (3389, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p233 (.cons p3389 .nil))))) (by decide +kernel)
private theorem p3079 : Nat.Prime 3079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p19963 : Nat.Prime 19963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p5409014777 : Nat.Prime 5409014777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (3079, 1), (19963, 1)]) (.cons p2 (.cons p11 (.cons p3079 (.cons p19963 .nil)))) (by decide +kernel)
private theorem row18385 : Covered 18385 18386 :=
  one (certified_pair (j:=18385) (d:=663) p5409013451 p5409014777 (by decide +kernel))
private theorem p51383 : Nat.Prime 51383 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (1117, 1)]) (.cons p2 (.cons p23 (.cons p1117 .nil))) (by decide +kernel)
private theorem p96600041 : Nat.Prime 96600041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (47, 1), (51383, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p51383 .nil)))) (by decide +kernel)
private theorem p193200083 : Nat.Prime 193200083 :=
  certified_prime (a:=2) (f:=[(2, 1), (96600041, 1)]) (.cons p2 (.cons p96600041 .nil)) (by decide +kernel)
private theorem p2704801163 : Nat.Prime 2704801163 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (193200083, 1)]) (.cons p2 (.cons p7 (.cons p193200083 .nil))) (by decide +kernel)
private theorem p5409602327 : Nat.Prime 5409602327 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2704801163, 1)]) (.cons p2 (.cons p2704801163 .nil)) (by decide +kernel)
private theorem p2556523 : Nat.Prime 2556523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (43, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p367 .nil)))) (by decide +kernel)
private theorem p5409602669 : Nat.Prime 5409602669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 2), (2556523, 1)]) (.cons p2 (.cons p23 (.cons p2556523 .nil))) (by decide +kernel)
private theorem row18386 : Covered 18386 18387 :=
  one (certified_pair (j:=18386) (d:=171) p5409602327 p5409602669 (by decide +kernel))
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p20107 : Nat.Prime 20107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1117, 1)]) (.cons p2 (.cons p3 (.cons p1117 .nil))) (by decide +kernel)
private theorem p5410190491 : Nat.Prime 5410190491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (8969, 1), (20107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8969 (.cons p20107 .nil))))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p5410191337 : Nat.Prime 5410191337 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (1663, 1), (12323, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1663 (.cons p12323 .nil))))) (by decide +kernel)
private theorem row18387 : Covered 18387 18388 :=
  one (certified_pair (j:=18387) (d:=423) p5410190491 p5410191337 (by decide +kernel))
private theorem p10427 : Nat.Prime 10427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (401, 1)]) (.cons p2 (.cons p13 (.cons p401 .nil))) (by decide +kernel)
private theorem p12973 : Nat.Prime 12973 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p270538943 : Nat.Prime 270538943 :=
  certified_prime (a:=5) (f:=[(2, 1), (10427, 1), (12973, 1)]) (.cons p2 (.cons p10427 (.cons p12973 .nil))) (by decide +kernel)
private theorem p5410778861 : Nat.Prime 5410778861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (270538943, 1)]) (.cons p2 (.cons p5 (.cons p270538943 .nil))) (by decide +kernel)
private theorem p861589 : Nat.Prime 861589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (13, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p263 .nil))))) (by decide +kernel)
private theorem p8615891 : Nat.Prime 8615891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (861589, 1)]) (.cons p2 (.cons p5 (.cons p861589 .nil))) (by decide +kernel)
private theorem p17231783 : Nat.Prime 17231783 :=
  certified_prime (a:=5) (f:=[(2, 1), (8615891, 1)]) (.cons p2 (.cons p8615891 .nil)) (by decide +kernel)
private theorem p5410779863 : Nat.Prime 5410779863 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (157, 1), (17231783, 1)]) (.cons p2 (.cons p157 (.cons p17231783 .nil))) (by decide +kernel)
private theorem row18388 : Covered 18388 18389 :=
  one (certified_pair (j:=18388) (d:=501) p5410778861 p5410779863 (by decide +kernel))
private theorem p837673 : Nat.Prime 837673 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (19, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p167 .nil))))) (by decide +kernel)
private theorem p5411367581 : Nat.Prime 5411367581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (19, 1), (837673, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p837673 .nil))))) (by decide +kernel)
private theorem p5411368103 : Nat.Prime 5411368103 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (101, 1), (227, 1), (733, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p101 (.cons p227 (.cons p733 .nil)))))) (by decide +kernel)
private theorem row18389 : Covered 18389 18390 :=
  one (certified_pair (j:=18389) (d:=261) p5411367581 p5411368103 (by decide +kernel))
private theorem p5411956351 : Nat.Prime 5411956351 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (23, 1), (43, 1), (191, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p43 (.cons p191 .nil)))))) (by decide +kernel)
private theorem p5411956357 : Nat.Prime 5411956357 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 4), (61, 2), (67, 2)]) (.cons p2 (.cons p3 (.cons p61 (.cons p67 .nil)))) (by decide +kernel)
private theorem row18390 : Covered 18390 18391 :=
  one (certified_pair (j:=18390) (d:=3) p5411956351 p5411956357 (by decide +kernel))
private theorem p1614721 : Nat.Prime 1614721 :=
  certified_prime (a:=14) (f:=[(2, 7), (3, 1), (5, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5412544793 : Nat.Prime 5412544793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (419, 1), (1614721, 1)]) (.cons p2 (.cons p419 (.cons p1614721 .nil))) (by decide +kernel)
private theorem p86573 : Nat.Prime 86573 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (941, 1)]) (.cons p2 (.cons p23 (.cons p941 .nil))) (by decide +kernel)
private theorem p5194381 : Nat.Prime 5194381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (86573, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p86573 .nil)))) (by decide +kernel)
private theorem p5412545003 : Nat.Prime 5412545003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (521, 1), (5194381, 1)]) (.cons p2 (.cons p521 (.cons p5194381 .nil))) (by decide +kernel)
private theorem row18391 : Covered 18391 18392 :=
  one (certified_pair (j:=18391) (d:=105) p5412544793 p5412545003 (by decide +kernel))
private theorem p5413133447 : Nat.Prime 5413133447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (127, 1), (277, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p127 (.cons p277 (.cons p379 .nil)))))) (by decide +kernel)
private theorem p11161 : Nat.Prime 11161 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p111611 : Nat.Prime 111611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11161, 1)]) (.cons p2 (.cons p5 (.cons p11161 .nil))) (by decide +kernel)
private theorem p5413133501 : Nat.Prime 5413133501 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 3), (97, 1), (111611, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p111611 .nil)))) (by decide +kernel)
private theorem row18392 : Covered 18392 18393 :=
  one (certified_pair (j:=18392) (d:=27) p5413133447 p5413133501 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p5783891 : Nat.Prime 5783891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (53, 1), (1559, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p53 (.cons p1559 .nil))))) (by decide +kernel)
private theorem p5413721977 : Nat.Prime 5413721977 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (5783891, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5783891 .nil)))) (by decide +kernel)
private theorem p78487 : Nat.Prime 78487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p127 .nil)))) (by decide +kernel)
private theorem p1883689 : Nat.Prime 1883689 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (78487, 1)]) (.cons p2 (.cons p3 (.cons p78487 .nil))) (by decide +kernel)
private theorem p5413722187 : Nat.Prime 5413722187 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (479, 1), (1883689, 1)]) (.cons p2 (.cons p3 (.cons p479 (.cons p1883689 .nil)))) (by decide +kernel)
private theorem row18393 : Covered 18393 18394 :=
  one (certified_pair (j:=18393) (d:=105) p5413721977 p5413722187 (by decide +kernel))
private theorem p368521 : Nat.Prime 368521 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (37, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p83 .nil))))) (by decide +kernel)
private theorem p5414310533 : Nat.Prime 5414310533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3673, 1), (368521, 1)]) (.cons p2 (.cons p3673 (.cons p368521 .nil))) (by decide +kernel)
private theorem p84731 : Nat.Prime 84731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (37, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p229 .nil)))) (by decide +kernel)
private theorem p541431091 : Nat.Prime 541431091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (71, 1), (84731, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p84731 .nil))))) (by decide +kernel)
private theorem p5414310911 : Nat.Prime 5414310911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (541431091, 1)]) (.cons p2 (.cons p5 (.cons p541431091 .nil))) (by decide +kernel)
private theorem row18394 : Covered 18394 18395 :=
  one (certified_pair (j:=18394) (d:=189) p5414310533 p5414310911 (by decide +kernel))
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p255709 : Nat.Prime 255709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (7103, 1)]) (.cons p2 (.cons p3 (.cons p7103 .nil))) (by decide +kernel)
private theorem p1022837 : Nat.Prime 1022837 :=
  certified_prime (a:=2) (f:=[(2, 2), (255709, 1)]) (.cons p2 (.cons p255709 .nil)) (by decide +kernel)
private theorem p5414899079 : Nat.Prime 5414899079 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2647, 1), (1022837, 1)]) (.cons p2 (.cons p2647 (.cons p1022837 .nil))) (by decide +kernel)
private theorem p9109 : Nat.Prime 9109 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p1353724927 : Nat.Prime 1353724927 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (31, 1), (47, 1), (9109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p47 (.cons p9109 .nil)))))) (by decide +kernel)
private theorem p5414899709 : Nat.Prime 5414899709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1353724927, 1)]) (.cons p2 (.cons p1353724927 .nil)) (by decide +kernel)
private theorem row18395 : Covered 18395 18396 :=
  one (certified_pair (j:=18395) (d:=315) p5414899079 p5414899709 (by decide +kernel))
private theorem p6133 : Nat.Prime 6133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p451290673 : Nat.Prime 451290673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (73, 1), (6133, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 (.cons p6133 .nil))))) (by decide +kernel)
private theorem p5415488077 : Nat.Prime 5415488077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (451290673, 1)]) (.cons p2 (.cons p3 (.cons p451290673 .nil))) (by decide +kernel)
private theorem p96337 : Nat.Prime 96337 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p5415488119 : Nat.Prime 5415488119 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (347, 1), (96337, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p96337 .nil)))) (by decide +kernel)
private theorem row18396 : Covered 18396 18397 :=
  one (certified_pair (j:=18396) (d:=21) p5415488077 p5415488119 (by decide +kernel))
private theorem p9283 : Nat.Prime 9283 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p3063391 : Nat.Prime 3063391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (9283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p9283 .nil))))) (by decide +kernel)
private theorem p5416075289 : Nat.Prime 5416075289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (17, 1), (3063391, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p3063391 .nil)))) (by decide +kernel)
private theorem p600053 : Nat.Prime 600053 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (2239, 1)]) (.cons p2 (.cons p67 (.cons p2239 .nil))) (by decide +kernel)
private theorem p5416078379 : Nat.Prime 5416078379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4513, 1), (600053, 1)]) (.cons p2 (.cons p4513 (.cons p600053 .nil))) (by decide +kernel)
private theorem row18397 : Covered 18397 18398 :=
  one (certified_pair (j:=18397) (d:=1545) p5416075289 p5416078379 (by decide +kernel))
private theorem p23143 : Nat.Prime 23143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p29 .nil))))) (by decide +kernel)
private theorem p5416665437 : Nat.Prime 5416665437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (643, 1), (23143, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p643 (.cons p23143 .nil))))) (by decide +kernel)
private theorem p520633 : Nat.Prime 520633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p159313699 : Nat.Prime 159313699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (520633, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p520633 .nil)))) (by decide +kernel)
private theorem p5416665767 : Nat.Prime 5416665767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (159313699, 1)]) (.cons p2 (.cons p17 (.cons p159313699 .nil))) (by decide +kernel)
private theorem row18398 : Covered 18398 18399 :=
  one (certified_pair (j:=18398) (d:=165) p5416665437 p5416665767 (by decide +kernel))
private theorem p789227 : Nat.Prime 789227 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (2281, 1)]) (.cons p2 (.cons p173 (.cons p2281 .nil))) (by decide +kernel)
private theorem p34725989 : Nat.Prime 34725989 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (789227, 1)]) (.cons p2 (.cons p11 (.cons p789227 .nil))) (by decide +kernel)
private theorem p69451979 : Nat.Prime 69451979 :=
  certified_prime (a:=2) (f:=[(2, 1), (34725989, 1)]) (.cons p2 (.cons p34725989 .nil)) (by decide +kernel)
private theorem p5417254363 : Nat.Prime 5417254363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (69451979, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p69451979 .nil)))) (by decide +kernel)
private theorem p89041 : Nat.Prime 89041 :=
  certified_prime (a:=29) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p53 .nil))))) (by decide +kernel)
private theorem p5417254441 : Nat.Prime 5417254441 :=
  certified_prime_with_fuel (fuel:=33) (a:=29) (f:=[(2, 3), (3, 2), (5, 1), (13, 2), (89041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p89041 .nil))))) (by decide +kernel)
private theorem row18399 : Covered 18399 18400 :=
  one (certified_pair (j:=18399) (d:=39) p5417254363 p5417254441 (by decide +kernel))
private theorem p1558643 : Nat.Prime 1558643 :=
  certified_prime (a:=2) (f:=[(2, 1), (619, 1), (1259, 1)]) (.cons p2 (.cons p619 (.cons p1259 .nil))) (by decide +kernel)
private theorem p5417843069 : Nat.Prime 5417843069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (79, 1), (1558643, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p1558643 .nil)))) (by decide +kernel)
private theorem p42577 : Nat.Prime 42577 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p887 .nil))) (by decide +kernel)
private theorem p1021849 : Nat.Prime 1021849 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (42577, 1)]) (.cons p2 (.cons p3 (.cons p42577 .nil))) (by decide +kernel)
private theorem p5417843399 : Nat.Prime 5417843399 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (11, 1), (241, 1), (1021849, 1)]) (.cons p2 (.cons p11 (.cons p241 (.cons p1021849 .nil)))) (by decide +kernel)
private theorem row18400 : Covered 18400 18401 :=
  one (certified_pair (j:=18400) (d:=165) p5417843069 p5417843399 (by decide +kernel))
private theorem p5418430733 : Nat.Prime 5418430733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (1741, 1), (5441, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1741 (.cons p5441 .nil))))) (by decide +kernel)
private theorem p97021 : Nat.Prime 97021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p1164253 : Nat.Prime 1164253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (97021, 1)]) (.cons p2 (.cons p3 (.cons p97021 .nil))) (by decide +kernel)
private theorem p5418433463 : Nat.Prime 5418433463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (179, 1), (1164253, 1)]) (.cons p2 (.cons p13 (.cons p179 (.cons p1164253 .nil)))) (by decide +kernel)
private theorem row18401 : Covered 18401 18402 :=
  one (certified_pair (j:=18401) (d:=1365) p5418430733 p5418433463 (by decide +kernel))
private theorem p5419020349 : Nat.Prime 5419020349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (31, 1), (41, 1), (2417, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p41 (.cons p2417 .nil)))))) (by decide +kernel)
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p23417 : Nat.Prime 23417 :=
  certified_prime (a:=3) (f:=[(2, 3), (2927, 1)]) (.cons p2 (.cons p2927 .nil)) (by decide +kernel)
private theorem p1607 : Nat.Prime 1607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p11 (.cons p73 .nil))) (by decide +kernel)
private theorem p38569 : Nat.Prime 38569 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (1607, 1)]) (.cons p2 (.cons p3 (.cons p1607 .nil))) (by decide +kernel)
private theorem p5419021639 : Nat.Prime 5419021639 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (23417, 1), (38569, 1)]) (.cons p2 (.cons p3 (.cons p23417 (.cons p38569 .nil)))) (by decide +kernel)
private theorem row18402 : Covered 18402 18403 :=
  one (certified_pair (j:=18402) (d:=645) p5419020349 p5419021639 (by decide +kernel))
private theorem p351011 : Nat.Prime 351011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (3191, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3191 .nil)))) (by decide +kernel)
private theorem p5419609841 : Nat.Prime 5419609841 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (193, 1), (351011, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p351011 .nil)))) (by decide +kernel)
private theorem p73237973 : Nat.Prime 73237973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1), (109, 1), (241, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p109 (.cons p241 .nil))))) (by decide +kernel)
private theorem p5419610003 : Nat.Prime 5419610003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (73237973, 1)]) (.cons p2 (.cons p37 (.cons p73237973 .nil))) (by decide +kernel)
private theorem row18403 : Covered 18403 18404 :=
  one (certified_pair (j:=18403) (d:=81) p5419609841 p5419610003 (by decide +kernel))
private theorem p8089849 : Nat.Prime 8089849 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 3), (13, 1), (43, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 (.cons p67 .nil))))) (by decide +kernel)
private theorem p5420198831 : Nat.Prime 5420198831 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (67, 1), (8089849, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p8089849 .nil)))) (by decide +kernel)
private theorem p5420198933 : Nat.Prime 5420198933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (241, 1), (541, 1), (547, 1)]) (.cons p2 (.cons p19 (.cons p241 (.cons p541 (.cons p547 .nil))))) (by decide +kernel)
private theorem row18404 : Covered 18404 18405 :=
  one (certified_pair (j:=18404) (d:=51) p5420198831 p5420198933 (by decide +kernel))
private theorem p9619 : Nat.Prime 9619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p5420787451 : Nat.Prime 5420787451 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (17, 2), (9619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p9619 .nil)))))) (by decide +kernel)
private theorem p43781 : Nat.Prime 43781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p199 .nil)))) (by decide +kernel)
private theorem p5420788297 : Nat.Prime 5420788297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (67, 1), (43781, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p67 (.cons p43781 .nil)))))) (by decide +kernel)
private theorem row18405 : Covered 18405 18406 :=
  one (certified_pair (j:=18405) (d:=423) p5420787451 p5420788297 (by decide +kernel))
private theorem p588257 : Nat.Prime 588257 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (593, 1)]) (.cons p2 (.cons p31 (.cons p593 .nil))) (by decide +kernel)
private theorem p169418017 : Nat.Prime 169418017 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (588257, 1)]) (.cons p2 (.cons p3 (.cons p588257 .nil))) (by decide +kernel)
private theorem p2710688273 : Nat.Prime 2710688273 :=
  certified_prime (a:=3) (f:=[(2, 4), (169418017, 1)]) (.cons p2 (.cons p169418017 .nil)) (by decide +kernel)
private theorem p5421376547 : Nat.Prime 5421376547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2710688273, 1)]) (.cons p2 (.cons p2710688273 .nil)) (by decide +kernel)
private theorem p11299 : Nat.Prime 11299 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p203383 : Nat.Prime 203383 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11299, 1)]) (.cons p2 (.cons p3 (.cons p11299 .nil))) (by decide +kernel)
private theorem p5421377249 : Nat.Prime 5421377249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 2), (17, 1), (203383, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p203383 .nil)))) (by decide +kernel)
private theorem row18406 : Covered 18406 18407 :=
  one (certified_pair (j:=18406) (d:=351) p5421376547 p5421377249 (by decide +kernel))
private theorem p291253 : Nat.Prime 291253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (1867, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1867 .nil)))) (by decide +kernel)
private theorem p5421965849 : Nat.Prime 5421965849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (179, 1), (291253, 1)]) (.cons p2 (.cons p13 (.cons p179 (.cons p291253 .nil)))) (by decide +kernel)
private theorem p125683 : Nat.Prime 125683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (20947, 1)]) (.cons p2 (.cons p3 (.cons p20947 .nil))) (by decide +kernel)
private theorem p3770491 : Nat.Prime 3770491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (125683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p125683 .nil)))) (by decide +kernel)
private theorem p5421966059 : Nat.Prime 5421966059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (719, 1), (3770491, 1)]) (.cons p2 (.cons p719 (.cons p3770491 .nil))) (by decide +kernel)
private theorem row18407 : Covered 18407 18408 :=
  one (certified_pair (j:=18407) (d:=105) p5421965849 p5421966059 (by decide +kernel))
private theorem p42293 : Nat.Prime 42293 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (109, 1)]) (.cons p2 (.cons p97 (.cons p109 .nil))) (by decide +kernel)
private theorem p5422554703 : Nat.Prime 5422554703 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (419, 1), (42293, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p419 (.cons p42293 .nil))))) (by decide +kernel)
private theorem p8215993 : Nat.Prime 8215993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (31, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p409 .nil)))) (by decide +kernel)
private theorem p5422555381 : Nat.Prime 5422555381 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (8215993, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p8215993 .nil))))) (by decide +kernel)
private theorem row18408 : Covered 18408 18409 :=
  one (certified_pair (j:=18408) (d:=339) p5422554703 p5422555381 (by decide +kernel))
private theorem p22596433 : Nat.Prime 22596433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (409, 1), (1151, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p542314393 : Nat.Prime 542314393 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (22596433, 1)]) (.cons p2 (.cons p3 (.cons p22596433 .nil))) (by decide +kernel)
private theorem p5423143931 : Nat.Prime 5423143931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (542314393, 1)]) (.cons p2 (.cons p5 (.cons p542314393 .nil))) (by decide +kernel)
private theorem p551581 : Nat.Prime 551581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p317 .nil))))) (by decide +kernel)
private theorem p5423144393 : Nat.Prime 5423144393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1229, 1), (551581, 1)]) (.cons p2 (.cons p1229 (.cons p551581 .nil))) (by decide +kernel)
private theorem row18409 : Covered 18409 18410 :=
  one (certified_pair (j:=18409) (d:=231) p5423143931 p5423144393 (by decide +kernel))
private theorem p15671 : Nat.Prime 15671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (1567, 1)]) (.cons p2 (.cons p5 (.cons p1567 .nil))) (by decide +kernel)
private theorem p5423733101 : Nat.Prime 5423733101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (3461, 1), (15671, 1)]) (.cons p2 (.cons p5 (.cons p3461 (.cons p15671 .nil)))) (by decide +kernel)
private theorem p23027 : Nat.Prime 23027 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (397, 1)]) (.cons p2 (.cons p29 (.cons p397 .nil))) (by decide +kernel)
private theorem p5423733527 : Nat.Prime 5423733527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (31, 1), (131, 1), (23027, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p131 (.cons p23027 .nil))))) (by decide +kernel)
private theorem row18410 : Covered 18410 18411 :=
  one (certified_pair (j:=18410) (d:=213) p5423733101 p5423733527 (by decide +kernel))
private theorem p127331 : Nat.Prime 127331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p107 .nil))))) (by decide +kernel)
private theorem p254663 : Nat.Prime 254663 :=
  certified_prime (a:=5) (f:=[(2, 1), (127331, 1)]) (.cons p2 (.cons p127331 .nil)) (by decide +kernel)
private theorem p12733151 : Nat.Prime 12733151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (254663, 1)]) (.cons p2 (.cons p5 (.cons p254663 .nil))) (by decide +kernel)
private theorem p5424322327 : Nat.Prime 5424322327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (71, 1), (12733151, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p12733151 .nil)))) (by decide +kernel)
private theorem p7507 : Nat.Prime 7507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p1156079 : Nat.Prime 1156079 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (7507, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p7507 .nil)))) (by decide +kernel)
private theorem p5424322669 : Nat.Prime 5424322669 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (17, 1), (23, 1), (1156079, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p1156079 .nil))))) (by decide +kernel)
private theorem row18411 : Covered 18411 18412 :=
  one (certified_pair (j:=18411) (d:=171) p5424322327 p5424322669 (by decide +kernel))
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p24499 : Nat.Prime 24499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1361, 1)]) (.cons p2 (.cons p3 (.cons p1361 .nil))) (by decide +kernel)
private theorem p5424911567 : Nat.Prime 5424911567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (2089, 1), (24499, 1)]) (.cons p2 (.cons p53 (.cons p2089 (.cons p24499 .nil)))) (by decide +kernel)
private theorem p97151 : Nat.Prime 97151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (29, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p67 .nil)))) (by decide +kernel)
private theorem p271245593 : Nat.Prime 271245593 :=
  certified_prime (a:=3) (f:=[(2, 3), (349, 1), (97151, 1)]) (.cons p2 (.cons p349 (.cons p97151 .nil))) (by decide +kernel)
private theorem p5424911861 : Nat.Prime 5424911861 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (271245593, 1)]) (.cons p2 (.cons p5 (.cons p271245593 .nil))) (by decide +kernel)
private theorem row18412 : Covered 18412 18413 :=
  one (certified_pair (j:=18412) (d:=147) p5424911567 p5424911861 (by decide +kernel))
private theorem p24121 : Nat.Prime 24121 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p434179 : Nat.Prime 434179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (24121, 1)]) (.cons p2 (.cons p3 (.cons p24121 .nil))) (by decide +kernel)
private theorem p61653419 : Nat.Prime 61653419 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (434179, 1)]) (.cons p2 (.cons p71 (.cons p434179 .nil))) (by decide +kernel)
private theorem p123306839 : Nat.Prime 123306839 :=
  certified_prime (a:=13) (f:=[(2, 1), (61653419, 1)]) (.cons p2 (.cons p61653419 .nil)) (by decide +kernel)
private theorem p5425500917 : Nat.Prime 5425500917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (123306839, 1)]) (.cons p2 (.cons p11 (.cons p123306839 .nil))) (by decide +kernel)
private theorem p44711 : Nat.Prime 44711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p263 .nil)))) (by decide +kernel)
private theorem p5425501007 : Nat.Prime 5425501007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (43, 1), (83, 1), (44711, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p83 (.cons p44711 .nil))))) (by decide +kernel)
private theorem row18413 : Covered 18413 18414 :=
  one (certified_pair (j:=18413) (d:=45) p5425500917 p5425501007 (by decide +kernel))
private theorem p41161 : Nat.Prime 41161 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p5426089987 : Nat.Prime 5426089987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (173, 1), (41161, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p173 (.cons p41161 .nil))))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p5426090497 : Nat.Prime 5426090497 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 9), (3, 2), (421, 1), (2797, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p2797 .nil)))) (by decide +kernel)
private theorem row18414 : Covered 18414 18415 :=
  one (certified_pair (j:=18414) (d:=255) p5426089987 p5426090497 (by decide +kernel))
private theorem p53161 : Nat.Prime 53161 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p443 .nil)))) (by decide +kernel)
private theorem p2126441 : Nat.Prime 2126441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (53161, 1)]) (.cons p2 (.cons p5 (.cons p53161 .nil))) (by decide +kernel)
private theorem p4252883 : Nat.Prime 4252883 :=
  certified_prime (a:=2) (f:=[(2, 1), (2126441, 1)]) (.cons p2 (.cons p2126441 .nil)) (by decide +kernel)
private theorem p8505767 : Nat.Prime 8505767 :=
  certified_prime (a:=5) (f:=[(2, 1), (4252883, 1)]) (.cons p2 (.cons p4252883 .nil)) (by decide +kernel)
private theorem p5426679347 : Nat.Prime 5426679347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (8505767, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p8505767 .nil)))) (by decide +kernel)
private theorem p446273 : Nat.Prime 446273 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1), (367, 1)]) (.cons p2 (.cons p19 (.cons p367 .nil))) (by decide +kernel)
private theorem p67833497 : Nat.Prime 67833497 :=
  certified_prime (a:=5) (f:=[(2, 3), (19, 1), (446273, 1)]) (.cons p2 (.cons p19 (.cons p446273 .nil))) (by decide +kernel)
private theorem p5426679761 : Nat.Prime 5426679761 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (67833497, 1)]) (.cons p2 (.cons p5 (.cons p67833497 .nil))) (by decide +kernel)
private theorem row18415 : Covered 18415 18416 :=
  one (certified_pair (j:=18415) (d:=207) p5426679347 p5426679761 (by decide +kernel))
private theorem p5427268463 : Nat.Prime 5427268463 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (23, 1), (173, 1), (521, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p23 (.cons p173 (.cons p521 .nil))))))) (by decide +kernel)
private theorem p32561 : Nat.Prime 32561 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2930491 : Nat.Prime 2930491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (32561, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32561 .nil)))) (by decide +kernel)
private theorem p5427269333 : Nat.Prime 5427269333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (463, 1), (2930491, 1)]) (.cons p2 (.cons p463 (.cons p2930491 .nil))) (by decide +kernel)
private theorem row18416 : Covered 18416 18417 :=
  one (certified_pair (j:=18416) (d:=435) p5427268463 p5427269333 (by decide +kernel))
private theorem p5384779 : Nat.Prime 5384779 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (29, 1), (4421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p4421 .nil))))) (by decide +kernel)
private theorem p64617349 : Nat.Prime 64617349 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5384779, 1)]) (.cons p2 (.cons p3 (.cons p5384779 .nil))) (by decide +kernel)
private theorem p5427857317 : Nat.Prime 5427857317 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 2), (3, 1), (7, 1), (64617349, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p64617349 .nil)))) (by decide +kernel)
private theorem p83071 : Nat.Prime 83071 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p71 .nil))))) (by decide +kernel)
private theorem p60309547 : Nat.Prime 60309547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (83071, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83071 .nil)))) (by decide +kernel)
private theorem p5427859231 : Nat.Prime 5427859231 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (60309547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p60309547 .nil)))) (by decide +kernel)
private theorem row18417 : Covered 18417 18418 :=
  one (certified_pair (j:=18417) (d:=957) p5427857317 p5427859231 (by decide +kernel))
private theorem p442777 : Nat.Prime 442777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (19, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p971 .nil)))) (by decide +kernel)
private theorem p4427771 : Nat.Prime 4427771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (442777, 1)]) (.cons p2 (.cons p5 (.cons p442777 .nil))) (by decide +kernel)
private theorem p5428447247 : Nat.Prime 5428447247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (613, 1), (4427771, 1)]) (.cons p2 (.cons p613 (.cons p4427771 .nil))) (by decide +kernel)
private theorem p20887 : Nat.Prime 20887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 2)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p14913319 : Nat.Prime 14913319 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (20887, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p20887 .nil))))) (by decide +kernel)
private theorem p5428448117 : Nat.Prime 5428448117 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (14913319, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p14913319 .nil)))) (by decide +kernel)
private theorem row18418 : Covered 18418 18419 :=
  one (certified_pair (j:=18418) (d:=435) p5428447247 p5428448117 (by decide +kernel))
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p452269 : Nat.Prime 452269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p739 .nil)))) (by decide +kernel)
private theorem p5429037077 : Nat.Prime 5429037077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3001, 1), (452269, 1)]) (.cons p2 (.cons p3001 (.cons p452269 .nil))) (by decide +kernel)
private theorem p5429037167 : Nat.Prime 5429037167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (499, 1), (571, 1), (1361, 1)]) (.cons p2 (.cons p7 (.cons p499 (.cons p571 (.cons p1361 .nil))))) (by decide +kernel)
private theorem row18419 : Covered 18419 18420 :=
  one (certified_pair (j:=18419) (d:=45) p5429037077 p5429037167 (by decide +kernel))
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p44587 : Nat.Prime 44587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (2477, 1)]) (.cons p2 (.cons p3 (.cons p2477 .nil))) (by decide +kernel)
private theorem p904937753 : Nat.Prime 904937753 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (59, 1), (44587, 1)]) (.cons p2 (.cons p43 (.cons p59 (.cons p44587 .nil)))) (by decide +kernel)
private theorem p5429626519 : Nat.Prime 5429626519 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (904937753, 1)]) (.cons p2 (.cons p3 (.cons p904937753 .nil))) (by decide +kernel)
private theorem p14713 : Nat.Prime 14713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p613 .nil))) (by decide +kernel)
private theorem p5429626669 : Nat.Prime 5429626669 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (17, 1), (67, 1), (14713, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 (.cons p14713 .nil))))) (by decide +kernel)
private theorem row18420 : Covered 18420 18421 :=
  one (certified_pair (j:=18420) (d:=75) p5429626519 p5429626669 (by decide +kernel))
private theorem p19207 : Nat.Prime 19207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p97 .nil)))) (by decide +kernel)
private theorem p460969 : Nat.Prime 460969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (19207, 1)]) (.cons p2 (.cons p3 (.cons p19207 .nil))) (by decide +kernel)
private theorem p142900391 : Nat.Prime 142900391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (460969, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p460969 .nil)))) (by decide +kernel)
private theorem p5430214859 : Nat.Prime 5430214859 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (19, 1), (142900391, 1)]) (.cons p2 (.cons p19 (.cons p142900391 .nil))) (by decide +kernel)
private theorem p7369 : Nat.Prime 7369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p176857 : Nat.Prime 176857 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7369, 1)]) (.cons p2 (.cons p3 (.cons p7369 .nil))) (by decide +kernel)
private theorem p678777167 : Nat.Prime 678777167 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (101, 1), (176857, 1)]) (.cons p2 (.cons p19 (.cons p101 (.cons p176857 .nil)))) (by decide +kernel)
private theorem p5430217337 : Nat.Prime 5430217337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (678777167, 1)]) (.cons p2 (.cons p678777167 .nil)) (by decide +kernel)
private theorem row18421 : Covered 18421 18422 :=
  one (certified_pair (j:=18421) (d:=1239) p5430214859 p5430217337 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p15085571 : Nat.Prime 15085571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (457, 1), (3301, 1)]) (.cons p2 (.cons p5 (.cons p457 (.cons p3301 .nil)))) (by decide +kernel)
private theorem p543080557 : Nat.Prime 543080557 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (15085571, 1)]) (.cons p2 (.cons p3 (.cons p15085571 .nil))) (by decide +kernel)
private theorem p5430805571 : Nat.Prime 5430805571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (543080557, 1)]) (.cons p2 (.cons p5 (.cons p543080557 .nil))) (by decide +kernel)
private theorem p5430805697 : Nat.Prime 5430805697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (53, 1), (421, 1), (3803, 1)]) (.cons p2 (.cons p53 (.cons p421 (.cons p3803 .nil)))) (by decide +kernel)
private theorem row18422 : Covered 18422 18423 :=
  one (certified_pair (j:=18422) (d:=63) p5430805571 p5430805697 (by decide +kernel))
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p429631 : Nat.Prime 429631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (14321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p14321 .nil)))) (by decide +kernel)
private theorem p5431395103 : Nat.Prime 5431395103 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (43, 1), (429631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p429631 .nil))))) (by decide +kernel)
private theorem p5431395301 : Nat.Prime 5431395301 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 2), (31, 1), (337, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p337 (.cons p1733 .nil)))))) (by decide +kernel)
private theorem row18423 : Covered 18423 18424 :=
  one (certified_pair (j:=18423) (d:=99) p5431395103 p5431395301 (by decide +kernel))
private theorem p7177 : Nat.Prime 7177 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p208922471 : Nat.Prime 208922471 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (41, 1), (71, 1), (7177, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p71 (.cons p7177 .nil))))) (by decide +kernel)
private theorem p5431984247 : Nat.Prime 5431984247 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (208922471, 1)]) (.cons p2 (.cons p13 (.cons p208922471 .nil))) (by decide +kernel)
private theorem p55763 : Nat.Prime 55763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (569, 1)]) (.cons p2 (.cons p7 (.cons p569 .nil))) (by decide +kernel)
private theorem p5431985357 : Nat.Prime 5431985357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 3), (71, 1), (55763, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p55763 .nil)))) (by decide +kernel)
private theorem row18424 : Covered 18424 18425 :=
  one (certified_pair (j:=18424) (d:=555) p5431984247 p5431985357 (by decide +kernel))
private theorem p21220993 : Nat.Prime 21220993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (13, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p109 .nil)))) (by decide +kernel)
private theorem p5432574209 : Nat.Prime 5432574209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (21220993, 1)]) (.cons p2 (.cons p21220993 .nil)) (by decide +kernel)
private theorem p3119 : Nat.Prime 3119 :=
  certified_prime (a:=7) (f:=[(2, 1), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p20423213 : Nat.Prime 20423213 :=
  certified_prime (a:=2) (f:=[(2, 2), (1637, 1), (3119, 1)]) (.cons p2 (.cons p1637 (.cons p3119 .nil))) (by decide +kernel)
private theorem p5432574659 : Nat.Prime 5432574659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (20423213, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p20423213 .nil)))) (by decide +kernel)
private theorem row18425 : Covered 18425 18426 :=
  one (certified_pair (j:=18425) (d:=225) p5432574209 p5432574659 (by decide +kernel))
private theorem p44129 : Nat.Prime 44129 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (197, 1)]) (.cons p2 (.cons p7 (.cons p197 .nil))) (by decide +kernel)
private theorem p10061413 : Nat.Prime 10061413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (44129, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p44129 .nil)))) (by decide +kernel)
private theorem p905527171 : Nat.Prime 905527171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (10061413, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10061413 .nil)))) (by decide +kernel)
private theorem p5433163027 : Nat.Prime 5433163027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (905527171, 1)]) (.cons p2 (.cons p3 (.cons p905527171 .nil))) (by decide +kernel)
private theorem p1038449 : Nat.Prime 1038449 :=
  certified_prime (a:=3) (f:=[(2, 4), (41, 1), (1583, 1)]) (.cons p2 (.cons p41 (.cons p1583 .nil))) (by decide +kernel)
private theorem p5433165169 : Nat.Prime 5433165169 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 4), (3, 1), (109, 1), (1038449, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1038449 .nil)))) (by decide +kernel)
private theorem row18426 : Covered 18426 18427 :=
  one (certified_pair (j:=18426) (d:=1071) p5433163027 p5433165169 (by decide +kernel))
private theorem p6453389 : Nat.Prime 6453389 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (84913, 1)]) (.cons p2 (.cons p19 (.cons p84913 .nil))) (by decide +kernel)
private theorem p5433753539 : Nat.Prime 5433753539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (421, 1), (6453389, 1)]) (.cons p2 (.cons p421 (.cons p6453389 .nil))) (by decide +kernel)
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p5433754049 : Nat.Prime 5433754049 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (23, 1), (653, 1), (5653, 1)]) (.cons p2 (.cons p23 (.cons p653 (.cons p5653 .nil)))) (by decide +kernel)
private theorem row18427 : Covered 18427 18428 :=
  one (certified_pair (j:=18427) (d:=255) p5433753539 p5433754049 (by decide +kernel))
private theorem p92863 : Nat.Prime 92863 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p67 .nil))))) (by decide +kernel)
private theorem p2717171381 : Nat.Prime 2717171381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (19, 1), (92863, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p19 (.cons p92863 .nil)))))) (by decide +kernel)
private theorem p5434342763 : Nat.Prime 5434342763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2717171381, 1)]) (.cons p2 (.cons p2717171381 .nil)) (by decide +kernel)
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5434344281 : Nat.Prime 5434344281 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (2551, 1), (2803, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2551 (.cons p2803 .nil))))) (by decide +kernel)
private theorem row18428 : Covered 18428 18429 :=
  one (certified_pair (j:=18428) (d:=759) p5434342763 p5434344281 (by decide +kernel))
private theorem p38201 : Nat.Prime 38201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p23226209 : Nat.Prime 23226209 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (38201, 1)]) (.cons p2 (.cons p19 (.cons p38201 .nil))) (by decide +kernel)
private theorem p5434932907 : Nat.Prime 5434932907 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (23226209, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23226209 .nil)))) (by decide +kernel)
private theorem p191749 : Nat.Prime 191749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1), (29, 2)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p5434933657 : Nat.Prime 5434933657 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (1181, 1), (191749, 1)]) (.cons p2 (.cons p3 (.cons p1181 (.cons p191749 .nil)))) (by decide +kernel)
private theorem row18429 : Covered 18429 18430 :=
  one (certified_pair (j:=18429) (d:=375) p5434932907 p5434933657 (by decide +kernel))
private theorem p34457 : Nat.Prime 34457 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (73, 1)]) (.cons p2 (.cons p59 (.cons p73 .nil))) (by decide +kernel)
private theorem p5435522837 : Nat.Prime 5435522837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (113, 1), (349, 1), (34457, 1)]) (.cons p2 (.cons p113 (.cons p349 (.cons p34457 .nil)))) (by decide +kernel)
private theorem p148471 : Nat.Prime 148471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 .nil))))) (by decide +kernel)
private theorem p5435523311 : Nat.Prime 5435523311 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (523, 1), (148471, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p523 (.cons p148471 .nil))))) (by decide +kernel)
private theorem row18430 : Covered 18430 18431 :=
  one (certified_pair (j:=18430) (d:=237) p5435522837 p5435523311 (by decide +kernel))
private theorem p2453119 : Nat.Prime 2453119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (8699, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p8699 .nil)))) (by decide +kernel)
private theorem p9812477 : Nat.Prime 9812477 :=
  certified_prime (a:=2) (f:=[(2, 2), (2453119, 1)]) (.cons p2 (.cons p2453119 .nil)) (by decide +kernel)
private theorem p5436112259 : Nat.Prime 5436112259 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (277, 1), (9812477, 1)]) (.cons p2 (.cons p277 (.cons p9812477 .nil))) (by decide +kernel)
private theorem p7481 : Nat.Prime 7481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5436113537 : Nat.Prime 5436113537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 7), (7, 1), (811, 1), (7481, 1)]) (.cons p2 (.cons p7 (.cons p811 (.cons p7481 .nil)))) (by decide +kernel)
private theorem row18431 : Covered 18431 18432 :=
  one (certified_pair (j:=18431) (d:=639) p5436112259 p5436113537 (by decide +kernel))

theorem block17920 : Covered 17920 18432 :=
  (join (join (join (join (join (join (join (join (join row17920 row17921) (join row17922 row17923)) (join (join row17924 row17925) (join row17926 row17927))) (join (join (join row17928 row17929) (join row17930 row17931)) (join (join row17932 row17933) (join row17934 row17935)))) (join (join (join (join row17936 row17937) (join row17938 row17939)) (join (join row17940 row17941) (join row17942 row17943))) (join (join (join row17944 row17945) (join row17946 row17947)) (join (join row17948 row17949) (join row17950 row17951))))) (join (join (join (join (join row17952 row17953) (join row17954 row17955)) (join (join row17956 row17957) (join row17958 row17959))) (join (join (join row17960 row17961) (join row17962 row17963)) (join (join row17964 row17965) (join row17966 row17967)))) (join (join (join (join row17968 row17969) (join row17970 row17971)) (join (join row17972 row17973) (join row17974 row17975))) (join (join (join row17976 row17977) (join row17978 row17979)) (join (join row17980 row17981) (join row17982 row17983)))))) (join (join (join (join (join (join row17984 row17985) (join row17986 row17987)) (join (join row17988 row17989) (join row17990 row17991))) (join (join (join row17992 row17993) (join row17994 row17995)) (join (join row17996 row17997) (join row17998 row17999)))) (join (join (join (join row18000 row18001) (join row18002 row18003)) (join (join row18004 row18005) (join row18006 row18007))) (join (join (join row18008 row18009) (join row18010 row18011)) (join (join row18012 row18013) (join row18014 row18015))))) (join (join (join (join (join row18016 row18017) (join row18018 row18019)) (join (join row18020 row18021) (join row18022 row18023))) (join (join (join row18024 row18025) (join row18026 row18027)) (join (join row18028 row18029) (join row18030 row18031)))) (join (join (join (join row18032 row18033) (join row18034 row18035)) (join (join row18036 row18037) (join row18038 row18039))) (join (join (join row18040 row18041) (join row18042 row18043)) (join (join row18044 row18045) (join row18046 row18047))))))) (join (join (join (join (join (join (join row18048 row18049) (join row18050 row18051)) (join (join row18052 row18053) (join row18054 row18055))) (join (join (join row18056 row18057) (join row18058 row18059)) (join (join row18060 row18061) (join row18062 row18063)))) (join (join (join (join row18064 row18065) (join row18066 row18067)) (join (join row18068 row18069) (join row18070 row18071))) (join (join (join row18072 row18073) (join row18074 row18075)) (join (join row18076 row18077) (join row18078 row18079))))) (join (join (join (join (join row18080 row18081) (join row18082 row18083)) (join (join row18084 row18085) (join row18086 row18087))) (join (join (join row18088 row18089) (join row18090 row18091)) (join (join row18092 row18093) (join row18094 row18095)))) (join (join (join (join row18096 row18097) (join row18098 row18099)) (join (join row18100 row18101) (join row18102 row18103))) (join (join (join row18104 row18105) (join row18106 row18107)) (join (join row18108 row18109) (join row18110 row18111)))))) (join (join (join (join (join (join row18112 row18113) (join row18114 row18115)) (join (join row18116 row18117) (join row18118 row18119))) (join (join (join row18120 row18121) (join row18122 row18123)) (join (join row18124 row18125) (join row18126 row18127)))) (join (join (join (join row18128 row18129) (join row18130 row18131)) (join (join row18132 row18133) (join row18134 row18135))) (join (join (join row18136 row18137) (join row18138 row18139)) (join (join row18140 row18141) (join row18142 row18143))))) (join (join (join (join (join row18144 row18145) (join row18146 row18147)) (join (join row18148 row18149) (join row18150 row18151))) (join (join (join row18152 row18153) (join row18154 row18155)) (join (join row18156 row18157) (join row18158 row18159)))) (join (join (join (join row18160 row18161) (join row18162 row18163)) (join (join row18164 row18165) (join row18166 row18167))) (join (join (join row18168 row18169) (join row18170 row18171)) (join (join row18172 row18173) (join row18174 row18175)))))))) (join (join (join (join (join (join (join (join row18176 row18177) (join row18178 row18179)) (join (join row18180 row18181) (join row18182 row18183))) (join (join (join row18184 row18185) (join row18186 row18187)) (join (join row18188 row18189) (join row18190 row18191)))) (join (join (join (join row18192 row18193) (join row18194 row18195)) (join (join row18196 row18197) (join row18198 row18199))) (join (join (join row18200 row18201) (join row18202 row18203)) (join (join row18204 row18205) (join row18206 row18207))))) (join (join (join (join (join row18208 row18209) (join row18210 row18211)) (join (join row18212 row18213) (join row18214 row18215))) (join (join (join row18216 row18217) (join row18218 row18219)) (join (join row18220 row18221) (join row18222 row18223)))) (join (join (join (join row18224 row18225) (join row18226 row18227)) (join (join row18228 row18229) (join row18230 row18231))) (join (join (join row18232 row18233) (join row18234 row18235)) (join (join row18236 row18237) (join row18238 row18239)))))) (join (join (join (join (join (join row18240 row18241) (join row18242 row18243)) (join (join row18244 row18245) (join row18246 row18247))) (join (join (join row18248 row18249) (join row18250 row18251)) (join (join row18252 row18253) (join row18254 row18255)))) (join (join (join (join row18256 row18257) (join row18258 row18259)) (join (join row18260 row18261) (join row18262 row18263))) (join (join (join row18264 row18265) (join row18266 row18267)) (join (join row18268 row18269) (join row18270 row18271))))) (join (join (join (join (join row18272 row18273) (join row18274 row18275)) (join (join row18276 row18277) (join row18278 row18279))) (join (join (join row18280 row18281) (join row18282 row18283)) (join (join row18284 row18285) (join row18286 row18287)))) (join (join (join (join row18288 row18289) (join row18290 row18291)) (join (join row18292 row18293) (join row18294 row18295))) (join (join (join row18296 row18297) (join row18298 row18299)) (join (join row18300 row18301) (join row18302 row18303))))))) (join (join (join (join (join (join (join row18304 row18305) (join row18306 row18307)) (join (join row18308 row18309) (join row18310 row18311))) (join (join (join row18312 row18313) (join row18314 row18315)) (join (join row18316 row18317) (join row18318 row18319)))) (join (join (join (join row18320 row18321) (join row18322 row18323)) (join (join row18324 row18325) (join row18326 row18327))) (join (join (join row18328 row18329) (join row18330 row18331)) (join (join row18332 row18333) (join row18334 row18335))))) (join (join (join (join (join row18336 row18337) (join row18338 row18339)) (join (join row18340 row18341) (join row18342 row18343))) (join (join (join row18344 row18345) (join row18346 row18347)) (join (join row18348 row18349) (join row18350 row18351)))) (join (join (join (join row18352 row18353) (join row18354 row18355)) (join (join row18356 row18357) (join row18358 row18359))) (join (join (join row18360 row18361) (join row18362 row18363)) (join (join row18364 row18365) (join row18366 row18367)))))) (join (join (join (join (join (join row18368 row18369) (join row18370 row18371)) (join (join row18372 row18373) (join row18374 row18375))) (join (join (join row18376 row18377) (join row18378 row18379)) (join (join row18380 row18381) (join row18382 row18383)))) (join (join (join (join row18384 row18385) (join row18386 row18387)) (join (join row18388 row18389) (join row18390 row18391))) (join (join (join row18392 row18393) (join row18394 row18395)) (join (join row18396 row18397) (join row18398 row18399))))) (join (join (join (join (join row18400 row18401) (join row18402 row18403)) (join (join row18404 row18405) (join row18406 row18407))) (join (join (join row18408 row18409) (join row18410 row18411)) (join (join row18412 row18413) (join row18414 row18415)))) (join (join (join (join row18416 row18417) (join row18418 row18419)) (join (join row18420 row18421) (join row18422 row18423))) (join (join (join row18424 row18425) (join row18426 row18427)) (join (join row18428 row18429) (join row18430 row18431)))))))))

end Erdos470PrimePairs.Finite
