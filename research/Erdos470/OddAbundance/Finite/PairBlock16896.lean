module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p13417 : Nat.Prime 13417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4568407999 : Nat.Prime 4568407999 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (11, 2), (67, 1), (13417, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p67 (.cons p13417 .nil)))))) (by decide +kernel)
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p34609153 : Nat.Prime 34609153 :=
  certified_prime (a:=7) (f:=[(2, 11), (3, 1), (43, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p131 .nil)))) (by decide +kernel)
private theorem p4568408197 : Nat.Prime 4568408197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (34609153, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p34609153 .nil)))) (by decide +kernel)
private theorem row16896 : Covered 16896 16897 :=
  one (certified_pair (j:=16896) (d:=99) p4568407999 p4568408197 (by decide +kernel))
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p11273 : Nat.Prime 11273 :=
  certified_prime (a:=3) (f:=[(2, 3), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p2367331 : Nat.Prime 2367331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11273 .nil))))) (by decide +kernel)
private theorem p4568948831 : Nat.Prime 4568948831 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (193, 1), (2367331, 1)]) (.cons p2 (.cons p5 (.cons p193 (.cons p2367331 .nil)))) (by decide +kernel)
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p33797 : Nat.Prime 33797 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (17, 1), (71, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4568948837 : Nat.Prime 4568948837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (33797, 2)]) (.cons p2 (.cons p33797 .nil)) (by decide +kernel)
private theorem row16897 : Covered 16897 16898 :=
  one (certified_pair (j:=16897) (d:=3) p4568948831 p4568948837 (by decide +kernel))
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p102409 : Nat.Prime 102409 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p251 .nil)))) (by decide +kernel)
private theorem p4569489581 : Nat.Prime 4569489581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (97, 1), (102409, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p97 (.cons p102409 .nil))))) (by decide +kernel)
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p2713 : Nat.Prime 2713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p842147 : Nat.Prime 842147 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 2), (31, 1), (47, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p4569489623 : Nat.Prime 4569489623 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2713, 1), (842147, 1)]) (.cons p2 (.cons p2713 (.cons p842147 .nil))) (by decide +kernel)
private theorem row16898 : Covered 16898 16899 :=
  one (certified_pair (j:=16898) (d:=21) p4569489581 p4569489623 (by decide +kernel))
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p4570030111 : Nat.Prime 4570030111 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (773, 1), (4583, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p773 (.cons p4583 .nil)))))) (by decide +kernel)
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p27073 : Nat.Prime 27073 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p4570030693 : Nat.Prime 4570030693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 4), (521, 1), (27073, 1)]) (.cons p2 (.cons p3 (.cons p521 (.cons p27073 .nil)))) (by decide +kernel)
private theorem row16899 : Covered 16899 16900 :=
  one (certified_pair (j:=16899) (d:=291) p4570030111 p4570030693 (by decide +kernel))
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2417 : Nat.Prime 2417 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1)]) (.cons p2 (.cons p151 .nil)) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p17191 : Nat.Prime 17191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 .nil)))) (by decide +kernel)
private theorem p4570571171 : Nat.Prime 4570571171 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (2417, 1), (17191, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2417 (.cons p17191 .nil))))) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3758693 : Nat.Prime 3758693 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (127, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p151 .nil)))) (by decide +kernel)
private theorem p7517387 : Nat.Prime 7517387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3758693, 1)]) (.cons p2 (.cons p3758693 .nil)) (by decide +kernel)
private theorem p4570571297 : Nat.Prime 4570571297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (19, 1), (7517387, 1)]) (.cons p2 (.cons p19 (.cons p7517387 .nil))) (by decide +kernel)
private theorem row16900 : Covered 16900 16901 :=
  one (certified_pair (j:=16900) (d:=63) p4570571171 p4570571297 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p17056387 : Nat.Prime 17056387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (23, 1), (31, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p443 .nil))))) (by decide +kernel)
private theorem p4571111717 : Nat.Prime 4571111717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (17056387, 1)]) (.cons p2 (.cons p67 (.cons p17056387 .nil))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p637711 : Nat.Prime 637711 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p733 .nil))))) (by decide +kernel)
private theorem p163254017 : Nat.Prime 163254017 :=
  certified_prime (a:=3) (f:=[(2, 8), (637711, 1)]) (.cons p2 (.cons p637711 .nil)) (by decide +kernel)
private theorem p2285556239 : Nat.Prime 2285556239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (163254017, 1)]) (.cons p2 (.cons p7 (.cons p163254017 .nil))) (by decide +kernel)
private theorem p4571112479 : Nat.Prime 4571112479 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (2285556239, 1)]) (.cons p2 (.cons p2285556239 .nil)) (by decide +kernel)
private theorem row16901 : Covered 16901 16902 :=
  one (certified_pair (j:=16901) (d:=381) p4571111717 p4571112479 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p12037 : Nat.Prime 12037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p15238843 : Nat.Prime 15238843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (211, 1), (12037, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p12037 .nil)))) (by decide +kernel)
private theorem p4571652901 : Nat.Prime 4571652901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (15238843, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15238843 .nil)))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4571653087 : Nat.Prime 4571653087 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (13, 1), (487, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p487 (.cons p521 .nil))))))) (by decide +kernel)
private theorem row16902 : Covered 16902 16903 :=
  one (certified_pair (j:=16902) (d:=93) p4571652901 p4571653087 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p1372207 : Nat.Prime 1372207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p1223 .nil))))) (by decide +kernel)
private theorem p2286096863 : Nat.Prime 2286096863 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (17, 1), (1372207, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1372207 .nil)))) (by decide +kernel)
private theorem p4572193727 : Nat.Prime 4572193727 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2286096863, 1)]) (.cons p2 (.cons p2286096863 .nil)) (by decide +kernel)
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p6857 : Nat.Prime 6857 :=
  certified_prime (a:=3) (f:=[(2, 3), (857, 1)]) (.cons p2 (.cons p857 .nil)) (by decide +kernel)
private theorem p3332503 : Nat.Prime 3332503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 5), (6857, 1)]) (.cons p2 (.cons p3 (.cons p6857 .nil))) (by decide +kernel)
private theorem p4572194117 : Nat.Prime 4572194117 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 3), (3332503, 1)]) (.cons p2 (.cons p7 (.cons p3332503 .nil))) (by decide +kernel)
private theorem row16903 : Covered 16903 16904 :=
  one (certified_pair (j:=16903) (d:=195) p4572193727 p4572194117 (by decide +kernel))
private theorem p4831 : Nat.Prime 4831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 .nil))))) (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p4572734741 : Nat.Prime 4572734741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (4831, 1), (6761, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4831 (.cons p6761 .nil))))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p5683 : Nat.Prime 5683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p13873 : Nat.Prime 13873 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4572735023 : Nat.Prime 4572735023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (5683, 1), (13873, 1)]) (.cons p2 (.cons p29 (.cons p5683 (.cons p13873 .nil)))) (by decide +kernel)
private theorem row16904 : Covered 16904 16905 :=
  one (certified_pair (j:=16904) (d:=141) p4572734741 p4572735023 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p65981 : Nat.Prime 65981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (3299, 1)]) (.cons p2 (.cons p5 (.cons p3299 .nil))) (by decide +kernel)
private theorem p10029113 : Nat.Prime 10029113 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (65981, 1)]) (.cons p2 (.cons p19 (.cons p65981 .nil))) (by decide +kernel)
private theorem p4573275529 : Nat.Prime 4573275529 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (19, 1), (10029113, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p10029113 .nil)))) (by decide +kernel)
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p4573276219 : Nat.Prime 4573276219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1), (271, 1), (1999, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p271 (.cons p1999 .nil)))))) (by decide +kernel)
private theorem row16905 : Covered 16905 16906 :=
  one (certified_pair (j:=16905) (d:=345) p4573275529 p4573276219 (by decide +kernel))
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p171793 : Nat.Prime 171793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (1193, 1)]) (.cons p2 (.cons p3 (.cons p1193 .nil))) (by decide +kernel)
private theorem p175916033 : Nat.Prime 175916033 :=
  certified_prime (a:=3) (f:=[(2, 10), (171793, 1)]) (.cons p2 (.cons p171793 .nil)) (by decide +kernel)
private theorem p4573816859 : Nat.Prime 4573816859 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (175916033, 1)]) (.cons p2 (.cons p13 (.cons p175916033 .nil))) (by decide +kernel)
private theorem p43979009 : Nat.Prime 43979009 :=
  certified_prime (a:=3) (f:=[(2, 8), (171793, 1)]) (.cons p2 (.cons p171793 .nil)) (by decide +kernel)
private theorem p4573816937 : Nat.Prime 4573816937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (43979009, 1)]) (.cons p2 (.cons p13 (.cons p43979009 .nil))) (by decide +kernel)
private theorem row16906 : Covered 16906 16907 :=
  one (certified_pair (j:=16906) (d:=39) p4573816859 p4573816937 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p152377 : Nat.Prime 152377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p907 .nil)))) (by decide +kernel)
private theorem p28951631 : Nat.Prime 28951631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (152377, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p152377 .nil)))) (by decide +kernel)
private theorem p4574357699 : Nat.Prime 4574357699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (79, 1), (28951631, 1)]) (.cons p2 (.cons p79 (.cons p28951631 .nil))) (by decide +kernel)
private theorem p10210621 : Nat.Prime 10210621 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (23, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p151 .nil)))))) (by decide +kernel)
private theorem p4574358209 : Nat.Prime 4574358209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (10210621, 1)]) (.cons p2 (.cons p7 (.cons p10210621 .nil))) (by decide +kernel)
private theorem row16907 : Covered 16907 16908 :=
  one (certified_pair (j:=16907) (d:=255) p4574357699 p4574358209 (by decide +kernel))
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p185519 : Nat.Prime 185519 :=
  certified_prime (a:=11) (f:=[(2, 1), (23, 1), (37, 1), (109, 1)]) (.cons p2 (.cons p23 (.cons p37 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4574898541 : Nat.Prime 4574898541 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (137, 1), (185519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p185519 .nil))))) (by decide +kernel)
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p4259683 : Nat.Prime 4259683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (59, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p191 .nil))))) (by decide +kernel)
private theorem p4574899543 : Nat.Prime 4574899543 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (179, 1), (4259683, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p4259683 .nil)))) (by decide +kernel)
private theorem row16908 : Covered 16908 16909 :=
  one (certified_pair (j:=16908) (d:=501) p4574898541 p4574899543 (by decide +kernel))
private theorem p61151 : Nat.Prime 61151 :=
  certified_prime (a:=31) (f:=[(2, 1), (5, 2), (1223, 1)]) (.cons p2 (.cons p5 (.cons p1223 .nil))) (by decide +kernel)
private theorem p4575440123 : Nat.Prime 4575440123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (179, 1), (61151, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p179 (.cons p61151 .nil))))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p788869 : Nat.Prime 788869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (1289, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1289 .nil)))) (by decide +kernel)
private theorem p4575440201 : Nat.Prime 4575440201 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 2), (29, 1), (788869, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p788869 .nil)))) (by decide +kernel)
private theorem row16909 : Covered 16909 16910 :=
  one (certified_pair (j:=16909) (d:=39) p4575440123 p4575440201 (by decide +kernel))
private theorem p897251 : Nat.Prime 897251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (37, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p97 .nil)))) (by decide +kernel)
private theorem p5383507 : Nat.Prime 5383507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (897251, 1)]) (.cons p2 (.cons p3 (.cons p897251 .nil))) (by decide +kernel)
private theorem p4575980951 : Nat.Prime 4575980951 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 2), (17, 1), (5383507, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p5383507 .nil)))) (by decide +kernel)
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p13618993 : Nat.Prime 13618993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (151, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p163427917 : Nat.Prime 163427917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13618993, 1)]) (.cons p2 (.cons p3 (.cons p13618993 .nil))) (by decide +kernel)
private theorem p4575981677 : Nat.Prime 4575981677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (163427917, 1)]) (.cons p2 (.cons p7 (.cons p163427917 .nil))) (by decide +kernel)
private theorem row16910 : Covered 16910 16911 :=
  one (certified_pair (j:=16910) (d:=363) p4575980951 p4575981677 (by decide +kernel))
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p82549 : Nat.Prime 82549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2293, 1)]) (.cons p2 (.cons p3 (.cons p2293 .nil))) (by decide +kernel)
private theorem p825491 : Nat.Prime 825491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (82549, 1)]) (.cons p2 (.cons p5 (.cons p82549 .nil))) (by decide +kernel)
private theorem p108964813 : Nat.Prime 108964813 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (825491, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p825491 .nil)))) (by decide +kernel)
private theorem p4576522147 : Nat.Prime 4576522147 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (108964813, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p108964813 .nil)))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p39301 : Nat.Prime 39301 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p4576522849 : Nat.Prime 4576522849 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (1213, 1), (39301, 1)]) (.cons p2 (.cons p3 (.cons p1213 (.cons p39301 .nil)))) (by decide +kernel)
private theorem row16911 : Covered 16911 16912 :=
  one (certified_pair (j:=16911) (d:=351) p4576522147 p4576522849 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4577063681 : Nat.Prime 4577063681 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (5, 1), (7, 1), (17, 1), (151, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p151 (.cons p199 .nil)))))) (by decide +kernel)
private theorem p51193 : Nat.Prime 51193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 4), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p2288531873 : Nat.Prime 2288531873 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (127, 1), (51193, 1)]) (.cons p2 (.cons p11 (.cons p127 (.cons p51193 .nil)))) (by decide +kernel)
private theorem p4577063747 : Nat.Prime 4577063747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2288531873, 1)]) (.cons p2 (.cons p2288531873 .nil)) (by decide +kernel)
private theorem row16912 : Covered 16912 16913 :=
  one (certified_pair (j:=16912) (d:=33) p4577063681 p4577063747 (by decide +kernel))
private theorem p22441 : Nat.Prime 22441 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p572200619 : Nat.Prime 572200619 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (61, 1), (22441, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p61 (.cons p22441 .nil))))) (by decide +kernel)
private theorem p4577604953 : Nat.Prime 4577604953 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (572200619, 1)]) (.cons p2 (.cons p572200619 .nil)) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p3583 : Nat.Prime 3583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p4577604971 : Nat.Prime 4577604971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (251, 1), (509, 1), (3583, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p509 (.cons p3583 .nil))))) (by decide +kernel)
private theorem row16913 : Covered 16913 16914 :=
  one (certified_pair (j:=16913) (d:=9) p4577604953 p4577604971 (by decide +kernel))
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p4578145783 : Nat.Prime 4578145783 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (31, 1), (1759, 1), (1999, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 (.cons p1759 (.cons p1999 .nil)))))) (by decide +kernel)
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1907561 : Nat.Prime 1907561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (103, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p463 .nil)))) (by decide +kernel)
private theorem p15260489 : Nat.Prime 15260489 :=
  certified_prime (a:=3) (f:=[(2, 3), (1907561, 1)]) (.cons p2 (.cons p1907561 .nil)) (by decide +kernel)
private theorem p4578146701 : Nat.Prime 4578146701 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (15260489, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15260489 .nil)))) (by decide +kernel)
private theorem row16914 : Covered 16914 16915 :=
  one (certified_pair (j:=16914) (d:=459) p4578145783 p4578146701 (by decide +kernel))
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p8563 : Nat.Prime 8563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p1427 .nil))) (by decide +kernel)
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p267353 : Nat.Prime 267353 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (1453, 1)]) (.cons p2 (.cons p23 (.cons p1453 .nil))) (by decide +kernel)
private theorem p4578687479 : Nat.Prime 4578687479 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (8563, 1), (267353, 1)]) (.cons p2 (.cons p8563 (.cons p267353 .nil))) (by decide +kernel)
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p4578687629 : Nat.Prime 4578687629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 2), (521, 1), (1307, 1)]) (.cons p2 (.cons p41 (.cons p521 (.cons p1307 .nil)))) (by decide +kernel)
private theorem row16915 : Covered 16915 16916 :=
  one (certified_pair (j:=16915) (d:=75) p4578687479 p4578687629 (by decide +kernel))
private theorem p4591 : Nat.Prime 4591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 3), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p22669 : Nat.Prime 22669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p1889 .nil))) (by decide +kernel)
private theorem p2289614339 : Nat.Prime 2289614339 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (4591, 1), (22669, 1)]) (.cons p2 (.cons p11 (.cons p4591 (.cons p22669 .nil)))) (by decide +kernel)
private theorem p4579228679 : Nat.Prime 4579228679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2289614339, 1)]) (.cons p2 (.cons p2289614339 .nil)) (by decide +kernel)
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p20707 : Nat.Prime 20707 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p14867627 : Nat.Prime 14867627 :=
  certified_prime (a:=2) (f:=[(2, 1), (359, 1), (20707, 1)]) (.cons p2 (.cons p359 (.cons p20707 .nil))) (by decide +kernel)
private theorem p4579229117 : Nat.Prime 4579229117 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (14867627, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p14867627 .nil)))) (by decide +kernel)
private theorem row16916 : Covered 16916 16917 :=
  one (certified_pair (j:=16916) (d:=219) p4579228679 p4579229117 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p303497 : Nat.Prime 303497 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (643, 1)]) (.cons p2 (.cons p59 (.cons p643 .nil))) (by decide +kernel)
private theorem p4579769731 : Nat.Prime 4579769731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (503, 1), (303497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p503 (.cons p303497 .nil))))) (by decide +kernel)
private theorem p2819 : Nat.Prime 2819 :=
  certified_prime (a:=2) (f:=[(2, 1), (1409, 1)]) (.cons p2 (.cons p1409 .nil)) (by decide +kernel)
private theorem p5639 : Nat.Prime 5639 :=
  certified_prime (a:=7) (f:=[(2, 1), (2819, 1)]) (.cons p2 (.cons p2819 .nil)) (by decide +kernel)
private theorem p7950991 : Nat.Prime 7950991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (5639, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p5639 .nil))))) (by decide +kernel)
private theorem p4579770817 : Nat.Prime 4579770817 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 2), (7950991, 1)]) (.cons p2 (.cons p3 (.cons p7950991 .nil))) (by decide +kernel)
private theorem row16917 : Covered 16917 16918 :=
  one (certified_pair (j:=16917) (d:=543) p4579769731 p4579770817 (by decide +kernel))
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p4580311451 : Nat.Prime 4580311451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (13, 1), (751, 1), (853, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p751 (.cons p853 .nil)))))) (by decide +kernel)
private theorem p2739421 : Nat.Prime 2739421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 1), (19, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p89 .nil))))) (by decide +kernel)
private theorem p4580311913 : Nat.Prime 4580311913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (19, 1), (2739421, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p2739421 .nil)))) (by decide +kernel)
private theorem row16918 : Covered 16918 16919 :=
  one (certified_pair (j:=16918) (d:=231) p4580311451 p4580311913 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p4580852543 : Nat.Prime 4580852543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (107, 1), (1367, 1), (2237, 1)]) (.cons p2 (.cons p7 (.cons p107 (.cons p1367 (.cons p2237 .nil))))) (by decide +kernel)
private theorem p3001 : Nat.Prime 3001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p36013 : Nat.Prime 36013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3001, 1)]) (.cons p2 (.cons p3 (.cons p3001 .nil))) (by decide +kernel)
private theorem p45808537 : Nat.Prime 45808537 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (53, 1), (36013, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p36013 .nil)))) (by decide +kernel)
private theorem p4580853701 : Nat.Prime 4580853701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (45808537, 1)]) (.cons p2 (.cons p5 (.cons p45808537 .nil))) (by decide +kernel)
private theorem row16919 : Covered 16919 16920 :=
  one (certified_pair (j:=16919) (d:=579) p4580852543 p4580853701 (by decide +kernel))
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p158449 : Nat.Prime 158449 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (3301, 1)]) (.cons p2 (.cons p3 (.cons p3301 .nil))) (by decide +kernel)
private theorem p4581394387 : Nat.Prime 4581394387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (79, 1), (158449, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p79 (.cons p158449 .nil))))) (by decide +kernel)
private theorem p136351 : Nat.Prime 136351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p3817829 : Nat.Prime 3817829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (136351, 1)]) (.cons p2 (.cons p7 (.cons p136351 .nil))) (by decide +kernel)
private theorem p4581394801 : Nat.Prime 4581394801 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (5, 2), (3817829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3817829 .nil)))) (by decide +kernel)
private theorem row16920 : Covered 16920 16921 :=
  one (certified_pair (j:=16920) (d:=207) p4581394387 p4581394801 (by decide +kernel))
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2290967513 : Nat.Prime 2290967513 :=
  certified_prime (a:=3) (f:=[(2, 3), (89, 1), (331, 1), (9721, 1)]) (.cons p2 (.cons p89 (.cons p331 (.cons p9721 .nil)))) (by decide +kernel)
private theorem p4581935027 : Nat.Prime 4581935027 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2290967513, 1)]) (.cons p2 (.cons p2290967513 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p4581937169 : Nat.Prime 4581937169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (59, 1), (1439, 1), (3373, 1)]) (.cons p2 (.cons p59 (.cons p1439 (.cons p3373 .nil)))) (by decide +kernel)
private theorem row16921 : Covered 16921 16922 :=
  one (certified_pair (j:=16921) (d:=1071) p4581935027 p4581937169 (by decide +kernel))
private theorem p2789 : Nat.Prime 2789 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p17 (.cons p41 .nil))) (by decide +kernel)
private theorem p117361 : Nat.Prime 117361 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p163 .nil)))) (by decide +kernel)
private theorem p4582477607 : Nat.Prime 4582477607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (2789, 1), (117361, 1)]) (.cons p2 (.cons p7 (.cons p2789 (.cons p117361 .nil)))) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p5147 : Nat.Prime 5147 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p31 (.cons p83 .nil))) (by decide +kernel)
private theorem p7391093 : Nat.Prime 7391093 :=
  certified_prime (a:=2) (f:=[(2, 2), (359, 1), (5147, 1)]) (.cons p2 (.cons p359 (.cons p5147 .nil))) (by decide +kernel)
private theorem p4582477661 : Nat.Prime 4582477661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (7391093, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p7391093 .nil)))) (by decide +kernel)
private theorem row16922 : Covered 16922 16923 :=
  one (certified_pair (j:=16922) (d:=27) p4582477607 p4582477661 (by decide +kernel))
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p830257 : Nat.Prime 830257 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 2), (353, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 .nil)))) (by decide +kernel)
private theorem p8302571 : Nat.Prime 8302571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (830257, 1)]) (.cons p2 (.cons p5 (.cons p830257 .nil))) (by decide +kernel)
private theorem p4583019193 : Nat.Prime 4583019193 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (23, 1), (8302571, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p8302571 .nil)))) (by decide +kernel)
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4583019211 : Nat.Prime 4583019211 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (271, 1), (7321, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p271 (.cons p7321 .nil))))))) (by decide +kernel)
private theorem row16923 : Covered 16923 16924 :=
  one (certified_pair (j:=16923) (d:=9) p4583019193 p4583019211 (by decide +kernel))
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p1867 : Nat.Prime 1867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p311 .nil))) (by decide +kernel)
private theorem p32739713 : Nat.Prime 32739713 :=
  certified_prime (a:=3) (f:=[(2, 7), (137, 1), (1867, 1)]) (.cons p2 (.cons p137 (.cons p1867 .nil))) (by decide +kernel)
private theorem p4583559821 : Nat.Prime 4583559821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (32739713, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p32739713 .nil)))) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p21418513 : Nat.Prime 21418513 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (409, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p4583561783 : Nat.Prime 4583561783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (107, 1), (21418513, 1)]) (.cons p2 (.cons p107 (.cons p21418513 .nil))) (by decide +kernel)
private theorem row16924 : Covered 16924 16925 :=
  one (certified_pair (j:=16924) (d:=981) p4583559821 p4583561783 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p21407 : Nat.Prime 21407 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p139 .nil)))) (by decide +kernel)
private theorem p642211 : Nat.Prime 642211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (21407, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p21407 .nil)))) (by decide +kernel)
private theorem p4584102119 : Nat.Prime 4584102119 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (43, 1), (83, 1), (642211, 1)]) (.cons p2 (.cons p43 (.cons p83 (.cons p642211 .nil)))) (by decide +kernel)
private theorem p124853 : Nat.Prime 124853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 4), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p4584102749 : Nat.Prime 4584102749 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (137, 1), (124853, 1)]) (.cons p2 (.cons p67 (.cons p137 (.cons p124853 .nil)))) (by decide +kernel)
private theorem row16925 : Covered 16925 16926 :=
  one (certified_pair (j:=16925) (d:=315) p4584102119 p4584102749 (by decide +kernel))
private theorem p110917 : Nat.Prime 110917 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4584643279 : Nat.Prime 4584643279 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (83, 2), (110917, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p110917 .nil)))) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p13174267 : Nat.Prime 13174267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 (.cons p1733 .nil))))) (by decide +kernel)
private theorem p4584644917 : Nat.Prime 4584644917 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (29, 1), (13174267, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p13174267 .nil)))) (by decide +kernel)
private theorem row16926 : Covered 16926 16927 :=
  one (certified_pair (j:=16926) (d:=819) p4584643279 p4584644917 (by decide +kernel))
private theorem p4957 : Nat.Prime 4957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p143287043 : Nat.Prime 143287043 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (149, 1), (4957, 1)]) (.cons p2 (.cons p97 (.cons p149 (.cons p4957 .nil)))) (by decide +kernel)
private theorem p4585185377 : Nat.Prime 4585185377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (143287043, 1)]) (.cons p2 (.cons p143287043 .nil)) (by decide +kernel)
private theorem p4585186211 : Nat.Prime 4585186211 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (19, 1), (41, 1), (73, 1), (733, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p41 (.cons p73 (.cons p733 .nil))))))) (by decide +kernel)
private theorem row16927 : Covered 16927 16928 :=
  one (certified_pair (j:=16927) (d:=417) p4585185377 p4585186211 (by decide +kernel))
private theorem p36981673 : Nat.Prime 36981673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 2), (13, 1), (41, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p41 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p4585727453 : Nat.Prime 4585727453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (36981673, 1)]) (.cons p2 (.cons p31 (.cons p36981673 .nil))) (by decide +kernel)
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p5524973 : Nat.Prime 5524973 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (139, 1), (523, 1)]) (.cons p2 (.cons p19 (.cons p139 (.cons p523 .nil)))) (by decide +kernel)
private theorem p4585727591 : Nat.Prime 4585727591 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (83, 1), (5524973, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p5524973 .nil)))) (by decide +kernel)
private theorem row16928 : Covered 16928 16929 :=
  one (certified_pair (j:=16928) (d:=69) p4585727453 p4585727591 (by decide +kernel))
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p25247 : Nat.Prime 25247 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (971, 1)]) (.cons p2 (.cons p13 (.cons p971 .nil))) (by decide +kernel)
private theorem p4586269033 : Nat.Prime 4586269033 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 3), (29, 2), (25247, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p25247 .nil)))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p8117 : Nat.Prime 8117 :=
  certified_prime (a:=2) (f:=[(2, 2), (2029, 1)]) (.cons p2 (.cons p2029 .nil)) (by decide +kernel)
private theorem p2094187 : Nat.Prime 2094187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (8117, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p8117 .nil)))) (by decide +kernel)
private theorem p4586269531 : Nat.Prime 4586269531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (2094187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p2094187 .nil))))) (by decide +kernel)
private theorem row16929 : Covered 16929 16930 :=
  one (certified_pair (j:=16929) (d:=249) p4586269033 p4586269531 (by decide +kernel))
private theorem p3919 : Nat.Prime 3919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p653 .nil))) (by decide +kernel)
private theorem p344873 : Nat.Prime 344873 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (3919, 1)]) (.cons p2 (.cons p11 (.cons p3919 .nil))) (by decide +kernel)
private theorem p91736219 : Nat.Prime 91736219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (344873, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p344873 .nil)))) (by decide +kernel)
private theorem p4586810951 : Nat.Prime 4586810951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (91736219, 1)]) (.cons p2 (.cons p5 (.cons p91736219 .nil))) (by decide +kernel)
private theorem p5641 : Nat.Prime 5641 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p3723061 : Nat.Prime 3723061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (5641, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p5641 .nil))))) (by decide +kernel)
private theorem p104245709 : Nat.Prime 104245709 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (3723061, 1)]) (.cons p2 (.cons p7 (.cons p3723061 .nil))) (by decide +kernel)
private theorem p4586811197 : Nat.Prime 4586811197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (104245709, 1)]) (.cons p2 (.cons p11 (.cons p104245709 .nil))) (by decide +kernel)
private theorem row16930 : Covered 16930 16931 :=
  one (certified_pair (j:=16930) (d:=123) p4586810951 p4586811197 (by decide +kernel))
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p28867 : Nat.Prime 28867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p283 .nil)))) (by decide +kernel)
private theorem p115469 : Nat.Prime 115469 :=
  certified_prime (a:=2) (f:=[(2, 2), (28867, 1)]) (.cons p2 (.cons p28867 .nil)) (by decide +kernel)
private theorem p4587352433 : Nat.Prime 4587352433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (13, 1), (191, 1), (115469, 1)]) (.cons p2 (.cons p13 (.cons p191 (.cons p115469 .nil)))) (by decide +kernel)
private theorem p3389 : Nat.Prime 3389 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (11, 2)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p1592831 : Nat.Prime 1592831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (47, 1), (3389, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p3389 .nil)))) (by decide +kernel)
private theorem p57341917 : Nat.Prime 57341917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (1592831, 1)]) (.cons p2 (.cons p3 (.cons p1592831 .nil))) (by decide +kernel)
private theorem p2293676681 : Nat.Prime 2293676681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (57341917, 1)]) (.cons p2 (.cons p5 (.cons p57341917 .nil))) (by decide +kernel)
private theorem p4587353363 : Nat.Prime 4587353363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2293676681, 1)]) (.cons p2 (.cons p2293676681 .nil)) (by decide +kernel)
private theorem row16931 : Covered 16931 16932 :=
  one (certified_pair (j:=16931) (d:=465) p4587352433 p4587353363 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p4587894481 : Nat.Prime 4587894481 :=
  certified_prime_with_fuel (fuel:=33) (a:=73) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (953, 1), (1543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p953 (.cons p1543 .nil)))))) (by decide +kernel)
private theorem p8737 : Nat.Prime 8737 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p34949 : Nat.Prime 34949 :=
  certified_prime (a:=2) (f:=[(2, 2), (8737, 1)]) (.cons p2 (.cons p8737 .nil)) (by decide +kernel)
private theorem p4587895027 : Nat.Prime 4587895027 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1), (17, 1), (34949, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p17 (.cons p34949 .nil)))))) (by decide +kernel)
private theorem row16932 : Covered 16932 16933 :=
  one (certified_pair (j:=16932) (d:=273) p4587894481 p4587895027 (by decide +kernel))
private theorem p729713 : Nat.Prime 729713 :=
  certified_prime (a:=3) (f:=[(2, 4), (59, 1), (773, 1)]) (.cons p2 (.cons p59 (.cons p773 .nil))) (by decide +kernel)
private theorem p4378279 : Nat.Prime 4378279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (729713, 1)]) (.cons p2 (.cons p3 (.cons p729713 .nil))) (by decide +kernel)
private theorem p4588436393 : Nat.Prime 4588436393 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (131, 1), (4378279, 1)]) (.cons p2 (.cons p131 (.cons p4378279 .nil))) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2747567 : Nat.Prime 2747567 :=
  certified_prime (a:=5) (f:=[(2, 1), (269, 1), (5107, 1)]) (.cons p2 (.cons p269 (.cons p5107 .nil))) (by decide +kernel)
private theorem p4588436891 : Nat.Prime 4588436891 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (5, 1), (167, 1), (2747567, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p2747567 .nil)))) (by decide +kernel)
private theorem row16933 : Covered 16933 16934 :=
  one (certified_pair (j:=16933) (d:=249) p4588436393 p4588436891 (by decide +kernel))
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p941 : Nat.Prime 941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p47051 : Nat.Prime 47051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (941, 1)]) (.cons p2 (.cons p5 (.cons p941 .nil))) (by decide +kernel)
private theorem p4588978133 : Nat.Prime 4588978133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (659, 1), (47051, 1)]) (.cons p2 (.cons p37 (.cons p659 (.cons p47051 .nil)))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p28753 : Nat.Prime 28753 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p599 .nil))) (by decide +kernel)
private theorem p24152521 : Nat.Prime 24152521 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (28753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p28753 .nil))))) (by decide +kernel)
private theorem p4588978991 : Nat.Prime 4588978991 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (24152521, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p24152521 .nil)))) (by decide +kernel)
private theorem row16934 : Covered 16934 16935 :=
  one (certified_pair (j:=16934) (d:=429) p4588978133 p4588978991 (by decide +kernel))
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p4639 : Nat.Prime 4639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p4589520427 : Nat.Prime 4589520427 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 4), (31, 1), (197, 1), (4639, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p197 (.cons p4639 .nil))))) (by decide +kernel)
private theorem p3571 : Nat.Prime 3571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p64279 : Nat.Prime 64279 :=
  certified_prime (a:=29) (f:=[(2, 1), (3, 2), (3571, 1)]) (.cons p2 (.cons p3 (.cons p3571 .nil))) (by decide +kernel)
private theorem p4589520601 : Nat.Prime 4589520601 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1), (17, 1), (64279, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p64279 .nil)))))) (by decide +kernel)
private theorem row16935 : Covered 16935 16936 :=
  one (certified_pair (j:=16935) (d:=87) p4589520427 p4589520601 (by decide +kernel))
private theorem p3089 : Nat.Prime 3089 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p32303 : Nat.Prime 32303 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (521, 1)]) (.cons p2 (.cons p31 (.cons p521 .nil))) (by decide +kernel)
private theorem p4590062483 : Nat.Prime 4590062483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (3089, 1), (32303, 1)]) (.cons p2 (.cons p23 (.cons p3089 (.cons p32303 .nil)))) (by decide +kernel)
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p40982701 : Nat.Prime 40982701 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (5, 2), (11, 2), (1129, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p1129 .nil))))) (by decide +kernel)
private theorem p4590062513 : Nat.Prime 4590062513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (40982701, 1)]) (.cons p2 (.cons p7 (.cons p40982701 .nil))) (by decide +kernel)
private theorem row16936 : Covered 16936 16937 :=
  one (certified_pair (j:=16936) (d:=15) p4590062483 p4590062513 (by decide +kernel))
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1109 : Nat.Prime 1109 :=
  certified_prime (a:=2) (f:=[(2, 2), (277, 1)]) (.cons p2 (.cons p277 .nil)) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p88280837 : Nat.Prime 88280837 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (1109, 1), (2843, 1)]) (.cons p2 (.cons p7 (.cons p1109 (.cons p2843 .nil)))) (by decide +kernel)
private theorem p2295301763 : Nat.Prime 2295301763 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (88280837, 1)]) (.cons p2 (.cons p13 (.cons p88280837 .nil))) (by decide +kernel)
private theorem p4590603527 : Nat.Prime 4590603527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2295301763, 1)]) (.cons p2 (.cons p2295301763 .nil)) (by decide +kernel)
private theorem p4590605501 : Nat.Prime 4590605501 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 3), (13, 1), (67, 1), (83, 1), (127, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p67 (.cons p83 (.cons p127 .nil)))))) (by decide +kernel)
private theorem row16937 : Covered 16937 16938 :=
  one (certified_pair (j:=16937) (d:=987) p4590603527 p4590605501 (by decide +kernel))
private theorem p73189 : Nat.Prime 73189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (19, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4591145971 : Nat.Prime 4591145971 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (41, 1), (73189, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 (.cons p73189 .nil)))))) (by decide +kernel)
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4591147153 : Nat.Prime 4591147153 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (43, 1), (1291, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1291 (.cons p1723 .nil))))) (by decide +kernel)
private theorem row16938 : Covered 16938 16939 :=
  one (certified_pair (j:=16938) (d:=591) p4591145971 p4591147153 (by decide +kernel))
private theorem p4297 : Nat.Prime 4297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p179 .nil))) (by decide +kernel)
private theorem p4591688261 : Nat.Prime 4591688261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (23, 2), (101, 1), (4297, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p101 (.cons p4297 .nil))))) (by decide +kernel)
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p1868059 : Nat.Prime 1868059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (59, 1), (1759, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1759 .nil)))) (by decide +kernel)
private theorem p4591689023 : Nat.Prime 4591689023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1229, 1), (1868059, 1)]) (.cons p2 (.cons p1229 (.cons p1868059 .nil))) (by decide +kernel)
private theorem row16939 : Covered 16939 16940 :=
  one (certified_pair (j:=16939) (d:=381) p4591688261 p4591689023 (by decide +kernel))
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p65381 : Nat.Prime 65381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p467 .nil)))) (by decide +kernel)
private theorem p4592230679 : Nat.Prime 4592230679 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (29, 1), (173, 1), (65381, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p173 (.cons p65381 .nil))))) (by decide +kernel)
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p352273 : Nat.Prime 352273 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (41, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p179 .nil)))) (by decide +kernel)
private theorem p4592230829 : Nat.Prime 4592230829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3259, 1), (352273, 1)]) (.cons p2 (.cons p3259 (.cons p352273 .nil))) (by decide +kernel)
private theorem row16940 : Covered 16940 16941 :=
  one (certified_pair (j:=16940) (d:=75) p4592230679 p4592230829 (by decide +kernel))
private theorem p2617 : Nat.Prime 2617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p7578833 : Nat.Prime 7578833 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1), (2617, 1)]) (.cons p2 (.cons p181 (.cons p2617 .nil))) (by decide +kernel)
private theorem p4592772799 : Nat.Prime 4592772799 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (101, 1), (7578833, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p7578833 .nil)))) (by decide +kernel)
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p1051459 : Nat.Prime 1051459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (5653, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p5653 .nil)))) (by decide +kernel)
private theorem p54675869 : Nat.Prime 54675869 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (1051459, 1)]) (.cons p2 (.cons p13 (.cons p1051459 .nil))) (by decide +kernel)
private theorem p4592772997 : Nat.Prime 4592772997 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (54675869, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p54675869 .nil)))) (by decide +kernel)
private theorem row16941 : Covered 16941 16942 :=
  one (certified_pair (j:=16941) (d:=99) p4592772799 p4592772997 (by decide +kernel))
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p2749 : Nat.Prime 2749 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p423347 : Nat.Prime 423347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (2749, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2749 .nil)))) (by decide +kernel)
private theorem p4593314951 : Nat.Prime 4593314951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (31, 1), (423347, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p423347 .nil))))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1057393 : Nat.Prime 1057393 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (7, 1), (1049, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1049 .nil)))) (by decide +kernel)
private theorem p1148328799 : Nat.Prime 1148328799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1), (1057393, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p1057393 .nil)))) (by decide +kernel)
private theorem p4593315197 : Nat.Prime 4593315197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1148328799, 1)]) (.cons p2 (.cons p1148328799 .nil)) (by decide +kernel)
private theorem row16942 : Covered 16942 16943 :=
  one (certified_pair (j:=16942) (d:=123) p4593314951 p4593315197 (by decide +kernel))
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p14449 : Nat.Prime 14449 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p574232159 : Nat.Prime 574232159 :=
  certified_prime (a:=7) (f:=[(2, 1), (31, 1), (641, 1), (14449, 1)]) (.cons p2 (.cons p31 (.cons p641 (.cons p14449 .nil)))) (by decide +kernel)
private theorem p4593857273 : Nat.Prime 4593857273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (574232159, 1)]) (.cons p2 (.cons p574232159 .nil)) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p209861 : Nat.Prime 209861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (1499, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p4593857291 : Nat.Prime 4593857291 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (199, 1), (209861, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p199 (.cons p209861 .nil))))) (by decide +kernel)
private theorem row16943 : Covered 16943 16944 :=
  one (certified_pair (j:=16943) (d:=9) p4593857273 p4593857291 (by decide +kernel))
private theorem p21817 : Nat.Prime 21817 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p4594398397 : Nat.Prime 4594398397 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (109, 1), (21817, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p109 (.cons p21817 .nil)))))) (by decide +kernel)
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p69612131 : Nat.Prime 69612131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (281, 1), (3539, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p281 (.cons p3539 .nil))))) (by decide +kernel)
private theorem p4594400647 : Nat.Prime 4594400647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (69612131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p69612131 .nil)))) (by decide +kernel)
private theorem row16944 : Covered 16944 16945 :=
  one (certified_pair (j:=16944) (d:=1125) p4594398397 p4594400647 (by decide +kernel))
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p31472201 : Nat.Prime 31472201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (37, 1), (4253, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p4253 .nil)))) (by decide +kernel)
private theorem p4594941347 : Nat.Prime 4594941347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (73, 1), (31472201, 1)]) (.cons p2 (.cons p73 (.cons p31472201 .nil))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p4594942241 : Nat.Prime 4594942241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (17, 1), (373, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p373 (.cons p647 .nil)))))) (by decide +kernel)
private theorem row16945 : Covered 16945 16946 :=
  one (certified_pair (j:=16945) (d:=447) p4594941347 p4594942241 (by decide +kernel))
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p22391 : Nat.Prime 22391 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2239, 1)]) (.cons p2 (.cons p5 (.cons p2239 .nil))) (by decide +kernel)
private theorem p4595484059 : Nat.Prime 4595484059 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (11, 1), (19, 1), (491, 1), (22391, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p491 (.cons p22391 .nil))))) (by decide +kernel)
private theorem p3929 : Nat.Prime 3929 :=
  certified_prime (a:=3) (f:=[(2, 3), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p36551 : Nat.Prime 36551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (17, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 .nil)))) (by decide +kernel)
private theorem p574435517 : Nat.Prime 574435517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3929, 1), (36551, 1)]) (.cons p2 (.cons p3929 (.cons p36551 .nil))) (by decide +kernel)
private theorem p4595484137 : Nat.Prime 4595484137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (574435517, 1)]) (.cons p2 (.cons p574435517 .nil)) (by decide +kernel)
private theorem row16946 : Covered 16946 16947 :=
  one (certified_pair (j:=16946) (d:=39) p4595484059 p4595484137 (by decide +kernel))
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p19819 : Nat.Prime 19819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p4596026101 : Nat.Prime 4596026101 :=
  certified_prime_with_fuel (fuel:=33) (a:=18) (f:=[(2, 2), (3, 1), (5, 2), (773, 1), (19819, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p773 (.cons p19819 .nil))))) (by decide +kernel)
private theorem p2897 : Nat.Prime 2897 :=
  certified_prime (a:=3) (f:=[(2, 4), (181, 1)]) (.cons p2 (.cons p181 .nil)) (by decide +kernel)
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p3347 : Nat.Prime 3347 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (239, 1)]) (.cons p2 (.cons p7 (.cons p239 .nil))) (by decide +kernel)
private theorem p4596026767 : Nat.Prime 4596026767 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (2897, 1), (3347, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2897 (.cons p3347 .nil))))) (by decide +kernel)
private theorem row16947 : Covered 16947 16948 :=
  one (certified_pair (j:=16947) (d:=333) p4596026101 p4596026767 (by decide +kernel))
private theorem p1327 : Nat.Prime 1327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2298284381 : Nat.Prime 2298284381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (89, 1), (139, 1), (1327, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 (.cons p139 (.cons p1327 .nil)))))) (by decide +kernel)
private theorem p4596568763 : Nat.Prime 4596568763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2298284381, 1)]) (.cons p2 (.cons p2298284381 .nil)) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p114914221 : Nat.Prime 114914221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (113, 1), (997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p113 (.cons p997 .nil)))))) (by decide +kernel)
private theorem p4596568841 : Nat.Prime 4596568841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (114914221, 1)]) (.cons p2 (.cons p5 (.cons p114914221 .nil))) (by decide +kernel)
private theorem row16948 : Covered 16948 16949 :=
  one (certified_pair (j:=16948) (d:=39) p4596568763 p4596568841 (by decide +kernel))
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2719 : Nat.Prime 2719 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p2298555593 : Nat.Prime 2298555593 :=
  certified_prime (a:=3) (f:=[(2, 3), (251, 1), (421, 1), (2719, 1)]) (.cons p2 (.cons p251 (.cons p421 (.cons p2719 .nil)))) (by decide +kernel)
private theorem p4597111187 : Nat.Prime 4597111187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2298555593, 1)]) (.cons p2 (.cons p2298555593 .nil)) (by decide +kernel)
private theorem p287319451 : Nat.Prime 287319451 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (23, 1), (67, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 (.cons p67 (.cons p113 .nil))))))) (by decide +kernel)
private theorem p4597111217 : Nat.Prime 4597111217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (287319451, 1)]) (.cons p2 (.cons p287319451 .nil)) (by decide +kernel)
private theorem row16949 : Covered 16949 16950 :=
  one (certified_pair (j:=16949) (d:=15) p4597111187 p4597111217 (by decide +kernel))
private theorem p7351 : Nat.Prime 7351 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p34747 : Nat.Prime 34747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5791, 1)]) (.cons p2 (.cons p3 (.cons p5791 .nil))) (by decide +kernel)
private theorem p4597653547 : Nat.Prime 4597653547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7351, 1), (34747, 1)]) (.cons p2 (.cons p3 (.cons p7351 (.cons p34747 .nil)))) (by decide +kernel)
private theorem p18047 : Nat.Prime 18047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1289, 1)]) (.cons p2 (.cons p7 (.cons p1289 .nil))) (by decide +kernel)
private theorem p4597653721 : Nat.Prime 4597653721 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (193, 1), (18047, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p193 (.cons p18047 .nil)))))) (by decide +kernel)
private theorem row16950 : Covered 16950 16951 :=
  one (certified_pair (j:=16950) (d:=87) p4597653547 p4597653721 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4447 : Nat.Prime 4447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p71153 : Nat.Prime 71153 :=
  certified_prime (a:=3) (f:=[(2, 4), (4447, 1)]) (.cons p2 (.cons p4447 .nil)) (by decide +kernel)
private theorem p996143 : Nat.Prime 996143 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71153, 1)]) (.cons p2 (.cons p7 (.cons p71153 .nil))) (by decide +kernel)
private theorem p4598196089 : Nat.Prime 4598196089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (577, 1), (996143, 1)]) (.cons p2 (.cons p577 (.cons p996143 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p4157501 : Nat.Prime 4157501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 4), (1663, 1)]) (.cons p2 (.cons p5 (.cons p1663 .nil))) (by decide +kernel)
private theorem p4598196107 : Nat.Prime 4598196107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (79, 1), (4157501, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p4157501 .nil)))) (by decide +kernel)
private theorem row16951 : Covered 16951 16952 :=
  one (certified_pair (j:=16951) (d:=9) p4598196089 p4598196107 (by decide +kernel))
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15199 : Nat.Prime 15199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 .nil)))) (by decide +kernel)
private theorem p638359 : Nat.Prime 638359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (15199, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p15199 .nil)))) (by decide +kernel)
private theorem p4598738237 : Nat.Prime 4598738237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1801, 1), (638359, 1)]) (.cons p2 (.cons p1801 (.cons p638359 .nil))) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p20389 : Nat.Prime 20389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p1699 .nil))) (by decide +kernel)
private theorem p4598738951 : Nat.Prime 4598738951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (13, 1), (347, 1), (20389, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p347 (.cons p20389 .nil))))) (by decide +kernel)
private theorem row16952 : Covered 16952 16953 :=
  one (certified_pair (j:=16952) (d:=357) p4598738237 p4598738951 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p91813 : Nat.Prime 91813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1093, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1093 .nil)))) (by decide +kernel)
private theorem p4599280423 : Nat.Prime 4599280423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (11, 2), (23, 1), (91813, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p91813 .nil))))) (by decide +kernel)
private theorem p4599281821 : Nat.Prime 4599281821 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (47, 1), (151, 1), (1543, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p151 (.cons p1543 .nil))))))) (by decide +kernel)
private theorem row16953 : Covered 16953 16954 :=
  one (certified_pair (j:=16953) (d:=699) p4599280423 p4599281821 (by decide +kernel))
private theorem p2731 : Nat.Prime 2731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p16843 : Nat.Prime 16843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p401 .nil)))) (by decide +kernel)
private theorem p4599823301 : Nat.Prime 4599823301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (2731, 1), (16843, 1)]) (.cons p2 (.cons p5 (.cons p2731 (.cons p16843 .nil)))) (by decide +kernel)
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p426779 : Nat.Prime 426779 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (1021, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p4599824063 : Nat.Prime 4599824063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (317, 1), (426779, 1)]) (.cons p2 (.cons p17 (.cons p317 (.cons p426779 .nil)))) (by decide +kernel)
private theorem row16954 : Covered 16954 16955 :=
  one (certified_pair (j:=16954) (d:=381) p4599823301 p4599824063 (by decide +kernel))
private theorem p1559 : Nat.Prime 1559 :=
  certified_prime (a:=19) (f:=[(2, 1), (19, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p41 .nil))) (by decide +kernel)
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p56747 : Nat.Prime 56747 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (1669, 1)]) (.cons p2 (.cons p17 (.cons p1669 .nil))) (by decide +kernel)
private theorem p4600365797 : Nat.Prime 4600365797 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (13, 1), (1559, 1), (56747, 1)]) (.cons p2 (.cons p13 (.cons p1559 (.cons p56747 .nil)))) (by decide +kernel)
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p2628781 : Nat.Prime 2628781 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p569 .nil)))))) (by decide +kernel)
private theorem p4600366751 : Nat.Prime 4600366751 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 3), (7, 1), (2628781, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2628781 .nil)))) (by decide +kernel)
private theorem row16955 : Covered 16955 16956 :=
  one (certified_pair (j:=16955) (d:=477) p4600365797 p4600366751 (by decide +kernel))
private theorem p7639 : Nat.Prime 7639 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4600908589 : Nat.Prime 4600908589 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (53, 1), (947, 1), (7639, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p947 (.cons p7639 .nil))))) (by decide +kernel)
private theorem p24251 : Nat.Prime 24251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p485021 : Nat.Prime 485021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (24251, 1)]) (.cons p2 (.cons p5 (.cons p24251 .nil))) (by decide +kernel)
private theorem p4600909207 : Nat.Prime 4600909207 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (17, 1), (31, 1), (485021, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p485021 .nil))))) (by decide +kernel)
private theorem row16956 : Covered 16956 16957 :=
  one (certified_pair (j:=16956) (d:=309) p4600908589 p4600909207 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p50989 : Nat.Prime 50989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p607 .nil)))) (by decide +kernel)
private theorem p4601451317 : Nat.Prime 4601451317 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (11, 1), (293, 1), (50989, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p293 (.cons p50989 .nil))))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p62207 : Nat.Prime 62207 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1637, 1)]) (.cons p2 (.cons p19 (.cons p1637 .nil))) (by decide +kernel)
private theorem p4601451791 : Nat.Prime 4601451791 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 1), (13, 1), (569, 1), (62207, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p569 (.cons p62207 .nil))))) (by decide +kernel)
private theorem row16957 : Covered 16957 16958 :=
  one (certified_pair (j:=16957) (d:=237) p4601451317 p4601451791 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p1030451 : Nat.Prime 1030451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (37, 1), (557, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p557 .nil)))) (by decide +kernel)
private theorem p4601994167 : Nat.Prime 4601994167 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (29, 1), (1030451, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 (.cons p1030451 .nil))))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p352481 : Nat.Prime 352481 :=
  certified_prime (a:=7) (f:=[(2, 5), (5, 1), (2203, 1)]) (.cons p2 (.cons p5 (.cons p2203 .nil))) (by decide +kernel)
private theorem p2114887 : Nat.Prime 2114887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (352481, 1)]) (.cons p2 (.cons p3 (.cons p352481 .nil))) (by decide +kernel)
private theorem p33838193 : Nat.Prime 33838193 :=
  certified_prime (a:=3) (f:=[(2, 4), (2114887, 1)]) (.cons p2 (.cons p2114887 .nil)) (by decide +kernel)
private theorem p67676387 : Nat.Prime 67676387 :=
  certified_prime (a:=2) (f:=[(2, 1), (33838193, 1)]) (.cons p2 (.cons p33838193 .nil)) (by decide +kernel)
private theorem p4601994317 : Nat.Prime 4601994317 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (67676387, 1)]) (.cons p2 (.cons p17 (.cons p67676387 .nil))) (by decide +kernel)
private theorem row16958 : Covered 16958 16959 :=
  one (certified_pair (j:=16958) (d:=75) p4601994167 p4601994317 (by decide +kernel))
private theorem p33791 : Nat.Prime 33791 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4602536947 : Nat.Prime 4602536947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (47, 1), (33791, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p47 (.cons p33791 .nil)))))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p96757 : Nat.Prime 96757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p733 .nil)))) (by decide +kernel)
private theorem p4602536977 : Nat.Prime 4602536977 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (991, 1), (96757, 1)]) (.cons p2 (.cons p3 (.cons p991 (.cons p96757 .nil)))) (by decide +kernel)
private theorem row16959 : Covered 16959 16960 :=
  one (certified_pair (j:=16959) (d:=15) p4602536947 p4602536977 (by decide +kernel))
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p372719 : Nat.Prime 372719 :=
  certified_prime (a:=7) (f:=[(2, 1), (157, 1), (1187, 1)]) (.cons p2 (.cons p157 (.cons p1187 .nil))) (by decide +kernel)
private theorem p4603079651 : Nat.Prime 4603079651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (13, 1), (19, 1), (372719, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p372719 .nil))))) (by decide +kernel)
private theorem p4943 : Nat.Prime 4943 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (353, 1)]) (.cons p2 (.cons p7 (.cons p353 .nil))) (by decide +kernel)
private theorem p29101 : Nat.Prime 29101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 .nil)))) (by decide +kernel)
private theorem p4603079777 : Nat.Prime 4603079777 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (4943, 1), (29101, 1)]) (.cons p2 (.cons p4943 (.cons p29101 .nil))) (by decide +kernel)
private theorem row16960 : Covered 16960 16961 :=
  one (certified_pair (j:=16960) (d:=63) p4603079651 p4603079777 (by decide +kernel))
private theorem p3719 : Nat.Prime 3719 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (13, 2)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p29753 : Nat.Prime 29753 :=
  certified_prime (a:=3) (f:=[(2, 3), (3719, 1)]) (.cons p2 (.cons p3719 .nil)) (by decide +kernel)
private theorem p164415079 : Nat.Prime 164415079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (307, 1), (29753, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p29753 .nil)))) (by decide +kernel)
private theorem p4603622213 : Nat.Prime 4603622213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (164415079, 1)]) (.cons p2 (.cons p7 (.cons p164415079 .nil))) (by decide +kernel)
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p11149 : Nat.Prime 11149 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p929 .nil))) (by decide +kernel)
private theorem p4603622783 : Nat.Prime 4603622783 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (137, 2), (11149, 1)]) (.cons p2 (.cons p11 (.cons p137 (.cons p11149 .nil)))) (by decide +kernel)
private theorem row16961 : Covered 16961 16962 :=
  one (certified_pair (j:=16961) (d:=285) p4603622213 p4603622783 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p12180331 : Nat.Prime 12180331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (19, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p419 .nil)))))) (by decide +kernel)
private theorem p4604165119 : Nat.Prime 4604165119 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (12180331, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p12180331 .nil)))) (by decide +kernel)
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p120163 : Nat.Prime 120163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2861 .nil)))) (by decide +kernel)
private theorem p4604165509 : Nat.Prime 4604165509 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (103, 1), (120163, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p103 (.cons p120163 .nil))))) (by decide +kernel)
private theorem row16962 : Covered 16962 16963 :=
  one (certified_pair (j:=16962) (d:=195) p4604165119 p4604165509 (by decide +kernel))
private theorem p117563 : Nat.Prime 117563 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (1367, 1)]) (.cons p2 (.cons p43 (.cons p1367 .nil))) (by decide +kernel)
private theorem p71948557 : Nat.Prime 71948557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (117563, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p117563 .nil)))) (by decide +kernel)
private theorem p287794229 : Nat.Prime 287794229 :=
  certified_prime (a:=2) (f:=[(2, 2), (71948557, 1)]) (.cons p2 (.cons p71948557 .nil)) (by decide +kernel)
private theorem p575588459 : Nat.Prime 575588459 :=
  certified_prime (a:=2) (f:=[(2, 1), (287794229, 1)]) (.cons p2 (.cons p287794229 .nil)) (by decide +kernel)
private theorem p4604707673 : Nat.Prime 4604707673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (575588459, 1)]) (.cons p2 (.cons p575588459 .nil)) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p92094173 : Nat.Prime 92094173 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (139, 1), (2269, 1)]) (.cons p2 (.cons p73 (.cons p139 (.cons p2269 .nil)))) (by decide +kernel)
private theorem p4604708651 : Nat.Prime 4604708651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (92094173, 1)]) (.cons p2 (.cons p5 (.cons p92094173 .nil))) (by decide +kernel)
private theorem row16963 : Covered 16963 16964 :=
  one (certified_pair (j:=16963) (d:=489) p4604707673 p4604708651 (by decide +kernel))
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p17573 : Nat.Prime 17573 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (191, 1)]) (.cons p2 (.cons p23 (.cons p191 .nil))) (by decide +kernel)
private theorem p4605250673 : Nat.Prime 4605250673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (1489, 1), (17573, 1)]) (.cons p2 (.cons p11 (.cons p1489 (.cons p17573 .nil)))) (by decide +kernel)
private theorem p2389 : Nat.Prime 2389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p199 .nil))) (by decide +kernel)
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p4605251411 : Nat.Prime 4605251411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (2389, 1), (4483, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p2389 (.cons p4483 .nil))))) (by decide +kernel)
private theorem row16964 : Covered 16964 16965 :=
  one (certified_pair (j:=16964) (d:=369) p4605250673 p4605251411 (by decide +kernel))
private theorem p3643 : Nat.Prime 3643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p633883 : Nat.Prime 633883 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (3643, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p3643 .nil)))) (by decide +kernel)
private theorem p4605793879 : Nat.Prime 4605793879 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (173, 1), (633883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 (.cons p633883 .nil))))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p4605794029 : Nat.Prime 4605794029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (19, 1), (107, 1), (1907, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p107 (.cons p1907 .nil)))))) (by decide +kernel)
private theorem row16965 : Covered 16965 16966 :=
  one (certified_pair (j:=16965) (d:=75) p4605793879 p4605794029 (by decide +kernel))
private theorem p7841 : Nat.Prime 7841 :=
  certified_prime (a:=12) (f:=[(2, 5), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p20981 : Nat.Prime 20981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1049, 1)]) (.cons p2 (.cons p5 (.cons p1049 .nil))) (by decide +kernel)
private theorem p4606336589 : Nat.Prime 4606336589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (7841, 1), (20981, 1)]) (.cons p2 (.cons p7 (.cons p7841 (.cons p20981 .nil)))) (by decide +kernel)
private theorem p3329 : Nat.Prime 3329 :=
  certified_prime (a:=3) (f:=[(2, 8), (13, 1)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p26633 : Nat.Prime 26633 :=
  certified_prime (a:=3) (f:=[(2, 3), (3329, 1)]) (.cons p2 (.cons p3329 .nil)) (by decide +kernel)
private theorem p79419607 : Nat.Prime 79419607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (71, 1), (26633, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 (.cons p26633 .nil))))) (by decide +kernel)
private theorem p4606337207 : Nat.Prime 4606337207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (79419607, 1)]) (.cons p2 (.cons p29 (.cons p79419607 .nil))) (by decide +kernel)
private theorem row16966 : Covered 16966 16967 :=
  one (certified_pair (j:=16966) (d:=309) p4606336589 p4606337207 (by decide +kernel))
private theorem p21751 : Nat.Prime 21751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p261013 : Nat.Prime 261013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (21751, 1)]) (.cons p2 (.cons p3 (.cons p21751 .nil))) (by decide +kernel)
private theorem p4606879451 : Nat.Prime 4606879451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (353, 1), (261013, 1)]) (.cons p2 (.cons p5 (.cons p353 (.cons p261013 .nil)))) (by decide +kernel)
private theorem p1297 : Nat.Prime 1297 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p238649 : Nat.Prime 238649 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (1297, 1)]) (.cons p2 (.cons p23 (.cons p1297 .nil))) (by decide +kernel)
private theorem p4606880297 : Nat.Prime 4606880297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (127, 1), (238649, 1)]) (.cons p2 (.cons p19 (.cons p127 (.cons p238649 .nil)))) (by decide +kernel)
private theorem row16967 : Covered 16967 16968 :=
  one (certified_pair (j:=16967) (d:=423) p4606879451 p4606880297 (by decide +kernel))
private theorem p9277 : Nat.Prime 9277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p773 .nil))) (by decide +kernel)
private theorem p4607422051 : Nat.Prime 4607422051 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (11, 1), (43, 1), (9277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p43 (.cons p9277 .nil))))))) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p24919 : Nat.Prime 24919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4153, 1)]) (.cons p2 (.cons p3 (.cons p4153 .nil))) (by decide +kernel)
private theorem p15997999 : Nat.Prime 15997999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (107, 1), (24919, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p24919 .nil)))) (by decide +kernel)
private theorem p4607423713 : Nat.Prime 4607423713 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 2), (15997999, 1)]) (.cons p2 (.cons p3 (.cons p15997999 .nil))) (by decide +kernel)
private theorem row16968 : Covered 16968 16969 :=
  one (certified_pair (j:=16968) (d:=831) p4607422051 p4607423713 (by decide +kernel))
private theorem p52249 : Nat.Prime 52249 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (7, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p311 .nil)))) (by decide +kernel)
private theorem p208997 : Nat.Prime 208997 :=
  certified_prime (a:=2) (f:=[(2, 2), (52249, 1)]) (.cons p2 (.cons p52249 .nil)) (by decide +kernel)
private theorem p177229457 : Nat.Prime 177229457 :=
  certified_prime (a:=3) (f:=[(2, 4), (53, 1), (208997, 1)]) (.cons p2 (.cons p53 (.cons p208997 .nil))) (by decide +kernel)
private theorem p4607965883 : Nat.Prime 4607965883 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (177229457, 1)]) (.cons p2 (.cons p13 (.cons p177229457 .nil))) (by decide +kernel)
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p8861473 : Nat.Prime 8861473 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (29, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p4607965961 : Nat.Prime 4607965961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (13, 1), (8861473, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p8861473 .nil)))) (by decide +kernel)
private theorem row16969 : Covered 16969 16970 :=
  one (certified_pair (j:=16969) (d:=39) p4607965883 p4607965961 (by decide +kernel))
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p27481 : Nat.Prime 27481 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p4608508739 : Nat.Prime 4608508739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (191, 1), (439, 1), (27481, 1)]) (.cons p2 (.cons p191 (.cons p439 (.cons p27481 .nil)))) (by decide +kernel)
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 :=
  certified_prime (a:=2) (f:=[(2, 1), (4793, 1)]) (.cons p2 (.cons p4793 .nil)) (by decide +kernel)
private theorem p4608509249 : Nat.Prime 4608509249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (29, 1), (37, 1), (9587, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p37 (.cons p9587 .nil))))) (by decide +kernel)
private theorem row16970 : Covered 16970 16971 :=
  one (certified_pair (j:=16970) (d:=255) p4608508739 p4608509249 (by decide +kernel))
private theorem p2267 : Nat.Prime 2267 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p11 (.cons p103 .nil))) (by decide +kernel)
private theorem p338851 : Nat.Prime 338851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p251 .nil)))) (by decide +kernel)
private theorem p4609051303 : Nat.Prime 4609051303 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (2267, 1), (338851, 1)]) (.cons p2 (.cons p3 (.cons p2267 (.cons p338851 .nil)))) (by decide +kernel)
private theorem p5657 : Nat.Prime 5657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (101, 1)]) (.cons p2 (.cons p7 (.cons p101 .nil))) (by decide +kernel)
private theorem p5566489 : Nat.Prime 5566489 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (41, 1), (5657, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p5657 .nil)))) (by decide +kernel)
private theorem p4609052893 : Nat.Prime 4609052893 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (5566489, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5566489 .nil)))) (by decide +kernel)
private theorem row16971 : Covered 16971 16972 :=
  one (certified_pair (j:=16971) (d:=795) p4609051303 p4609052893 (by decide +kernel))
private theorem p566707 : Nat.Prime 566707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (103, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 (.cons p131 .nil))))) (by decide +kernel)
private theorem p4609594739 : Nat.Prime 4609594739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (83, 1), (566707, 1)]) (.cons p2 (.cons p7 (.cons p83 (.cons p566707 .nil)))) (by decide +kernel)
private theorem p288099733 : Nat.Prime 288099733 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (53, 1), (67, 1), (6761, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p67 (.cons p6761 .nil))))) (by decide +kernel)
private theorem p4609595729 : Nat.Prime 4609595729 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (288099733, 1)]) (.cons p2 (.cons p288099733 .nil)) (by decide +kernel)
private theorem row16972 : Covered 16972 16973 :=
  one (certified_pair (j:=16972) (d:=495) p4609594739 p4609595729 (by decide +kernel))
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p1151383 : Nat.Prime 1151383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (127, 1), (1511, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p1511 .nil)))) (by decide +kernel)
private theorem p329295539 : Nat.Prime 329295539 :=
  certified_prime (a:=6) (f:=[(2, 1), (11, 1), (13, 1), (1151383, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1151383 .nil)))) (by decide +kernel)
private theorem p4610137547 : Nat.Prime 4610137547 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (329295539, 1)]) (.cons p2 (.cons p7 (.cons p329295539 .nil))) (by decide +kernel)
private theorem p2014921 : Nat.Prime 2014921 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p193 .nil))))) (by decide +kernel)
private theorem p576267407 : Nat.Prime 576267407 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (2014921, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p2014921 .nil)))) (by decide +kernel)
private theorem p4610139257 : Nat.Prime 4610139257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (576267407, 1)]) (.cons p2 (.cons p576267407 .nil)) (by decide +kernel)
private theorem row16973 : Covered 16973 16974 :=
  one (certified_pair (j:=16973) (d:=855) p4610137547 p4610139257 (by decide +kernel))
private theorem p45202753 : Nat.Prime 45202753 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (7, 1), (37, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 (.cons p101 .nil))))) (by decide +kernel)
private theorem p4610680807 : Nat.Prime 4610680807 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (45202753, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p45202753 .nil)))) (by decide +kernel)
private theorem p129499 : Nat.Prime 129499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (113, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p191 .nil)))) (by decide +kernel)
private theorem p4610682397 : Nat.Prime 4610682397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (43, 1), (129499, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p43 (.cons p129499 .nil))))) (by decide +kernel)
private theorem row16974 : Covered 16974 16975 :=
  one (certified_pair (j:=16974) (d:=795) p4610680807 p4610682397 (by decide +kernel))
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p312583 : Nat.Prime 312583 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (59, 1), (883, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p883 .nil)))) (by decide +kernel)
private theorem p4611224417 : Nat.Prime 4611224417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (461, 1), (312583, 1)]) (.cons p2 (.cons p461 (.cons p312583 .nil))) (by decide +kernel)
private theorem p348017 : Nat.Prime 348017 :=
  certified_prime (a:=3) (f:=[(2, 4), (21751, 1)]) (.cons p2 (.cons p21751 .nil)) (by decide +kernel)
private theorem p4611225251 : Nat.Prime 4611225251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (53, 1), (348017, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p348017 .nil)))) (by decide +kernel)
private theorem row16975 : Covered 16975 16976 :=
  one (certified_pair (j:=16975) (d:=417) p4611224417 p4611225251 (by decide +kernel))
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p172351 : Nat.Prime 172351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p4611768059 : Nat.Prime 4611768059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (787, 1), (172351, 1)]) (.cons p2 (.cons p17 (.cons p787 (.cons p172351 .nil)))) (by decide +kernel)
private theorem p3868933 : Nat.Prime 3868933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (71, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p71 (.cons p239 .nil))))) (by decide +kernel)
private theorem p4611768137 : Nat.Prime 4611768137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (149, 1), (3868933, 1)]) (.cons p2 (.cons p149 (.cons p3868933 .nil))) (by decide +kernel)
private theorem row16976 : Covered 16976 16977 :=
  one (certified_pair (j:=16976) (d:=39) p4611768059 p4611768137 (by decide +kernel))
private theorem p305047 : Nat.Prime 305047 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (7, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 .nil)))) (by decide +kernel)
private theorem p9151411 : Nat.Prime 9151411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (305047, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p305047 .nil)))) (by decide +kernel)
private theorem p54908467 : Nat.Prime 54908467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (9151411, 1)]) (.cons p2 (.cons p3 (.cons p9151411 .nil))) (by decide +kernel)
private theorem p4612311229 : Nat.Prime 4612311229 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (54908467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p54908467 .nil)))) (by decide +kernel)
private theorem p3163451 : Nat.Prime 3163451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (151, 1), (419, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p419 .nil)))) (by decide +kernel)
private theorem p4612311559 : Nat.Prime 4612311559 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 6), (3163451, 1)]) (.cons p2 (.cons p3 (.cons p3163451 .nil))) (by decide +kernel)
private theorem row16977 : Covered 16977 16978 :=
  one (certified_pair (j:=16977) (d:=165) p4612311229 p4612311559 (by decide +kernel))
private theorem p93001 : Nat.Prime 93001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 3), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p930011 : Nat.Prime 930011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (93001, 1)]) (.cons p2 (.cons p5 (.cons p93001 .nil))) (by decide +kernel)
private theorem p57660683 : Nat.Prime 57660683 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (930011, 1)]) (.cons p2 (.cons p31 (.cons p930011 .nil))) (by decide +kernel)
private theorem p4612854641 : Nat.Prime 4612854641 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (57660683, 1)]) (.cons p2 (.cons p5 (.cons p57660683 .nil))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p6689 : Nat.Prime 6689 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p4612854803 : Nat.Prime 4612854803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (499, 1), (691, 1), (6689, 1)]) (.cons p2 (.cons p499 (.cons p691 (.cons p6689 .nil)))) (by decide +kernel)
private theorem row16978 : Covered 16978 16979 :=
  one (certified_pair (j:=16978) (d:=81) p4612854641 p4612854803 (by decide +kernel))
private theorem p52289 : Nat.Prime 52289 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1), (43, 1)]) (.cons p2 (.cons p19 (.cons p43 .nil))) (by decide +kernel)
private theorem p104579 : Nat.Prime 104579 :=
  certified_prime (a:=2) (f:=[(2, 1), (52289, 1)]) (.cons p2 (.cons p52289 .nil)) (by decide +kernel)
private theorem p4613398007 : Nat.Prime 4613398007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (137, 1), (104579, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p137 (.cons p104579 .nil))))) (by decide +kernel)
private theorem p5659 : Nat.Prime 5659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p41 .nil)))) (by decide +kernel)
private theorem p17474993 : Nat.Prime 17474993 :=
  certified_prime (a:=3) (f:=[(2, 4), (193, 1), (5659, 1)]) (.cons p2 (.cons p193 (.cons p5659 .nil))) (by decide +kernel)
private theorem p1153349539 : Nat.Prime 1153349539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17474993, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17474993 .nil)))) (by decide +kernel)
private theorem p4613398157 : Nat.Prime 4613398157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1153349539, 1)]) (.cons p2 (.cons p1153349539 .nil)) (by decide +kernel)
private theorem row16979 : Covered 16979 16980 :=
  one (certified_pair (j:=16979) (d:=75) p4613398007 p4613398157 (by decide +kernel))
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p16573 : Nat.Prime 16573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p265169 : Nat.Prime 265169 :=
  certified_prime (a:=3) (f:=[(2, 4), (16573, 1)]) (.cons p2 (.cons p16573 .nil)) (by decide +kernel)
private theorem p13258451 : Nat.Prime 13258451 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (265169, 1)]) (.cons p2 (.cons p5 (.cons p265169 .nil))) (by decide +kernel)
private theorem p4613940949 : Nat.Prime 4613940949 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (29, 1), (13258451, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p13258451 .nil)))) (by decide +kernel)
private theorem p7919 : Nat.Prime 7919 :=
  certified_prime (a:=7) (f:=[(2, 1), (37, 1), (107, 1)]) (.cons p2 (.cons p37 (.cons p107 .nil))) (by decide +kernel)
private theorem p32369 : Nat.Prime 32369 :=
  certified_prime (a:=6) (f:=[(2, 4), (7, 1), (17, 2)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p4613941999 : Nat.Prime 4613941999 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (7919, 1), (32369, 1)]) (.cons p2 (.cons p3 (.cons p7919 (.cons p32369 .nil)))) (by decide +kernel)
private theorem row16980 : Covered 16980 16981 :=
  one (certified_pair (j:=16980) (d:=525) p4613940949 p4613941999 (by decide +kernel))
private theorem p3169289 : Nat.Prime 3169289 :=
  certified_prime (a:=3) (f:=[(2, 3), (421, 1), (941, 1)]) (.cons p2 (.cons p421 (.cons p941 .nil))) (by decide +kernel)
private theorem p576810599 : Nat.Prime 576810599 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (3169289, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p3169289 .nil)))) (by decide +kernel)
private theorem p4614484793 : Nat.Prime 4614484793 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (576810599, 1)]) (.cons p2 (.cons p576810599 .nil)) (by decide +kernel)
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p3137 : Nat.Prime 3137 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p25097 : Nat.Prime 25097 :=
  certified_prime (a:=3) (f:=[(2, 3), (3137, 1)]) (.cons p2 (.cons p3137 .nil)) (by decide +kernel)
private theorem p4614485003 : Nat.Prime 4614485003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (149, 1), (617, 1), (25097, 1)]) (.cons p2 (.cons p149 (.cons p617 (.cons p25097 .nil)))) (by decide +kernel)
private theorem row16981 : Covered 16981 16982 :=
  one (certified_pair (j:=16981) (d:=105) p4614484793 p4614485003 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p89923 : Nat.Prime 89923 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (2141, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2141 .nil)))) (by decide +kernel)
private theorem p4615028207 : Nat.Prime 4615028207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (67, 1), (383, 1), (89923, 1)]) (.cons p2 (.cons p67 (.cons p383 (.cons p89923 .nil)))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p4615028501 : Nat.Prime 4615028501 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 3), (37, 1), (313, 1), (797, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p313 (.cons p797 .nil))))) (by decide +kernel)
private theorem row16982 : Covered 16982 16983 :=
  one (certified_pair (j:=16982) (d:=147) p4615028207 p4615028501 (by decide +kernel))
private theorem p25943 : Nat.Prime 25943 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4615571017 : Nat.Prime 4615571017 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (353, 1), (25943, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p353 (.cons p25943 .nil))))) (by decide +kernel)
private theorem p5861 : Nat.Prime 5861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p131251 : Nat.Prime 131251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 5), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4615572667 : Nat.Prime 4615572667 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5861, 1), (131251, 1)]) (.cons p2 (.cons p3 (.cons p5861 (.cons p131251 .nil)))) (by decide +kernel)
private theorem row16983 : Covered 16983 16984 :=
  one (certified_pair (j:=16983) (d:=825) p4615571017 p4615572667 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1451 : Nat.Prime 1451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p26119 : Nat.Prime 26119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1451, 1)]) (.cons p2 (.cons p3 (.cons p1451 .nil))) (by decide +kernel)
private theorem p4616115347 : Nat.Prime 4616115347 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (97, 1), (911, 1), (26119, 1)]) (.cons p2 (.cons p97 (.cons p911 (.cons p26119 .nil)))) (by decide +kernel)
private theorem p288507211 : Nat.Prime 288507211 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (43, 1), (79, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p43 (.cons p79 (.cons p149 .nil))))))) (by decide +kernel)
private theorem p4616115377 : Nat.Prime 4616115377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (288507211, 1)]) (.cons p2 (.cons p288507211 .nil)) (by decide +kernel)
private theorem row16984 : Covered 16984 16985 :=
  one (certified_pair (j:=16984) (d:=15) p4616115347 p4616115377 (by decide +kernel))
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6789203 : Nat.Prime 6789203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (337, 1), (1439, 1)]) (.cons p2 (.cons p7 (.cons p337 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p4616658041 : Nat.Prime 4616658041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (6789203, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p6789203 .nil)))) (by decide +kernel)
private theorem p13217 : Nat.Prime 13217 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p317209 : Nat.Prime 317209 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (13217, 1)]) (.cons p2 (.cons p3 (.cons p13217 .nil))) (by decide +kernel)
private theorem p4616659787 : Nat.Prime 4616659787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (383, 1), (317209, 1)]) (.cons p2 (.cons p19 (.cons p383 (.cons p317209 .nil)))) (by decide +kernel)
private theorem row16985 : Covered 16985 16986 :=
  one (certified_pair (j:=16985) (d:=873) p4616658041 p4616659787 (by decide +kernel))
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p143249 : Nat.Prime 143249 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1279, 1)]) (.cons p2 (.cons p7 (.cons p1279 .nil))) (by decide +kernel)
private theorem p9740933 : Nat.Prime 9740933 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (143249, 1)]) (.cons p2 (.cons p17 (.cons p143249 .nil))) (by decide +kernel)
private theorem p4617202243 : Nat.Prime 4617202243 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (9740933, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p9740933 .nil)))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p1051 : Nat.Prime 1051 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4617202753 : Nat.Prime 4617202753 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (3, 2), (29, 1), (263, 1), (1051, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p263 (.cons p1051 .nil))))) (by decide +kernel)
private theorem row16986 : Covered 16986 16987 :=
  one (certified_pair (j:=16986) (d:=255) p4617202243 p4617202753 (by decide +kernel))
private theorem p3529 : Nat.Prime 3529 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p654257 : Nat.Prime 654257 :=
  certified_prime (a:=3) (f:=[(2, 4), (103, 1), (397, 1)]) (.cons p2 (.cons p103 (.cons p397 .nil))) (by decide +kernel)
private theorem p4617745907 : Nat.Prime 4617745907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3529, 1), (654257, 1)]) (.cons p2 (.cons p3529 (.cons p654257 .nil))) (by decide +kernel)
private theorem p4603 : Nat.Prime 4603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p276181 : Nat.Prime 276181 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (4603, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4603 .nil)))) (by decide +kernel)
private theorem p4617746321 : Nat.Prime 4617746321 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (19, 1), (276181, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 (.cons p276181 .nil))))) (by decide +kernel)
private theorem row16987 : Covered 16987 16988 :=
  one (certified_pair (j:=16987) (d:=207) p4617745907 p4617746321 (by decide +kernel))
private theorem p11887 : Nat.Prime 11887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem p4618289693 : Nat.Prime 4618289693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (23, 1), (41, 1), (103, 1), (11887, 1)]) (.cons p2 (.cons p23 (.cons p41 (.cons p103 (.cons p11887 .nil))))) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p260773 : Nat.Prime 260773 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (701, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p701 .nil)))) (by decide +kernel)
private theorem p4618289831 : Nat.Prime 4618289831 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (23, 1), (260773, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p23 (.cons p260773 .nil)))))) (by decide +kernel)
private theorem row16988 : Covered 16988 16989 :=
  one (certified_pair (j:=16988) (d:=69) p4618289693 p4618289831 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p91961 : Nat.Prime 91961 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (11, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4618833187 : Nat.Prime 4618833187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (761, 1), (91961, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p761 (.cons p91961 .nil))))) (by decide +kernel)
private theorem p67103 : Nat.Prime 67103 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4793, 1)]) (.cons p2 (.cons p7 (.cons p4793 .nil))) (by decide +kernel)
private theorem p4618833697 : Nat.Prime 4618833697 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 5), (3, 2), (239, 1), (67103, 1)]) (.cons p2 (.cons p3 (.cons p239 (.cons p67103 .nil)))) (by decide +kernel)
private theorem row16989 : Covered 16989 16990 :=
  one (certified_pair (j:=16989) (d:=255) p4618833187 p4618833697 (by decide +kernel))
private theorem p99577 : Nat.Prime 99577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p4619377031 : Nat.Prime 4619377031 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (4639, 1), (99577, 1)]) (.cons p2 (.cons p5 (.cons p4639 (.cons p99577 .nil)))) (by decide +kernel)
private theorem p16979 : Nat.Prime 16979 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (653, 1)]) (.cons p2 (.cons p13 (.cons p653 .nil))) (by decide +kernel)
private theorem p1765817 : Nat.Prime 1765817 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (16979, 1)]) (.cons p2 (.cons p13 (.cons p16979 .nil))) (by decide +kernel)
private theorem p1154844319 : Nat.Prime 1154844319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (1765817, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1765817 .nil)))) (by decide +kernel)
private theorem p4619377277 : Nat.Prime 4619377277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1154844319, 1)]) (.cons p2 (.cons p1154844319 .nil)) (by decide +kernel)
private theorem row16990 : Covered 16990 16991 :=
  one (certified_pair (j:=16990) (d:=123) p4619377031 p4619377277 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p4619920517 : Nat.Prime 4619920517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (43, 1), (193, 1), (4799, 1)]) (.cons p2 (.cons p29 (.cons p43 (.cons p193 (.cons p4799 .nil))))) (by decide +kernel)
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p5303 : Nat.Prime 5303 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (241, 1)]) (.cons p2 (.cons p11 (.cons p241 .nil))) (by decide +kernel)
private theorem p10607 : Nat.Prime 10607 :=
  certified_prime (a:=5) (f:=[(2, 1), (5303, 1)]) (.cons p2 (.cons p5303 .nil)) (by decide +kernel)
private theorem p4619921279 : Nat.Prime 4619921279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (53, 1), (587, 1), (10607, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p587 (.cons p10607 .nil))))) (by decide +kernel)
private theorem row16991 : Covered 16991 16992 :=
  one (certified_pair (j:=16991) (d:=381) p4619920517 p4619921279 (by decide +kernel))
private theorem p25841 : Nat.Prime 25841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p51683 : Nat.Prime 51683 :=
  certified_prime (a:=2) (f:=[(2, 1), (25841, 1)]) (.cons p2 (.cons p25841 .nil)) (by decide +kernel)
private theorem p1033661 : Nat.Prime 1033661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (51683, 1)]) (.cons p2 (.cons p5 (.cons p51683 .nil))) (by decide +kernel)
private theorem p4620464671 : Nat.Prime 4620464671 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (149, 1), (1033661, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p1033661 .nil))))) (by decide +kernel)
private theorem p11329 : Nat.Prime 11329 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4620464677 : Nat.Prime 4620464677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (11329, 2)]) (.cons p2 (.cons p3 (.cons p11329 .nil))) (by decide +kernel)
private theorem row16992 : Covered 16992 16993 :=
  one (certified_pair (j:=16992) (d:=3) p4620464671 p4620464677 (by decide +kernel))
private theorem p2953 : Nat.Prime 2953 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p5839 : Nat.Prime 5839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 .nil)))) (by decide +kernel)
private theorem p4621007957 : Nat.Prime 4621007957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (2953, 1), (5839, 1)]) (.cons p2 (.cons p67 (.cons p2953 (.cons p5839 .nil)))) (by decide +kernel)
private theorem p30109 : Nat.Prime 30109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p193 .nil)))) (by decide +kernel)
private theorem p37877123 : Nat.Prime 37877123 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1), (30109, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p30109 .nil)))) (by decide +kernel)
private theorem p4621009007 : Nat.Prime 4621009007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (61, 1), (37877123, 1)]) (.cons p2 (.cons p61 (.cons p37877123 .nil))) (by decide +kernel)
private theorem row16993 : Covered 16993 16994 :=
  one (certified_pair (j:=16993) (d:=525) p4621007957 p4621009007 (by decide +kernel))
private theorem p4621552307 : Nat.Prime 4621552307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (71, 1), (89, 1), (439, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p71 (.cons p89 (.cons p439 .nil)))))) (by decide +kernel)
private theorem p288847021 : Nat.Prime 288847021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (103, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p103 (.cons p607 .nil))))))) (by decide +kernel)
private theorem p4621552337 : Nat.Prime 4621552337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (288847021, 1)]) (.cons p2 (.cons p288847021 .nil)) (by decide +kernel)
private theorem row16994 : Covered 16994 16995 :=
  one (certified_pair (j:=16994) (d:=15) p4621552307 p4621552337 (by decide +kernel))
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p7860707 : Nat.Prime 7860707 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (277, 1), (2027, 1)]) (.cons p2 (.cons p7 (.cons p277 (.cons p2027 .nil)))) (by decide +kernel)
private theorem p4622095717 : Nat.Prime 4622095717 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 2), (7860707, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p7860707 .nil)))) (by decide +kernel)
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p22073 : Nat.Prime 22073 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p441461 : Nat.Prime 441461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (22073, 1)]) (.cons p2 (.cons p5 (.cons p22073 .nil))) (by decide +kernel)
private theorem p4622096671 : Nat.Prime 4622096671 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (349, 1), (441461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p349 (.cons p441461 .nil))))) (by decide +kernel)
private theorem row16995 : Covered 16995 16996 :=
  one (certified_pair (j:=16995) (d:=477) p4622095717 p4622096671 (by decide +kernel))
private theorem p6997 : Nat.Prime 6997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2309011 : Nat.Prime 2309011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (6997, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p6997 .nil))))) (by decide +kernel)
private theorem p4622640023 : Nat.Prime 4622640023 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1), (2309011, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p2309011 .nil))))) (by decide +kernel)
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1155660043 : Nat.Prime 1155660043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (643, 1), (4219, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p643 (.cons p4219 .nil))))) (by decide +kernel)
private theorem p4622640173 : Nat.Prime 4622640173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1155660043, 1)]) (.cons p2 (.cons p1155660043 .nil)) (by decide +kernel)
private theorem row16996 : Covered 16996 16997 :=
  one (certified_pair (j:=16996) (d:=75) p4622640023 p4622640173 (by decide +kernel))
private theorem p5119 : Nat.Prime 5119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p853 .nil))) (by decide +kernel)
private theorem p4623183899 : Nat.Prime 4623183899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (101, 1), (263, 1), (5119, 1)]) (.cons p2 (.cons p17 (.cons p101 (.cons p263 (.cons p5119 .nil))))) (by decide +kernel)
private theorem p8443 : Nat.Prime 8443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p68447 : Nat.Prime 68447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (4889, 1)]) (.cons p2 (.cons p7 (.cons p4889 .nil))) (by decide +kernel)
private theorem p4623184169 : Nat.Prime 4623184169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (8443, 1), (68447, 1)]) (.cons p2 (.cons p8443 (.cons p68447 .nil))) (by decide +kernel)
private theorem row16997 : Covered 16997 16998 :=
  one (certified_pair (j:=16997) (d:=135) p4623183899 p4623184169 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p59233 : Nat.Prime 59233 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (617, 1)]) (.cons p2 (.cons p3 (.cons p617 .nil))) (by decide +kernel)
private theorem p4623727981 : Nat.Prime 4623727981 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (1301, 1), (59233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1301 (.cons p59233 .nil))))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p4623728023 : Nat.Prime 4623728023 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (67, 1), (313, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p313 (.cons p1361 .nil))))) (by decide +kernel)
private theorem row16998 : Covered 16998 16999 :=
  one (certified_pair (j:=16998) (d:=21) p4623727981 p4623728023 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p612811 : Nat.Prime 612811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p619 .nil))))) (by decide +kernel)
private theorem p4624271807 : Nat.Prime 4624271807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 3), (11, 1), (612811, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p612811 .nil)))) (by decide +kernel)
private theorem p1721 : Nat.Prime 1721 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p17254747 : Nat.Prime 17254747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (557, 1), (1721, 1)]) (.cons p2 (.cons p3 (.cons p557 (.cons p1721 .nil)))) (by decide +kernel)
private theorem p4624272197 : Nat.Prime 4624272197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (67, 1), (17254747, 1)]) (.cons p2 (.cons p67 (.cons p17254747 .nil))) (by decide +kernel)
private theorem row16999 : Covered 16999 17000 :=
  one (certified_pair (j:=16999) (d:=195) p4624271807 p4624272197 (by decide +kernel))
private theorem p448141 : Nat.Prime 448141 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p77080253 : Nat.Prime 77080253 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (448141, 1)]) (.cons p2 (.cons p43 (.cons p448141 .nil))) (by decide +kernel)
private theorem p462481519 : Nat.Prime 462481519 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (77080253, 1)]) (.cons p2 (.cons p3 (.cons p77080253 .nil))) (by decide +kernel)
private theorem p4624815191 : Nat.Prime 4624815191 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (462481519, 1)]) (.cons p2 (.cons p5 (.cons p462481519 .nil))) (by decide +kernel)
private theorem p31393 : Nat.Prime 31393 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (109, 1)]) (.cons p2 (.cons p3 (.cons p109 .nil))) (by decide +kernel)
private theorem p39869111 : Nat.Prime 39869111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (127, 1), (31393, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p31393 .nil)))) (by decide +kernel)
private theorem p4624816877 : Nat.Prime 4624816877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (39869111, 1)]) (.cons p2 (.cons p29 (.cons p39869111 .nil))) (by decide +kernel)
private theorem row17000 : Covered 17000 17001 :=
  one (certified_pair (j:=17000) (d:=843) p4624815191 p4624816877 (by decide +kernel))
private theorem p1311043 : Nat.Prime 1311043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (353, 1), (619, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p619 .nil)))) (by decide +kernel)
private theorem p110127613 : Nat.Prime 110127613 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1311043, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1311043 .nil)))) (by decide +kernel)
private theorem p4625359747 : Nat.Prime 4625359747 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (110127613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p110127613 .nil)))) (by decide +kernel)
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p238519 : Nat.Prime 238519 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (631, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p631 .nil)))) (by decide +kernel)
private theorem p4625360449 : Nat.Prime 4625360449 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 6), (3, 1), (101, 1), (238519, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p238519 .nil)))) (by decide +kernel)
private theorem row17001 : Covered 17001 17002 :=
  one (certified_pair (j:=17001) (d:=351) p4625359747 p4625360449 (by decide +kernel))
private theorem p16567 : Nat.Prime 16567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p251 .nil)))) (by decide +kernel)
private theorem p121734317 : Nat.Prime 121734317 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1), (16567, 1)]) (.cons p2 (.cons p11 (.cons p167 (.cons p16567 .nil)))) (by decide +kernel)
private theorem p4625904047 : Nat.Prime 4625904047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (121734317, 1)]) (.cons p2 (.cons p19 (.cons p121734317 .nil))) (by decide +kernel)
private theorem p5669 : Nat.Prime 5669 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (109, 1)]) (.cons p2 (.cons p13 (.cons p109 .nil))) (by decide +kernel)
private theorem p13605601 : Nat.Prime 13605601 :=
  certified_prime (a:=31) (f:=[(2, 5), (3, 1), (5, 2), (5669, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5669 .nil)))) (by decide +kernel)
private theorem p4625904341 : Nat.Prime 4625904341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (13605601, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p13605601 .nil)))) (by decide +kernel)
private theorem row17002 : Covered 17002 17003 :=
  one (certified_pair (j:=17002) (d:=147) p4625904047 p4625904341 (by decide +kernel))
private theorem p3889 : Nat.Prime 3889 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p4626447737 : Nat.Prime 4626447737 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (37, 1), (3889, 1), (4019, 1)]) (.cons p2 (.cons p37 (.cons p3889 (.cons p4019 .nil)))) (by decide +kernel)
private theorem p25633 : Nat.Prime 25633 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p2313224453 : Nat.Prime 2313224453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (293, 1), (25633, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p293 (.cons p25633 .nil))))) (by decide +kernel)
private theorem p4626448907 : Nat.Prime 4626448907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2313224453, 1)]) (.cons p2 (.cons p2313224453 .nil)) (by decide +kernel)
private theorem row17003 : Covered 17003 17004 :=
  one (certified_pair (j:=17003) (d:=585) p4626447737 p4626448907 (by decide +kernel))
private theorem p257055137 : Nat.Prime 257055137 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (109, 1), (5669, 1)]) (.cons p2 (.cons p13 (.cons p109 (.cons p5669 .nil)))) (by decide +kernel)
private theorem p4626992467 : Nat.Prime 4626992467 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (257055137, 1)]) (.cons p2 (.cons p3 (.cons p257055137 .nil))) (by decide +kernel)
private theorem p225751 : Nat.Prime 225751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p43 .nil))))) (by decide +kernel)
private theorem p4626992497 : Nat.Prime 4626992497 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 4), (3, 1), (7, 1), (61, 1), (225751, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p225751 .nil))))) (by decide +kernel)
private theorem row17004 : Covered 17004 17005 :=
  one (certified_pair (j:=17004) (d:=15) p4626992467 p4626992497 (by decide +kernel))
private theorem p363343 : Nat.Prime 363343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p211 .nil))))) (by decide +kernel)
private theorem p4627536449 : Nat.Prime 4627536449 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (199, 1), (363343, 1)]) (.cons p2 (.cons p199 (.cons p363343 .nil))) (by decide +kernel)
private theorem p63649 : Nat.Prime 63649 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2313768449 : Nat.Prime 2313768449 :=
  certified_prime (a:=3) (f:=[(2, 9), (71, 1), (63649, 1)]) (.cons p2 (.cons p71 (.cons p63649 .nil))) (by decide +kernel)
private theorem p4627536899 : Nat.Prime 4627536899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2313768449, 1)]) (.cons p2 (.cons p2313768449 .nil)) (by decide +kernel)
private theorem row17005 : Covered 17005 17006 :=
  one (certified_pair (j:=17005) (d:=225) p4627536449 p4627536899 (by decide +kernel))
private theorem p11743 : Nat.Prime 11743 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p28151 : Nat.Prime 28151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (563, 1)]) (.cons p2 (.cons p5 (.cons p563 .nil))) (by decide +kernel)
private theorem p4628080703 : Nat.Prime 4628080703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11743, 1), (28151, 1)]) (.cons p2 (.cons p7 (.cons p11743 (.cons p28151 .nil)))) (by decide +kernel)
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p472639 : Nat.Prime 472639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (2129, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p2129 .nil)))) (by decide +kernel)
private theorem p1157020273 : Nat.Prime 1157020273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 1), (472639, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p472639 .nil)))) (by decide +kernel)
private theorem p4628081093 : Nat.Prime 4628081093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1157020273, 1)]) (.cons p2 (.cons p1157020273 .nil)) (by decide +kernel)
private theorem row17006 : Covered 17006 17007 :=
  one (certified_pair (j:=17006) (d:=195) p4628080703 p4628081093 (by decide +kernel))
private theorem p4628624401 : Nat.Prime 4628624401 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 4), (3, 2), (5, 2), (461, 1), (2789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 (.cons p2789 .nil))))) (by decide +kernel)
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p964297 : Nat.Prime 964297 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (59, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p227 .nil)))) (by decide +kernel)
private theorem p15428753 : Nat.Prime 15428753 :=
  certified_prime (a:=3) (f:=[(2, 4), (964297, 1)]) (.cons p2 (.cons p964297 .nil)) (by decide +kernel)
private theorem p771437651 : Nat.Prime 771437651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (15428753, 1)]) (.cons p2 (.cons p5 (.cons p15428753 .nil))) (by decide +kernel)
private theorem p4628625907 : Nat.Prime 4628625907 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (771437651, 1)]) (.cons p2 (.cons p3 (.cons p771437651 .nil))) (by decide +kernel)
private theorem row17007 : Covered 17007 17008 :=
  one (certified_pair (j:=17007) (d:=753) p4628624401 p4628625907 (by decide +kernel))
private theorem p16693 : Nat.Prime 16693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4629169217 : Nat.Prime 4629169217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (7, 1), (619, 1), (16693, 1)]) (.cons p2 (.cons p7 (.cons p619 (.cons p16693 .nil)))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p12377459 : Nat.Prime 12377459 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (173, 1), (431, 1)]) (.cons p2 (.cons p83 (.cons p173 (.cons p431 .nil)))) (by decide +kernel)
private theorem p4629169667 : Nat.Prime 4629169667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (12377459, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p12377459 .nil)))) (by decide +kernel)
private theorem row17008 : Covered 17008 17009 :=
  one (certified_pair (j:=17008) (d:=225) p4629169217 p4629169667 (by decide +kernel))
private theorem p123229 : Nat.Prime 123229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 .nil)))) (by decide +kernel)
private theorem p4629713531 : Nat.Prime 4629713531 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (17, 2), (123229, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p123229 .nil))))) (by decide +kernel)
private theorem p1825597 : Nat.Prime 1825597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (19, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p157 .nil))))) (by decide +kernel)
private theorem p4629713993 : Nat.Prime 4629713993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (317, 1), (1825597, 1)]) (.cons p2 (.cons p317 (.cons p1825597 .nil))) (by decide +kernel)
private theorem row17009 : Covered 17009 17010 :=
  one (certified_pair (j:=17009) (d:=231) p4629713531 p4629713993 (by decide +kernel))
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p62971 : Nat.Prime 62971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (2099, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p4630257631 : Nat.Prime 4630257631 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (19, 1), (43, 1), (62971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p43 (.cons p62971 .nil)))))) (by decide +kernel)
private theorem p82837 : Nat.Prime 82837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (13, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2816459 : Nat.Prime 2816459 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (82837, 1)]) (.cons p2 (.cons p17 (.cons p82837 .nil))) (by decide +kernel)
private theorem p4630258597 : Nat.Prime 4630258597 :=
  certified_prime_with_fuel (fuel:=33) (a:=26) (f:=[(2, 2), (3, 1), (137, 1), (2816459, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p2816459 .nil)))) (by decide +kernel)
private theorem row17010 : Covered 17010 17011 :=
  one (certified_pair (j:=17010) (d:=483) p4630257631 p4630258597 (by decide +kernel))
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p98377 : Nat.Prime 98377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (4099, 1)]) (.cons p2 (.cons p3 (.cons p4099 .nil))) (by decide +kernel)
private theorem p2315401073 : Nat.Prime 2315401073 :=
  certified_prime (a:=3) (f:=[(2, 4), (1471, 1), (98377, 1)]) (.cons p2 (.cons p1471 (.cons p98377 .nil))) (by decide +kernel)
private theorem p4630802147 : Nat.Prime 4630802147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2315401073, 1)]) (.cons p2 (.cons p2315401073 .nil)) (by decide +kernel)
private theorem p10399 : Nat.Prime 10399 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (1733, 1)]) (.cons p2 (.cons p3 (.cons p1733 .nil))) (by decide +kernel)
private theorem p1476659 : Nat.Prime 1476659 :=
  certified_prime (a:=2) (f:=[(2, 1), (71, 1), (10399, 1)]) (.cons p2 (.cons p71 (.cons p10399 .nil))) (by decide +kernel)
private theorem p20673227 : Nat.Prime 20673227 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1476659, 1)]) (.cons p2 (.cons p7 (.cons p1476659 .nil))) (by decide +kernel)
private theorem p4630802849 : Nat.Prime 4630802849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (20673227, 1)]) (.cons p2 (.cons p7 (.cons p20673227 .nil))) (by decide +kernel)
private theorem row17011 : Covered 17011 17012 :=
  one (certified_pair (j:=17011) (d:=351) p4630802147 p4630802849 (by decide +kernel))
private theorem p33617 : Nat.Prime 33617 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (191, 1)]) (.cons p2 (.cons p11 (.cons p191 .nil))) (by decide +kernel)
private theorem p4631346857 : Nat.Prime 4631346857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (1013, 1), (33617, 1)]) (.cons p2 (.cons p17 (.cons p1013 (.cons p33617 .nil)))) (by decide +kernel)
private theorem p1319 : Nat.Prime 1319 :=
  certified_prime (a:=13) (f:=[(2, 1), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p216317 : Nat.Prime 216317 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (1319, 1)]) (.cons p2 (.cons p41 (.cons p1319 .nil))) (by decide +kernel)
private theorem p4631346971 : Nat.Prime 4631346971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (2141, 1), (216317, 1)]) (.cons p2 (.cons p5 (.cons p2141 (.cons p216317 .nil)))) (by decide +kernel)
private theorem row17012 : Covered 17012 17013 :=
  one (certified_pair (j:=17012) (d:=57) p4631346857 p4631346971 (by decide +kernel))
private theorem p98017 : Nat.Prime 98017 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p1021 .nil))) (by decide +kernel)
private theorem p4631891353 : Nat.Prime 4631891353 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (179, 1), (98017, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 (.cons p98017 .nil))))) (by decide +kernel)
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p118493 : Nat.Prime 118493 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (2693, 1)]) (.cons p2 (.cons p11 (.cons p2693 .nil))) (by decide +kernel)
private theorem p4631891371 : Nat.Prime 4631891371 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1303, 1), (118493, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1303 (.cons p118493 .nil))))) (by decide +kernel)
private theorem row17013 : Covered 17013 17014 :=
  one (certified_pair (j:=17013) (d:=9) p4631891353 p4631891371 (by decide +kernel))
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p4632435527 : Nat.Prime 4632435527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (47, 1), (61, 1), (137, 1), (5897, 1)]) (.cons p2 (.cons p47 (.cons p61 (.cons p137 (.cons p5897 .nil))))) (by decide +kernel)
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p23003 : Nat.Prime 23003 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p1158109039 : Nat.Prime 1158109039 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 2), (2797, 1), (23003, 1)]) (.cons p2 (.cons p3 (.cons p2797 (.cons p23003 .nil)))) (by decide +kernel)
private theorem p4632436157 : Nat.Prime 4632436157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1158109039, 1)]) (.cons p2 (.cons p1158109039 .nil)) (by decide +kernel)
private theorem row17014 : Covered 17014 17015 :=
  one (certified_pair (j:=17014) (d:=315) p4632435527 p4632436157 (by decide +kernel))
private theorem p106261 : Nat.Prime 106261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p4632979601 : Nat.Prime 4632979601 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 2), (109, 1), (106261, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p106261 .nil)))) (by decide +kernel)
private theorem p55339 : Nat.Prime 55339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p401 .nil)))) (by decide +kernel)
private theorem p178191581 : Nat.Prime 178191581 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1), (55339, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p55339 .nil))))) (by decide +kernel)
private theorem p4632981107 : Nat.Prime 4632981107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (178191581, 1)]) (.cons p2 (.cons p13 (.cons p178191581 .nil))) (by decide +kernel)
private theorem row17015 : Covered 17015 17016 :=
  one (certified_pair (j:=17015) (d:=753) p4632979601 p4632981107 (by decide +kernel))
private theorem p266111 : Nat.Prime 266111 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (23, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p89 .nil))))) (by decide +kernel)
private theorem p4633524733 : Nat.Prime 4633524733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (1451, 1), (266111, 1)]) (.cons p2 (.cons p3 (.cons p1451 (.cons p266111 .nil)))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p11239 : Nat.Prime 11239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1873, 1)]) (.cons p2 (.cons p3 (.cons p1873 .nil))) (by decide +kernel)
private theorem p128709029 : Nat.Prime 128709029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (409, 1), (11239, 1)]) (.cons p2 (.cons p7 (.cons p409 (.cons p11239 .nil)))) (by decide +kernel)
private theorem p257418059 : Nat.Prime 257418059 :=
  certified_prime (a:=2) (f:=[(2, 1), (128709029, 1)]) (.cons p2 (.cons p128709029 .nil)) (by decide +kernel)
private theorem p4633525063 : Nat.Prime 4633525063 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (257418059, 1)]) (.cons p2 (.cons p3 (.cons p257418059 .nil))) (by decide +kernel)
private theorem row17016 : Covered 17016 17017 :=
  one (certified_pair (j:=17016) (d:=165) p4633524733 p4633525063 (by decide +kernel))
private theorem p19391 : Nat.Prime 19391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p581731 : Nat.Prime 581731 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 1), (19391, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19391 .nil)))) (by decide +kernel)
private theorem p4634069147 : Nat.Prime 4634069147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (569, 1), (581731, 1)]) (.cons p2 (.cons p7 (.cons p569 (.cons p581731 .nil)))) (by decide +kernel)
private theorem p4634069801 : Nat.Prime 4634069801 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 2), (89, 1), (257, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p257 (.cons p1013 .nil))))) (by decide +kernel)
private theorem row17017 : Covered 17017 17018 :=
  one (certified_pair (j:=17017) (d:=327) p4634069147 p4634069801 (by decide +kernel))
private theorem p463461403 : Nat.Prime 463461403 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (577, 1), (2269, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p577 (.cons p2269 .nil))))) (by decide +kernel)
private theorem p4634614031 : Nat.Prime 4634614031 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (463461403, 1)]) (.cons p2 (.cons p5 (.cons p463461403 .nil))) (by decide +kernel)
private theorem p44909 : Nat.Prime 44909 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (109, 1)]) (.cons p2 (.cons p103 (.cons p109 .nil))) (by decide +kernel)
private theorem p898181 : Nat.Prime 898181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (44909, 1)]) (.cons p2 (.cons p5 (.cons p44909 .nil))) (by decide +kernel)
private theorem p26945431 : Nat.Prime 26945431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (898181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p898181 .nil)))) (by decide +kernel)
private theorem p4634614133 : Nat.Prime 4634614133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (26945431, 1)]) (.cons p2 (.cons p43 (.cons p26945431 .nil))) (by decide +kernel)
private theorem row17018 : Covered 17018 17019 :=
  one (certified_pair (j:=17018) (d:=51) p4634614031 p4634614133 (by decide +kernel))
private theorem p154505287 : Nat.Prime 154505287 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (13, 1), (97, 1), (2269, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p97 (.cons p2269 .nil))))) (by decide +kernel)
private theorem p4635158611 : Nat.Prime 4635158611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (154505287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p154505287 .nil)))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4635158833 : Nat.Prime 4635158833 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (19, 1), (607, 1), (2791, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p607 (.cons p2791 .nil))))) (by decide +kernel)
private theorem row17019 : Covered 17019 17020 :=
  one (certified_pair (j:=17019) (d:=111) p4635158611 p4635158833 (by decide +kernel))
private theorem p5059 : Nat.Prime 5059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p16363 : Nat.Prime 16363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p331121669 : Nat.Prime 331121669 :=
  certified_prime (a:=2) (f:=[(2, 2), (5059, 1), (16363, 1)]) (.cons p2 (.cons p5059 (.cons p16363 .nil))) (by decide +kernel)
private theorem p4635703367 : Nat.Prime 4635703367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (331121669, 1)]) (.cons p2 (.cons p7 (.cons p331121669 .nil))) (by decide +kernel)
private theorem p21991 : Nat.Prime 21991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p733 .nil)))) (by decide +kernel)
private theorem p7476941 : Nat.Prime 7476941 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (17, 1), (21991, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p21991 .nil)))) (by decide +kernel)
private theorem p4635703421 : Nat.Prime 4635703421 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (7476941, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p7476941 .nil)))) (by decide +kernel)
private theorem row17020 : Covered 17020 17021 :=
  one (certified_pair (j:=17020) (d:=27) p4635703367 p4635703421 (by decide +kernel))
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p1423909 : Nat.Prime 1423909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (37, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p31325999 : Nat.Prime 31325999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (1423909, 1)]) (.cons p2 (.cons p11 (.cons p1423909 .nil))) (by decide +kernel)
private theorem p62651999 : Nat.Prime 62651999 :=
  certified_prime (a:=7) (f:=[(2, 1), (31325999, 1)]) (.cons p2 (.cons p31325999 .nil)) (by decide +kernel)
private theorem p4636247927 : Nat.Prime 4636247927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (62651999, 1)]) (.cons p2 (.cons p37 (.cons p62651999 .nil))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p165533 : Nat.Prime 165533 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (1427, 1)]) (.cons p2 (.cons p29 (.cons p1427 .nil))) (by decide +kernel)
private theorem p1159062067 : Nat.Prime 1159062067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (389, 1), (165533, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p165533 .nil)))) (by decide +kernel)
private theorem p4636248269 : Nat.Prime 4636248269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1159062067, 1)]) (.cons p2 (.cons p1159062067 .nil)) (by decide +kernel)
private theorem row17021 : Covered 17021 17022 :=
  one (certified_pair (j:=17021) (d:=171) p4636247927 p4636248269 (by decide +kernel))
private theorem p603749 : Nat.Prime 603749 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (1013, 1)]) (.cons p2 (.cons p149 (.cons p1013 .nil))) (by decide +kernel)
private theorem p19319969 : Nat.Prime 19319969 :=
  certified_prime (a:=3) (f:=[(2, 5), (603749, 1)]) (.cons p2 (.cons p603749 .nil)) (by decide +kernel)
private theorem p4636792561 : Nat.Prime 4636792561 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (19319969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19319969 .nil)))) (by decide +kernel)
private theorem p7806049 : Nat.Prime 7806049 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (31, 1), (43, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p43 (.cons p61 .nil))))) (by decide +kernel)
private theorem p4636793107 : Nat.Prime 4636793107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (7806049, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p7806049 .nil)))) (by decide +kernel)
private theorem row17022 : Covered 17022 17023 :=
  one (certified_pair (j:=17022) (d:=273) p4636792561 p4636793107 (by decide +kernel))
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p60527 : Nat.Prime 60527 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (571, 1)]) (.cons p2 (.cons p53 (.cons p571 .nil))) (by decide +kernel)
private theorem p4637336633 : Nat.Prime 4637336633 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (61, 1), (157, 1), (60527, 1)]) (.cons p2 (.cons p61 (.cons p157 (.cons p60527 .nil)))) (by decide +kernel)
private theorem p2441 : Nat.Prime 2441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p23747 : Nat.Prime 23747 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (383, 1)]) (.cons p2 (.cons p31 (.cons p383 .nil))) (by decide +kernel)
private theorem p189977 : Nat.Prime 189977 :=
  certified_prime (a:=3) (f:=[(2, 3), (23747, 1)]) (.cons p2 (.cons p23747 .nil)) (by decide +kernel)
private theorem p4637338571 : Nat.Prime 4637338571 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (2441, 1), (189977, 1)]) (.cons p2 (.cons p5 (.cons p2441 (.cons p189977 .nil)))) (by decide +kernel)
private theorem row17023 : Covered 17023 17024 :=
  one (certified_pair (j:=17023) (d:=969) p4637336633 p4637338571 (by decide +kernel))
private theorem p3758413 : Nat.Prime 3758413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (101, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p443 .nil))))) (by decide +kernel)
private theorem p4637881643 : Nat.Prime 4637881643 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (617, 1), (3758413, 1)]) (.cons p2 (.cons p617 (.cons p3758413 .nil))) (by decide +kernel)
private theorem p2971 : Nat.Prime 2971 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 3), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p17827 : Nat.Prime 17827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2971, 1)]) (.cons p2 (.cons p3 (.cons p2971 .nil))) (by decide +kernel)
private theorem p427849 : Nat.Prime 427849 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (17827, 1)]) (.cons p2 (.cons p3 (.cons p17827 .nil))) (by decide +kernel)
private theorem p4637883161 : Nat.Prime 4637883161 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (271, 1), (427849, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p427849 .nil)))) (by decide +kernel)
private theorem row17024 : Covered 17024 17025 :=
  one (certified_pair (j:=17024) (d:=759) p4637881643 p4637883161 (by decide +kernel))
private theorem p52291 : Nat.Prime 52291 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p83 .nil))))) (by decide +kernel)
private theorem p836657 : Nat.Prime 836657 :=
  certified_prime (a:=3) (f:=[(2, 4), (52291, 1)]) (.cons p2 (.cons p52291 .nil)) (by decide +kernel)
private theorem p4638426409 : Nat.Prime 4638426409 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (836657, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p836657 .nil))))) (by decide +kernel)
private theorem p364141 : Nat.Prime 364141 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p4638428059 : Nat.Prime 4638428059 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (193, 1), (364141, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p364141 .nil))))) (by decide +kernel)
private theorem row17025 : Covered 17025 17026 :=
  one (certified_pair (j:=17025) (d:=825) p4638426409 p4638428059 (by decide +kernel))
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p579871499 : Nat.Prime 579871499 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (1151, 1), (2311, 1)]) (.cons p2 (.cons p109 (.cons p1151 (.cons p2311 .nil)))) (by decide +kernel)
private theorem p4638971993 : Nat.Prime 4638971993 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (579871499, 1)]) (.cons p2 (.cons p579871499 .nil)) (by decide +kernel)
private theorem p21279689 : Nat.Prime 21279689 :=
  certified_prime (a:=3) (f:=[(2, 3), (1151, 1), (2311, 1)]) (.cons p2 (.cons p1151 (.cons p2311 .nil))) (by decide +kernel)
private theorem p4638972203 : Nat.Prime 4638972203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (109, 1), (21279689, 1)]) (.cons p2 (.cons p109 (.cons p21279689 .nil))) (by decide +kernel)
private theorem row17026 : Covered 17026 17027 :=
  one (certified_pair (j:=17026) (d:=105) p4638971993 p4638972203 (by decide +kernel))
private theorem p66821 : Nat.Prime 66821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (257, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p8820373 : Nat.Prime 8820373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (66821, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p66821 .nil)))) (by decide +kernel)
private theorem p4639516199 : Nat.Prime 4639516199 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (263, 1), (8820373, 1)]) (.cons p2 (.cons p263 (.cons p8820373 .nil))) (by decide +kernel)
private theorem p4337 : Nat.Prime 4337 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1)]) (.cons p2 (.cons p271 .nil)) (by decide +kernel)
private theorem p1379167 : Nat.Prime 1379167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (4337, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p4337 .nil)))) (by decide +kernel)
private theorem p4639517789 : Nat.Prime 4639517789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 2), (1379167, 1)]) (.cons p2 (.cons p29 (.cons p1379167 .nil))) (by decide +kernel)
private theorem row17027 : Covered 17027 17028 :=
  one (certified_pair (j:=17027) (d:=795) p4639516199 p4639517789 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p38459 : Nat.Prime 38459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p67 .nil)))) (by decide +kernel)
private theorem p76919 : Nat.Prime 76919 :=
  certified_prime (a:=13) (f:=[(2, 1), (38459, 1)]) (.cons p2 (.cons p38459 .nil)) (by decide +kernel)
private theorem p4640061757 : Nat.Prime 4640061757 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (457, 1), (76919, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p457 (.cons p76919 .nil))))) (by decide +kernel)
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p4640062087 : Nat.Prime 4640062087 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (19, 1), (41, 1), (67, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p41 (.cons p67 (.cons p449 .nil))))))) (by decide +kernel)
private theorem row17028 : Covered 17028 17029 :=
  one (certified_pair (j:=17028) (d:=165) p4640061757 p4640062087 (by decide +kernel))
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p4640606813 : Nat.Prime 4640606813 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (3631, 1), (7793, 1)]) (.cons p2 (.cons p41 (.cons p3631 (.cons p7793 .nil)))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p10037 : Nat.Prime 10037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (193, 1)]) (.cons p2 (.cons p13 (.cons p193 .nil))) (by decide +kernel)
private theorem p4640606951 : Nat.Prime 4640606951 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (1321, 1), (10037, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1321 (.cons p10037 .nil))))) (by decide +kernel)
private theorem row17029 : Covered 17029 17030 :=
  one (certified_pair (j:=17029) (d:=69) p4640606813 p4640606951 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p126517 : Nat.Prime 126517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p811 .nil)))) (by decide +kernel)
private theorem p2277307 : Nat.Prime 2277307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (126517, 1)]) (.cons p2 (.cons p3 (.cons p126517 .nil))) (by decide +kernel)
private theorem p4641151667 : Nat.Prime 4641151667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1019, 1), (2277307, 1)]) (.cons p2 (.cons p1019 (.cons p2277307 .nil))) (by decide +kernel)
private theorem p58014401 : Nat.Prime 58014401 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (101, 1), (359, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p359 .nil)))) (by decide +kernel)
private theorem p4641152081 : Nat.Prime 4641152081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (58014401, 1)]) (.cons p2 (.cons p5 (.cons p58014401 .nil))) (by decide +kernel)
private theorem row17030 : Covered 17030 17031 :=
  one (certified_pair (j:=17030) (d:=207) p4641151667 p4641152081 (by decide +kernel))
private theorem p9497 : Nat.Prime 9497 :=
  certified_prime (a:=3) (f:=[(2, 3), (1187, 1)]) (.cons p2 (.cons p1187 .nil)) (by decide +kernel)
private theorem p4641696739 : Nat.Prime 4641696739 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (7, 1), (431, 1), (9497, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p431 (.cons p9497 .nil))))) (by decide +kernel)
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p43481 : Nat.Prime 43481 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (1087, 1)]) (.cons p2 (.cons p5 (.cons p1087 .nil))) (by decide +kernel)
private theorem p347849 : Nat.Prime 347849 :=
  certified_prime (a:=3) (f:=[(2, 3), (43481, 1)]) (.cons p2 (.cons p43481 .nil)) (by decide +kernel)
private theorem p4641697057 : Nat.Prime 4641697057 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 5), (3, 1), (139, 1), (347849, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p347849 .nil)))) (by decide +kernel)
private theorem row17031 : Covered 17031 17032 :=
  one (certified_pair (j:=17031) (d:=159) p4641696739 p4641697057 (by decide +kernel))
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p862229 : Nat.Prime 862229 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (7433, 1)]) (.cons p2 (.cons p29 (.cons p7433 .nil))) (by decide +kernel)
private theorem p4642240937 : Nat.Prime 4642240937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (673, 1), (862229, 1)]) (.cons p2 (.cons p673 (.cons p862229 .nil))) (by decide +kernel)
private theorem p17839 : Nat.Prime 17839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (991, 1)]) (.cons p2 (.cons p3 (.cons p991 .nil))) (by decide +kernel)
private theorem p4642242971 : Nat.Prime 4642242971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (53, 1), (491, 1), (17839, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p491 (.cons p17839 .nil))))) (by decide +kernel)
private theorem row17032 : Covered 17032 17033 :=
  one (certified_pair (j:=17032) (d:=1017) p4642240937 p4642242971 (by decide +kernel))
private theorem p12479 : Nat.Prime 12479 :=
  certified_prime (a:=23) (f:=[(2, 1), (17, 1), (367, 1)]) (.cons p2 (.cons p17 (.cons p367 .nil))) (by decide +kernel)
private theorem p1160696749 : Nat.Prime 1160696749 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (23, 1), (337, 1), (12479, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p337 (.cons p12479 .nil))))) (by decide +kernel)
private theorem p4642786997 : Nat.Prime 4642786997 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1160696749, 1)]) (.cons p2 (.cons p1160696749 .nil)) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p331627649 : Nat.Prime 331627649 :=
  certified_prime (a:=6) (f:=[(2, 7), (11, 1), (317, 1), (743, 1)]) (.cons p2 (.cons p11 (.cons p317 (.cons p743 .nil)))) (by decide +kernel)
private theorem p4642787087 : Nat.Prime 4642787087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (331627649, 1)]) (.cons p2 (.cons p7 (.cons p331627649 .nil))) (by decide +kernel)
private theorem row17033 : Covered 17033 17034 :=
  one (certified_pair (j:=17033) (d:=45) p4642786997 p4642787087 (by decide +kernel))
private theorem p1613 : Nat.Prime 1613 :=
  certified_prime (a:=3) (f:=[(2, 2), (13, 1), (31, 1)]) (.cons p2 (.cons p13 (.cons p31 .nil))) (by decide +kernel)
private theorem p225821 : Nat.Prime 225821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (1613, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1613 .nil)))) (by decide +kernel)
private theorem p4643331403 : Nat.Prime 4643331403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (149, 1), (225821, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p149 (.cons p225821 .nil))))) (by decide +kernel)
private theorem p6301 : Nat.Prime 6301 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4643332921 : Nat.Prime 4643332921 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (23, 1), (89, 1), (6301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p89 (.cons p6301 .nil)))))) (by decide +kernel)
private theorem row17034 : Covered 17034 17035 :=
  one (certified_pair (j:=17034) (d:=759) p4643331403 p4643332921 (by decide +kernel))
private theorem p1997 : Nat.Prime 1997 :=
  certified_prime (a:=2) (f:=[(2, 2), (499, 1)]) (.cons p2 (.cons p499 .nil)) (by decide +kernel)
private theorem p87869 : Nat.Prime 87869 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1997, 1)]) (.cons p2 (.cons p11 (.cons p1997 .nil))) (by decide +kernel)
private theorem p4643876651 : Nat.Prime 4643876651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (151, 1), (87869, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p151 (.cons p87869 .nil))))) (by decide +kernel)
private theorem p276553 : Nat.Prime 276553 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (23, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p167 .nil)))) (by decide +kernel)
private theorem p4643877977 : Nat.Prime 4643877977 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (2099, 1), (276553, 1)]) (.cons p2 (.cons p2099 (.cons p276553 .nil))) (by decide +kernel)
private theorem row17035 : Covered 17035 17036 :=
  one (certified_pair (j:=17035) (d:=663) p4643876651 p4643877977 (by decide +kernel))
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p4919939 : Nat.Prime 4919939 :=
  certified_prime (a:=2) (f:=[(2, 1), (613, 1), (4013, 1)]) (.cons p2 (.cons p613 (.cons p4013 .nil))) (by decide +kernel)
private theorem p4644422417 : Nat.Prime 4644422417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (59, 1), (4919939, 1)]) (.cons p2 (.cons p59 (.cons p4919939 .nil))) (by decide +kernel)
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2322211289 : Nat.Prime 2322211289 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (3919, 1), (4357, 1)]) (.cons p2 (.cons p17 (.cons p3919 (.cons p4357 .nil)))) (by decide +kernel)
private theorem p4644422579 : Nat.Prime 4644422579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2322211289, 1)]) (.cons p2 (.cons p2322211289 .nil)) (by decide +kernel)
private theorem row17036 : Covered 17036 17037 :=
  one (certified_pair (j:=17036) (d:=81) p4644422417 p4644422579 (by decide +kernel))
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p5449 : Nat.Prime 5449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p227 .nil))) (by decide +kernel)
private theorem p28672639 : Nat.Prime 28672639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (877, 1), (5449, 1)]) (.cons p2 (.cons p3 (.cons p877 (.cons p5449 .nil)))) (by decide +kernel)
private theorem p4644967519 : Nat.Prime 4644967519 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (28672639, 1)]) (.cons p2 (.cons p3 (.cons p28672639 .nil))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p24317 : Nat.Prime 24317 :=
  certified_prime (a:=2) (f:=[(2, 2), (6079, 1)]) (.cons p2 (.cons p6079 .nil)) (by decide +kernel)
private theorem p145903 : Nat.Prime 145903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (24317, 1)]) (.cons p2 (.cons p3 (.cons p24317 .nil))) (by decide +kernel)
private theorem p4644967909 : Nat.Prime 4644967909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (379, 1), (145903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 (.cons p145903 .nil))))) (by decide +kernel)
private theorem row17037 : Covered 17037 17038 :=
  one (certified_pair (j:=17037) (d:=195) p4644967519 p4644967909 (by decide +kernel))
private theorem p11386061 : Nat.Prime 11386061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (167, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p167 (.cons p487 .nil))))) (by decide +kernel)
private theorem p136632733 : Nat.Prime 136632733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11386061, 1)]) (.cons p2 (.cons p3 (.cons p11386061 .nil))) (by decide +kernel)
private theorem p4645512923 : Nat.Prime 4645512923 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (136632733, 1)]) (.cons p2 (.cons p17 (.cons p136632733 .nil))) (by decide +kernel)
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p5273 : Nat.Prime 5273 :=
  certified_prime (a:=3) (f:=[(2, 3), (659, 1)]) (.cons p2 (.cons p659 .nil)) (by decide +kernel)
private theorem p4645513001 : Nat.Prime 4645513001 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 3), (881, 1), (5273, 1)]) (.cons p2 (.cons p5 (.cons p881 (.cons p5273 .nil)))) (by decide +kernel)
private theorem row17038 : Covered 17038 17039 :=
  one (certified_pair (j:=17038) (d:=39) p4645512923 p4645513001 (by decide +kernel))
private theorem p31333 : Nat.Prime 31333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p373 .nil)))) (by decide +kernel)
private theorem p2323028621 : Nat.Prime 2323028621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (337, 1), (31333, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p337 (.cons p31333 .nil))))) (by decide +kernel)
private theorem p4646057243 : Nat.Prime 4646057243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2323028621, 1)]) (.cons p2 (.cons p2323028621 .nil)) (by decide +kernel)
private theorem p292573 : Nat.Prime 292573 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 5), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p4646059241 : Nat.Prime 4646059241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (397, 1), (292573, 1)]) (.cons p2 (.cons p5 (.cons p397 (.cons p292573 .nil)))) (by decide +kernel)
private theorem row17039 : Covered 17039 17040 :=
  one (certified_pair (j:=17039) (d:=999) p4646057243 p4646059241 (by decide +kernel))
private theorem p2243 : Nat.Prime 2243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p4646603287 : Nat.Prime 4646603287 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (13, 2), (227, 1), (2243, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p227 (.cons p2243 .nil))))) (by decide +kernel)
private theorem p2969 : Nat.Prime 2969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p6521 : Nat.Prime 6521 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p77443397 : Nat.Prime 77443397 :=
  certified_prime (a:=2) (f:=[(2, 2), (2969, 1), (6521, 1)]) (.cons p2 (.cons p2969 (.cons p6521 .nil))) (by decide +kernel)
private theorem p4646603821 : Nat.Prime 4646603821 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (77443397, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p77443397 .nil)))) (by decide +kernel)
private theorem row17040 : Covered 17040 17041 :=
  one (certified_pair (j:=17040) (d:=267) p4646603287 p4646603821 (by decide +kernel))
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p1161787153 : Nat.Prime 1161787153 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (41, 1), (397, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p397 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p4647148613 : Nat.Prime 4647148613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1161787153, 1)]) (.cons p2 (.cons p1161787153 .nil)) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p4647149183 : Nat.Prime 4647149183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (41, 1), (113, 1), (173, 1), (223, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p113 (.cons p173 (.cons p223 .nil)))))) (by decide +kernel)
private theorem row17041 : Covered 17041 17042 :=
  one (certified_pair (j:=17041) (d:=285) p4647148613 p4647149183 (by decide +kernel))
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4647694241 : Nat.Prime 4647694241 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 5), (5, 1), (7, 1), (487, 1), (8521, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p487 (.cons p8521 .nil))))) (by decide +kernel)
private theorem p52999 : Nat.Prime 52999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p4647694307 : Nat.Prime 4647694307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (163, 1), (269, 1), (52999, 1)]) (.cons p2 (.cons p163 (.cons p269 (.cons p52999 .nil)))) (by decide +kernel)
private theorem row17042 : Covered 17042 17043 :=
  one (certified_pair (j:=17042) (d:=33) p4647694241 p4647694307 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p8231 : Nat.Prime 8231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (823, 1)]) (.cons p2 (.cons p5 (.cons p823 .nil))) (by decide +kernel)
private theorem p164621 : Nat.Prime 164621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (8231, 1)]) (.cons p2 (.cons p5 (.cons p8231 .nil))) (by decide +kernel)
private theorem p4280147 : Nat.Prime 4280147 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (164621, 1)]) (.cons p2 (.cons p13 (.cons p164621 .nil))) (by decide +kernel)
private theorem p4648239643 : Nat.Prime 4648239643 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (181, 1), (4280147, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p4280147 .nil)))) (by decide +kernel)
private theorem p12911777 : Nat.Prime 12911777 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1), (5683, 1)]) (.cons p2 (.cons p71 (.cons p5683 .nil))) (by decide +kernel)
private theorem p4648239721 : Nat.Prime 4648239721 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (12911777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12911777 .nil)))) (by decide +kernel)
private theorem row17043 : Covered 17043 17044 :=
  one (certified_pair (j:=17043) (d:=39) p4648239643 p4648239721 (by decide +kernel))
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p1747 : Nat.Prime 1747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (97, 1)]) (.cons p2 (.cons p3 (.cons p97 .nil))) (by decide +kernel)
private theorem p262051 : Nat.Prime 262051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (1747, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1747 .nil)))) (by decide +kernel)
private theorem p4648784741 : Nat.Prime 4648784741 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (887, 1), (262051, 1)]) (.cons p2 (.cons p5 (.cons p887 (.cons p262051 .nil)))) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p43856467 : Nat.Prime 43856467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2089, 1), (3499, 1)]) (.cons p2 (.cons p3 (.cons p2089 (.cons p3499 .nil)))) (by decide +kernel)
private theorem p4648785503 : Nat.Prime 4648785503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (53, 1), (43856467, 1)]) (.cons p2 (.cons p53 (.cons p43856467 .nil))) (by decide +kernel)
private theorem row17044 : Covered 17044 17045 :=
  one (certified_pair (j:=17044) (d:=381) p4648784741 p4648785503 (by decide +kernel))
private theorem p22937 : Nat.Prime 22937 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (61, 1)]) (.cons p2 (.cons p47 (.cons p61 .nil))) (by decide +kernel)
private theorem p4649329901 : Nat.Prime 4649329901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (2027, 1), (22937, 1)]) (.cons p2 (.cons p5 (.cons p2027 (.cons p22937 .nil)))) (by decide +kernel)
private theorem p2324665643 : Nat.Prime 2324665643 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 2), (41, 1), (271, 1), (619, 1)]) (.cons p2 (.cons p13 (.cons p41 (.cons p271 (.cons p619 .nil))))) (by decide +kernel)
private theorem p4649331287 : Nat.Prime 4649331287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2324665643, 1)]) (.cons p2 (.cons p2324665643 .nil)) (by decide +kernel)
private theorem row17045 : Covered 17045 17046 :=
  one (certified_pair (j:=17045) (d:=693) p4649329901 p4649331287 (by decide +kernel))
private theorem p1952089 : Nat.Prime 1952089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (163, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p499 .nil)))) (by decide +kernel)
private theorem p4649875999 : Nat.Prime 4649875999 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (397, 1), (1952089, 1)]) (.cons p2 (.cons p3 (.cons p397 (.cons p1952089 .nil)))) (by decide +kernel)
private theorem p6203 : Nat.Prime 6203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p443 .nil))) (by decide +kernel)
private theorem p570677 : Nat.Prime 570677 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (6203, 1)]) (.cons p2 (.cons p23 (.cons p6203 .nil))) (by decide +kernel)
private theorem p4649876197 : Nat.Prime 4649876197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (97, 1), (570677, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p570677 .nil))))) (by decide +kernel)
private theorem row17046 : Covered 17046 17047 :=
  one (certified_pair (j:=17046) (d:=99) p4649875999 p4649876197 (by decide +kernel))
private theorem p1103041 : Nat.Prime 1103041 :=
  certified_prime (a:=23) (f:=[(2, 6), (3, 2), (5, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p383 .nil)))) (by decide +kernel)
private theorem p4650420857 : Nat.Prime 4650420857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (31, 1), (1103041, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p1103041 .nil)))) (by decide +kernel)
private theorem p12421 : Nat.Prime 12421 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p465042241 : Nat.Prime 465042241 :=
  certified_prime (a:=14) (f:=[(2, 6), (3, 2), (5, 1), (13, 1), (12421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p12421 .nil))))) (by decide +kernel)
private theorem p4650422411 : Nat.Prime 4650422411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (465042241, 1)]) (.cons p2 (.cons p5 (.cons p465042241 .nil))) (by decide +kernel)
private theorem row17047 : Covered 17047 17048 :=
  one (certified_pair (j:=17047) (d:=777) p4650420857 p4650422411 (by decide +kernel))
private theorem p136793149 : Nat.Prime 136793149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (353, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p353 (.cons p751 .nil))))) (by decide +kernel)
private theorem p4650967067 : Nat.Prime 4650967067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (136793149, 1)]) (.cons p2 (.cons p17 (.cons p136793149 .nil))) (by decide +kernel)
private theorem p17047 : Nat.Prime 17047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (947, 1)]) (.cons p2 (.cons p3 (.cons p947 .nil))) (by decide +kernel)
private theorem p20047273 : Nat.Prime 20047273 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 2), (17047, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17047 .nil)))) (by decide +kernel)
private theorem p4650967337 : Nat.Prime 4650967337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (20047273, 1)]) (.cons p2 (.cons p29 (.cons p20047273 .nil))) (by decide +kernel)
private theorem row17048 : Covered 17048 17049 :=
  one (certified_pair (j:=17048) (d:=135) p4650967067 p4650967337 (by decide +kernel))
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4651512781 : Nat.Prime 4651512781 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (97, 1), (197, 1), (4057, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p197 (.cons p4057 .nil)))))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p39089 : Nat.Prime 39089 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p349 .nil))) (by decide +kernel)
private theorem p4651512823 : Nat.Prime 4651512823 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (601, 1), (39089, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p601 (.cons p39089 .nil))))) (by decide +kernel)
private theorem row17049 : Covered 17049 17050 :=
  one (certified_pair (j:=17049) (d:=21) p4651512781 p4651512823 (by decide +kernel))
private theorem p2951813 : Nat.Prime 2951813 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (83, 1), (523, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p523 .nil)))) (by decide +kernel)
private theorem p5903627 : Nat.Prime 5903627 :=
  certified_prime (a:=2) (f:=[(2, 1), (2951813, 1)]) (.cons p2 (.cons p2951813 .nil)) (by decide +kernel)
private theorem p4652058077 : Nat.Prime 4652058077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (197, 1), (5903627, 1)]) (.cons p2 (.cons p197 (.cons p5903627 .nil))) (by decide +kernel)
private theorem p465205879 : Nat.Prime 465205879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (29, 2), (79, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p79 (.cons p389 .nil))))) (by decide +kernel)
private theorem p4652058791 : Nat.Prime 4652058791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (465205879, 1)]) (.cons p2 (.cons p5 (.cons p465205879 .nil))) (by decide +kernel)
private theorem row17050 : Covered 17050 17051 :=
  one (certified_pair (j:=17050) (d:=357) p4652058077 p4652058791 (by decide +kernel))
private theorem p4652603957 : Nat.Prime 4652603957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (13, 1), (43, 1), (61, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p43 (.cons p61 (.cons p443 .nil))))))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p3870719 : Nat.Prime 3870719 :=
  certified_prime (a:=13) (f:=[(2, 1), (19, 1), (37, 1), (2753, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p2753 .nil)))) (by decide +kernel)
private theorem p4652604239 : Nat.Prime 4652604239 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (601, 1), (3870719, 1)]) (.cons p2 (.cons p601 (.cons p3870719 .nil))) (by decide +kernel)
private theorem row17051 : Covered 17051 17052 :=
  one (certified_pair (j:=17051) (d:=141) p4652603957 p4652604239 (by decide +kernel))
private theorem p8101 : Nat.Prime 8101 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p55394639 : Nat.Prime 55394639 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (263, 1), (8101, 1)]) (.cons p2 (.cons p13 (.cons p263 (.cons p8101 .nil)))) (by decide +kernel)
private theorem p110789279 : Nat.Prime 110789279 :=
  certified_prime (a:=17) (f:=[(2, 1), (55394639, 1)]) (.cons p2 (.cons p55394639 .nil)) (by decide +kernel)
private theorem p4653149719 : Nat.Prime 4653149719 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (110789279, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p110789279 .nil)))) (by decide +kernel)
private theorem p328891 : Nat.Prime 328891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p577 .nil))))) (by decide +kernel)
private theorem p4653149869 : Nat.Prime 4653149869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (131, 1), (328891, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p328891 .nil)))) (by decide +kernel)
private theorem row17052 : Covered 17052 17053 :=
  one (certified_pair (j:=17052) (d:=75) p4653149719 p4653149869 (by decide +kernel))
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p5867 : Nat.Prime 5867 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (419, 1)]) (.cons p2 (.cons p7 (.cons p419 .nil))) (by decide +kernel)
private theorem p82139 : Nat.Prime 82139 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (5867, 1)]) (.cons p2 (.cons p7 (.cons p5867 .nil))) (by decide +kernel)
private theorem p164279 : Nat.Prime 164279 :=
  certified_prime (a:=11) (f:=[(2, 1), (82139, 1)]) (.cons p2 (.cons p82139 .nil)) (by decide +kernel)
private theorem p4653695513 : Nat.Prime 4653695513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (3541, 1), (164279, 1)]) (.cons p2 (.cons p3541 (.cons p164279 .nil))) (by decide +kernel)
private theorem p410741 : Nat.Prime 410741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (1867, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1867 .nil)))) (by decide +kernel)
private theorem p4653695531 : Nat.Prime 4653695531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (103, 1), (410741, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p103 (.cons p410741 .nil))))) (by decide +kernel)
private theorem row17053 : Covered 17053 17054 :=
  one (certified_pair (j:=17053) (d:=9) p4653695513 p4653695531 (by decide +kernel))
private theorem p77323 : Nat.Prime 77323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (263, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p263 .nil)))) (by decide +kernel)
private theorem p309293 : Nat.Prime 309293 :=
  certified_prime (a:=2) (f:=[(2, 2), (77323, 1)]) (.cons p2 (.cons p77323 .nil)) (by decide +kernel)
private theorem p211556413 : Nat.Prime 211556413 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (19, 1), (309293, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p309293 .nil)))) (by decide +kernel)
private theorem p4654241087 : Nat.Prime 4654241087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (211556413, 1)]) (.cons p2 (.cons p11 (.cons p211556413 .nil))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p16447 : Nat.Prime 16447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2741, 1)]) (.cons p2 (.cons p3 (.cons p2741 .nil))) (by decide +kernel)
private theorem p1282867 : Nat.Prime 1282867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (16447, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p16447 .nil)))) (by decide +kernel)
private theorem p4654241477 : Nat.Prime 4654241477 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (907, 1), (1282867, 1)]) (.cons p2 (.cons p907 (.cons p1282867 .nil))) (by decide +kernel)
private theorem row17054 : Covered 17054 17055 :=
  one (certified_pair (j:=17054) (d:=195) p4654241087 p4654241477 (by decide +kernel))
private theorem p4654786501 : Nat.Prime 4654786501 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 2), (3, 5), (5, 3), (7, 1), (13, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p421 .nil)))))) (by decide +kernel)
private theorem p21001 : Nat.Prime 21001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4654787647 : Nat.Prime 4654787647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (41, 1), (53, 1), (21001, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p53 (.cons p21001 .nil)))))) (by decide +kernel)
private theorem row17055 : Covered 17055 17056 :=
  one (certified_pair (j:=17055) (d:=573) p4654786501 p4654787647 (by decide +kernel))
private theorem p1256161 : Nat.Prime 1256161 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 1), (5, 1), (2617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2617 .nil)))) (by decide +kernel)
private theorem p4655332667 : Nat.Prime 4655332667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (109, 1), (1256161, 1)]) (.cons p2 (.cons p17 (.cons p109 (.cons p1256161 .nil)))) (by decide +kernel)
private theorem p81937 : Nat.Prime 81937 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p8685323 : Nat.Prime 8685323 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (81937, 1)]) (.cons p2 (.cons p53 (.cons p81937 .nil))) (by decide +kernel)
private theorem p4655333129 : Nat.Prime 4655333129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (67, 1), (8685323, 1)]) (.cons p2 (.cons p67 (.cons p8685323 .nil))) (by decide +kernel)
private theorem row17056 : Covered 17056 17057 :=
  one (certified_pair (j:=17056) (d:=231) p4655332667 p4655333129 (by decide +kernel))
private theorem p8713 : Nat.Prime 8713 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p465587869 : Nat.Prime 465587869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1), (73, 1), (8713, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p73 (.cons p8713 .nil))))) (by decide +kernel)
private theorem p4655878691 : Nat.Prime 4655878691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (465587869, 1)]) (.cons p2 (.cons p5 (.cons p465587869 .nil))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p101603 : Nat.Prime 101603 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (1373, 1)]) (.cons p2 (.cons p37 (.cons p1373 .nil))) (by decide +kernel)
private theorem p203207 : Nat.Prime 203207 :=
  certified_prime (a:=5) (f:=[(2, 1), (101603, 1)]) (.cons p2 (.cons p101603 .nil)) (by decide +kernel)
private theorem p145496213 : Nat.Prime 145496213 :=
  certified_prime (a:=2) (f:=[(2, 2), (179, 1), (203207, 1)]) (.cons p2 (.cons p179 (.cons p203207 .nil))) (by decide +kernel)
private theorem p4655878817 : Nat.Prime 4655878817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (145496213, 1)]) (.cons p2 (.cons p145496213 .nil)) (by decide +kernel)
private theorem row17057 : Covered 17057 17058 :=
  one (certified_pair (j:=17057) (d:=63) p4655878691 p4655878817 (by decide +kernel))
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p25869023 : Nat.Prime 25869023 :=
  certified_prime (a:=5) (f:=[(2, 1), (59, 1), (211, 1), (1039, 1)]) (.cons p2 (.cons p59 (.cons p211 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p4656424141 : Nat.Prime 4656424141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (25869023, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p25869023 .nil)))) (by decide +kernel)
private theorem p8219 : Nat.Prime 8219 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (587, 1)]) (.cons p2 (.cons p7 (.cons p587 .nil))) (by decide +kernel)
private theorem p776070857 : Nat.Prime 776070857 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (29, 1), (37, 1), (8219, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p37 (.cons p8219 .nil))))) (by decide +kernel)
private theorem p4656425143 : Nat.Prime 4656425143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (776070857, 1)]) (.cons p2 (.cons p3 (.cons p776070857 .nil))) (by decide +kernel)
private theorem row17058 : Covered 17058 17059 :=
  one (certified_pair (j:=17058) (d:=501) p4656424141 p4656425143 (by decide +kernel))
private theorem p7993 : Nat.Prime 7993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p95917 : Nat.Prime 95917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7993, 1)]) (.cons p2 (.cons p3 (.cons p7993 .nil))) (by decide +kernel)
private theorem p575503 : Nat.Prime 575503 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (95917, 1)]) (.cons p2 (.cons p3 (.cons p95917 .nil))) (by decide +kernel)
private theorem p4656970277 : Nat.Prime 4656970277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 2), (575503, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p575503 .nil)))) (by decide +kernel)
private theorem p6828403 : Nat.Prime 6828403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (367, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 (.cons p443 .nil))))) (by decide +kernel)
private theorem p4656970847 : Nat.Prime 4656970847 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (31, 1), (6828403, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p6828403 .nil)))) (by decide +kernel)
private theorem row17059 : Covered 17059 17060 :=
  one (certified_pair (j:=17059) (d:=285) p4656970277 p4656970847 (by decide +kernel))
private theorem p42193 : Nat.Prime 42193 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 2), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p4657516499 : Nat.Prime 4657516499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (97, 1), (569, 1), (42193, 1)]) (.cons p2 (.cons p97 (.cons p569 (.cons p42193 .nil)))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p17539 : Nat.Prime 17539 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4657516529 : Nat.Prime 4657516529 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (2371, 1), (17539, 1)]) (.cons p2 (.cons p7 (.cons p2371 (.cons p17539 .nil)))) (by decide +kernel)
private theorem row17060 : Covered 17060 17061 :=
  one (certified_pair (j:=17060) (d:=15) p4657516499 p4657516529 (by decide +kernel))
private theorem p27919 : Nat.Prime 27919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p4658061799 : Nat.Prime 4658061799 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (23, 1), (31, 1), (27919, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p31 (.cons p27919 .nil)))))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p79397 : Nat.Prime 79397 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (863, 1)]) (.cons p2 (.cons p23 (.cons p863 .nil))) (by decide +kernel)
private theorem p4658063197 : Nat.Prime 4658063197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (4889, 1), (79397, 1)]) (.cons p2 (.cons p3 (.cons p4889 (.cons p79397 .nil)))) (by decide +kernel)
private theorem row17061 : Covered 17061 17062 :=
  one (certified_pair (j:=17061) (d:=699) p4658061799 p4658063197 (by decide +kernel))
private theorem p349483 : Nat.Prime 349483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (53, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p157 .nil))))) (by decide +kernel)
private theorem p4658608391 : Nat.Prime 4658608391 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (31, 1), (43, 1), (349483, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p43 (.cons p349483 .nil))))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p18523 : Nat.Prime 18523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p105877469 : Nat.Prime 105877469 :=
  certified_prime (a:=2) (f:=[(2, 2), (1429, 1), (18523, 1)]) (.cons p2 (.cons p1429 (.cons p18523 .nil))) (by decide +kernel)
private theorem p4658608637 : Nat.Prime 4658608637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (105877469, 1)]) (.cons p2 (.cons p11 (.cons p105877469 .nil))) (by decide +kernel)
private theorem row17062 : Covered 17062 17063 :=
  one (certified_pair (j:=17062) (d:=123) p4658608391 p4658608637 (by decide +kernel))
private theorem p36833 : Nat.Prime 36833 :=
  certified_prime (a:=3) (f:=[(2, 5), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p63247 : Nat.Prime 63247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (83, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p127 .nil)))) (by decide +kernel)
private theorem p4659153503 : Nat.Prime 4659153503 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (36833, 1), (63247, 1)]) (.cons p2 (.cons p36833 (.cons p63247 .nil))) (by decide +kernel)
private theorem p16639841 : Nat.Prime 16639841 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (83, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 (.cons p179 .nil))))) (by decide +kernel)
private theorem p33279683 : Nat.Prime 33279683 :=
  certified_prime (a:=2) (f:=[(2, 1), (16639841, 1)]) (.cons p2 (.cons p16639841 .nil)) (by decide +kernel)
private theorem p4659155621 : Nat.Prime 4659155621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (33279683, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p33279683 .nil)))) (by decide +kernel)
private theorem row17063 : Covered 17063 17064 :=
  one (certified_pair (j:=17063) (d:=1059) p4659153503 p4659155621 (by decide +kernel))
private theorem p3109 : Nat.Prime 3109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p12437 : Nat.Prime 12437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3109, 1)]) (.cons p2 (.cons p3109 .nil)) (by decide +kernel)
private theorem p1666559 : Nat.Prime 1666559 :=
  certified_prime (a:=11) (f:=[(2, 1), (67, 1), (12437, 1)]) (.cons p2 (.cons p67 (.cons p12437 .nil))) (by decide +kernel)
private theorem p3333119 : Nat.Prime 3333119 :=
  certified_prime (a:=11) (f:=[(2, 1), (1666559, 1)]) (.cons p2 (.cons p1666559 .nil)) (by decide +kernel)
private theorem p4659700363 : Nat.Prime 4659700363 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 1), (233, 1), (3333119, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p3333119 .nil)))) (by decide +kernel)
private theorem p2677 : Nat.Prime 2677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p10709 : Nat.Prime 10709 :=
  certified_prime (a:=2) (f:=[(2, 2), (2677, 1)]) (.cons p2 (.cons p2677 .nil)) (by decide +kernel)
private theorem p5547263 : Nat.Prime 5547263 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (10709, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p10709 .nil)))) (by decide +kernel)
private theorem p4659700921 : Nat.Prime 4659700921 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (5547263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5547263 .nil))))) (by decide +kernel)
private theorem row17064 : Covered 17064 17065 :=
  one (certified_pair (j:=17064) (d:=279) p4659700363 p4659700921 (by decide +kernel))
private theorem p4688377 : Nat.Prime 4688377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (43, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p43 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p4660246739 : Nat.Prime 4660246739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (71, 1), (4688377, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p4688377 .nil)))) (by decide +kernel)
private theorem p14737 : Nat.Prime 14737 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p88423 : Nat.Prime 88423 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (14737, 1)]) (.cons p2 (.cons p3 (.cons p14737 .nil))) (by decide +kernel)
private theorem p4774843 : Nat.Prime 4774843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (88423, 1)]) (.cons p2 (.cons p3 (.cons p88423 .nil))) (by decide +kernel)
private theorem p4660246769 : Nat.Prime 4660246769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (61, 1), (4774843, 1)]) (.cons p2 (.cons p61 (.cons p4774843 .nil))) (by decide +kernel)
private theorem row17065 : Covered 17065 17066 :=
  one (certified_pair (j:=17065) (d:=15) p4660246739 p4660246769 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p125777 : Nat.Prime 125777 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (1123, 1)]) (.cons p2 (.cons p7 (.cons p1123 .nil))) (by decide +kernel)
private theorem p1165198129 : Nat.Prime 1165198129 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (193, 1), (125777, 1)]) (.cons p2 (.cons p3 (.cons p193 (.cons p125777 .nil)))) (by decide +kernel)
private theorem p4660792517 : Nat.Prime 4660792517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1165198129, 1)]) (.cons p2 (.cons p1165198129 .nil)) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p30491 : Nat.Prime 30491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3049, 1)]) (.cons p2 (.cons p5 (.cons p3049 .nil))) (by decide +kernel)
private theorem p4660793279 : Nat.Prime 4660793279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (23, 1), (3323, 1), (30491, 1)]) (.cons p2 (.cons p23 (.cons p3323 (.cons p30491 .nil)))) (by decide +kernel)
private theorem row17066 : Covered 17066 17067 :=
  one (certified_pair (j:=17066) (d:=381) p4660792517 p4660793279 (by decide +kernel))
private theorem p18919 : Nat.Prime 18919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1051, 1)]) (.cons p2 (.cons p3 (.cons p1051 .nil))) (by decide +kernel)
private theorem p4661338897 : Nat.Prime 4661338897 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 2), (29, 1), (59, 1), (18919, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 (.cons p18919 .nil))))) (by decide +kernel)
private theorem p105341 : Nat.Prime 105341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p229 .nil)))) (by decide +kernel)
private theorem p4661339251 : Nat.Prime 4661339251 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (59, 1), (105341, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p105341 .nil))))) (by decide +kernel)
private theorem row17067 : Covered 17067 17068 :=
  one (certified_pair (j:=17067) (d:=177) p4661338897 p4661339251 (by decide +kernel))
private theorem p351257 : Nat.Prime 351257 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 2), (83, 1)]) (.cons p2 (.cons p23 (.cons p83 .nil))) (by decide +kernel)
private theorem p2107543 : Nat.Prime 2107543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (351257, 1)]) (.cons p2 (.cons p3 (.cons p351257 .nil))) (by decide +kernel)
private theorem p4661885117 : Nat.Prime 4661885117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (79, 1), (2107543, 1)]) (.cons p2 (.cons p7 (.cons p79 (.cons p2107543 .nil)))) (by decide +kernel)
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p41233 : Nat.Prime 41233 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (859, 1)]) (.cons p2 (.cons p3 (.cons p859 .nil))) (by decide +kernel)
private theorem p56531 : Nat.Prime 56531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5653, 1)]) (.cons p2 (.cons p5 (.cons p5653 .nil))) (by decide +kernel)
private theorem p4661885447 : Nat.Prime 4661885447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (41233, 1), (56531, 1)]) (.cons p2 (.cons p41233 (.cons p56531 .nil))) (by decide +kernel)
private theorem row17068 : Covered 17068 17069 :=
  one (certified_pair (j:=17068) (d:=165) p4661885117 p4661885447 (by decide +kernel))
private theorem p7649 : Nat.Prime 7649 :=
  certified_prime (a:=3) (f:=[(2, 5), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p15299 : Nat.Prime 15299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7649, 1)]) (.cons p2 (.cons p7649 .nil)) (by decide +kernel)
private theorem p4662431447 : Nat.Prime 4662431447 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (15299, 1), (152377, 1)]) (.cons p2 (.cons p15299 (.cons p152377 .nil))) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p5501 : Nat.Prime 5501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p1155211 : Nat.Prime 1155211 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (5501, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5501 .nil))))) (by decide +kernel)
private theorem p4662431597 : Nat.Prime 4662431597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1009, 1), (1155211, 1)]) (.cons p2 (.cons p1009 (.cons p1155211 .nil))) (by decide +kernel)
private theorem row17069 : Covered 17069 17070 :=
  one (certified_pair (j:=17069) (d:=75) p4662431447 p4662431597 (by decide +kernel))
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p6476357 : Nat.Prime 6476357 :=
  certified_prime (a:=2) (f:=[(2, 2), (467, 1), (3467, 1)]) (.cons p2 (.cons p467 (.cons p3467 .nil))) (by decide +kernel)
private theorem p155432569 : Nat.Prime 155432569 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (6476357, 1)]) (.cons p2 (.cons p3 (.cons p6476357 .nil))) (by decide +kernel)
private theorem p4662977071 : Nat.Prime 4662977071 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (155432569, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p155432569 .nil)))) (by decide +kernel)
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p114221 : Nat.Prime 114221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5711, 1)]) (.cons p2 (.cons p5 (.cons p5711 .nil))) (by decide +kernel)
private theorem p228443 : Nat.Prime 228443 :=
  certified_prime (a:=2) (f:=[(2, 1), (114221, 1)]) (.cons p2 (.cons p114221 .nil)) (by decide +kernel)
private theorem p4662978517 : Nat.Prime 4662978517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 6), (7, 1), (228443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p228443 .nil)))) (by decide +kernel)
private theorem row17070 : Covered 17070 17071 :=
  one (certified_pair (j:=17070) (d:=723) p4662977071 p4662978517 (by decide +kernel))
private theorem p2068999 : Nat.Prime 2068999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (5653, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p5653 .nil)))) (by decide +kernel)
private theorem p4663523747 : Nat.Prime 4663523747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (23, 1), (2068999, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p2068999 .nil)))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p15791 : Nat.Prime 15791 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (1579, 1)]) (.cons p2 (.cons p5 (.cons p1579 .nil))) (by decide +kernel)
private theorem p4663524449 : Nat.Prime 4663524449 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (839, 1), (15791, 1)]) (.cons p2 (.cons p11 (.cons p839 (.cons p15791 .nil)))) (by decide +kernel)
private theorem row17071 : Covered 17071 17072 :=
  one (certified_pair (j:=17071) (d:=351) p4663523747 p4663524449 (by decide +kernel))
private theorem p5003 : Nat.Prime 5003 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p41 (.cons p61 .nil))) (by decide +kernel)
private theorem p10007 : Nat.Prime 10007 :=
  certified_prime (a:=5) (f:=[(2, 1), (5003, 1)]) (.cons p2 (.cons p5003 .nil)) (by decide +kernel)
private theorem p600421 : Nat.Prime 600421 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (10007, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10007 .nil)))) (by decide +kernel)
private theorem p4664070329 : Nat.Prime 4664070329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (971, 1), (600421, 1)]) (.cons p2 (.cons p971 (.cons p600421 .nil))) (by decide +kernel)
private theorem p206083 : Nat.Prime 206083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (107, 2)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p56878909 : Nat.Prime 56878909 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (23, 1), (206083, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p206083 .nil)))) (by decide +kernel)
private theorem p4664070539 : Nat.Prime 4664070539 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (41, 1), (56878909, 1)]) (.cons p2 (.cons p41 (.cons p56878909 .nil))) (by decide +kernel)
private theorem row17072 : Covered 17072 17073 :=
  one (certified_pair (j:=17072) (d:=105) p4664070329 p4664070539 (by decide +kernel))
private theorem p2024573 : Nat.Prime 2024573 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (47, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p89 .nil)))) (by decide +kernel)
private theorem p4664616193 : Nat.Prime 4664616193 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 8), (3, 2), (2024573, 1)]) (.cons p2 (.cons p3 (.cons p2024573 .nil))) (by decide +kernel)
private theorem p1968193 : Nat.Prime 1968193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 3), (17, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4664617411 : Nat.Prime 4664617411 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (79, 1), (1968193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 (.cons p1968193 .nil))))) (by decide +kernel)
private theorem row17073 : Covered 17073 17074 :=
  one (certified_pair (j:=17073) (d:=609) p4664616193 p4664617411 (by decide +kernel))
private theorem p4665162881 : Nat.Prime 4665162881 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 7), (5, 1), (7, 1), (43, 1), (61, 1), (397, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p61 (.cons p397 .nil)))))) (by decide +kernel)
private theorem p19001 : Nat.Prime 19001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p122761 : Nat.Prime 122761 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p4665163523 : Nat.Prime 4665163523 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19001, 1), (122761, 1)]) (.cons p2 (.cons p19001 (.cons p122761 .nil))) (by decide +kernel)
private theorem row17074 : Covered 17074 17075 :=
  one (certified_pair (j:=17074) (d:=321) p4665162881 p4665163523 (by decide +kernel))
private theorem p83233 : Nat.Prime 83233 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4665709049 : Nat.Prime 4665709049 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (7, 2), (11, 1), (13, 1), (83233, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p83233 .nil))))) (by decide +kernel)
private theorem p7802191 : Nat.Prime 7802191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (11, 1), (37, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p4665710219 : Nat.Prime 4665710219 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (13, 1), (23, 1), (7802191, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p7802191 .nil)))) (by decide +kernel)
private theorem row17075 : Covered 17075 17076 :=
  one (certified_pair (j:=17075) (d:=585) p4665709049 p4665710219 (by decide +kernel))
private theorem p16561 : Nat.Prime 16561 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p165611 : Nat.Prime 165611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (16561, 1)]) (.cons p2 (.cons p5 (.cons p16561 .nil))) (by decide +kernel)
private theorem p4666255537 : Nat.Prime 4666255537 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (587, 1), (165611, 1)]) (.cons p2 (.cons p3 (.cons p587 (.cons p165611 .nil)))) (by decide +kernel)
private theorem p31147 : Nat.Prime 31147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p179 .nil)))) (by decide +kernel)
private theorem p4666256659 : Nat.Prime 4666256659 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (29, 1), (41, 1), (31147, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p41 (.cons p31147 .nil)))))) (by decide +kernel)
private theorem row17076 : Covered 17076 17077 :=
  one (certified_pair (j:=17076) (d:=561) p4666255537 p4666256659 (by decide +kernel))
private theorem p17333 : Nat.Prime 17333 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (619, 1)]) (.cons p2 (.cons p7 (.cons p619 .nil))) (by decide +kernel)
private theorem p34667 : Nat.Prime 34667 :=
  certified_prime (a:=2) (f:=[(2, 1), (17333, 1)]) (.cons p2 (.cons p17333 .nil)) (by decide +kernel)
private theorem p4666802207 : Nat.Prime 4666802207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (29, 1), (211, 1), (34667, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p211 (.cons p34667 .nil))))) (by decide +kernel)
private theorem p220757 : Nat.Prime 220757 :=
  certified_prime (a:=2) (f:=[(2, 2), (229, 1), (241, 1)]) (.cons p2 (.cons p229 (.cons p241 .nil))) (by decide +kernel)
private theorem p4666802981 : Nat.Prime 4666802981 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (151, 1), (220757, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p151 (.cons p220757 .nil))))) (by decide +kernel)
private theorem row17077 : Covered 17077 17078 :=
  one (certified_pair (j:=17077) (d:=387) p4666802207 p4666802981 (by decide +kernel))
private theorem p454199 : Nat.Prime 454199 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (41, 1), (191, 1)]) (.cons p2 (.cons p29 (.cons p41 (.cons p191 .nil)))) (by decide +kernel)
private theorem p2333674463 : Nat.Prime 2333674463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (367, 1), (454199, 1)]) (.cons p2 (.cons p7 (.cons p367 (.cons p454199 .nil)))) (by decide +kernel)
private theorem p4667348927 : Nat.Prime 4667348927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2333674463, 1)]) (.cons p2 (.cons p2333674463 .nil)) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p120181 : Nat.Prime 120181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2003 .nil)))) (by decide +kernel)
private theorem p4667349317 : Nat.Prime 4667349317 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (19, 1), (73, 1), (120181, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p73 (.cons p120181 .nil))))) (by decide +kernel)
private theorem row17078 : Covered 17078 17079 :=
  one (certified_pair (j:=17078) (d:=195) p4667348927 p4667349317 (by decide +kernel))
private theorem p38903 : Nat.Prime 38903 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (367, 1)]) (.cons p2 (.cons p53 (.cons p367 .nil))) (by decide +kernel)
private theorem p2567599 : Nat.Prime 2567599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (38903, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p38903 .nil)))) (by decide +kernel)
private theorem p4667894983 : Nat.Prime 4667894983 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (101, 1), (2567599, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p2567599 .nil)))) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p4667896381 : Nat.Prime 4667896381 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (17, 1), (173, 1), (3779, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p173 (.cons p3779 .nil))))))) (by decide +kernel)
private theorem row17079 : Covered 17079 17080 :=
  one (certified_pair (j:=17079) (d:=699) p4667894983 p4667896381 (by decide +kernel))
private theorem p99223 : Nat.Prime 99223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p719 .nil)))) (by decide +kernel)
private theorem p4668442151 : Nat.Prime 4668442151 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (941, 1), (99223, 1)]) (.cons p2 (.cons p5 (.cons p941 (.cons p99223 .nil)))) (by decide +kernel)
private theorem p37648729 : Nat.Prime 37648729 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (13, 1), (19, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p29 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p4668442397 : Nat.Prime 4668442397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (31, 1), (37648729, 1)]) (.cons p2 (.cons p31 (.cons p37648729 .nil))) (by decide +kernel)
private theorem row17080 : Covered 17080 17081 :=
  one (certified_pair (j:=17080) (d:=123) p4668442151 p4668442397 (by decide +kernel))
private theorem p1657 : Nat.Prime 1657 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p22013 : Nat.Prime 22013 :=
  certified_prime (a:=2) (f:=[(2, 2), (5503, 1)]) (.cons p2 (.cons p5503 .nil)) (by decide +kernel)
private theorem p44027 : Nat.Prime 44027 :=
  certified_prime (a:=2) (f:=[(2, 1), (22013, 1)]) (.cons p2 (.cons p22013 .nil)) (by decide +kernel)
private theorem p352217 : Nat.Prime 352217 :=
  certified_prime (a:=3) (f:=[(2, 3), (44027, 1)]) (.cons p2 (.cons p44027 .nil)) (by decide +kernel)
private theorem p4668988553 : Nat.Prime 4668988553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (1657, 1), (352217, 1)]) (.cons p2 (.cons p1657 (.cons p352217 .nil))) (by decide +kernel)
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p137323213 : Nat.Prime 137323213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (53, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p53 (.cons p977 .nil)))))) (by decide +kernel)
private theorem p4668989243 : Nat.Prime 4668989243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (137323213, 1)]) (.cons p2 (.cons p17 (.cons p137323213 .nil))) (by decide +kernel)
private theorem row17081 : Covered 17081 17082 :=
  one (certified_pair (j:=17081) (d:=345) p4668988553 p4668989243 (by decide +kernel))
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p1365361 : Nat.Prime 1365361 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (5689, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p5689 .nil)))) (by decide +kernel)
private theorem p8192167 : Nat.Prime 8192167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1365361, 1)]) (.cons p2 (.cons p3 (.cons p1365361 .nil))) (by decide +kernel)
private theorem p4669535191 : Nat.Prime 4669535191 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (8192167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p8192167 .nil))))) (by decide +kernel)
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p4669535917 : Nat.Prime 4669535917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (197, 1), (14009, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p197 (.cons p14009 .nil))))) (by decide +kernel)
private theorem row17082 : Covered 17082 17083 :=
  one (certified_pair (j:=17082) (d:=363) p4669535191 p4669535917 (by decide +kernel))
private theorem p3797 : Nat.Prime 3797 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (73, 1)]) (.cons p2 (.cons p13 (.cons p73 .nil))) (by decide +kernel)
private theorem p6833 : Nat.Prime 6833 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p467008219 : Nat.Prime 467008219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (3797, 1), (6833, 1)]) (.cons p2 (.cons p3 (.cons p3797 (.cons p6833 .nil)))) (by decide +kernel)
private theorem p4670082191 : Nat.Prime 4670082191 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (467008219, 1)]) (.cons p2 (.cons p5 (.cons p467008219 .nil))) (by decide +kernel)
private theorem p1410049 : Nat.Prime 1410049 :=
  certified_prime (a:=19) (f:=[(2, 10), (3, 4), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1167520573 : Nat.Prime 1167520573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (1410049, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1410049 .nil)))) (by decide +kernel)
private theorem p4670082293 : Nat.Prime 4670082293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1167520573, 1)]) (.cons p2 (.cons p1167520573 .nil)) (by decide +kernel)
private theorem row17083 : Covered 17083 17084 :=
  one (certified_pair (j:=17083) (d:=51) p4670082191 p4670082293 (by decide +kernel))
private theorem p5479 : Nat.Prime 5479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p6089 : Nat.Prime 6089 :=
  certified_prime (a:=3) (f:=[(2, 3), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p4670628341 : Nat.Prime 4670628341 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (5479, 1), (6089, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5479 (.cons p6089 .nil))))) (by decide +kernel)
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p233531479 : Nat.Prime 233531479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1303, 1), (3319, 1)]) (.cons p2 (.cons p3 (.cons p1303 (.cons p3319 .nil)))) (by decide +kernel)
private theorem p2335314791 : Nat.Prime 2335314791 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (233531479, 1)]) (.cons p2 (.cons p5 (.cons p233531479 .nil))) (by decide +kernel)
private theorem p4670629583 : Nat.Prime 4670629583 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2335314791, 1)]) (.cons p2 (.cons p2335314791 .nil)) (by decide +kernel)
private theorem row17084 : Covered 17084 17085 :=
  one (certified_pair (j:=17084) (d:=621) p4670628341 p4670629583 (by decide +kernel))
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p346013 : Nat.Prime 346013 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (3761, 1)]) (.cons p2 (.cons p23 (.cons p3761 .nil))) (by decide +kernel)
private theorem p778529251 : Nat.Prime 778529251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (346013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p346013 .nil)))) (by decide +kernel)
private theorem p4671175507 : Nat.Prime 4671175507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (778529251, 1)]) (.cons p2 (.cons p3 (.cons p778529251 .nil))) (by decide +kernel)
private theorem p4201 : Nat.Prime 4201 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4671175921 : Nat.Prime 4671175921 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (41, 1), (113, 1), (4201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p113 (.cons p4201 .nil)))))) (by decide +kernel)
private theorem row17085 : Covered 17085 17086 :=
  one (certified_pair (j:=17085) (d:=207) p4671175507 p4671175921 (by decide +kernel))
private theorem p175523 : Nat.Prime 175523 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (31, 1), (149, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p149 .nil)))) (by decide +kernel)
private theorem p2106277 : Nat.Prime 2106277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (175523, 1)]) (.cons p2 (.cons p3 (.cons p175523 .nil))) (by decide +kernel)
private theorem p4671722387 : Nat.Prime 4671722387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1109, 1), (2106277, 1)]) (.cons p2 (.cons p1109 (.cons p2106277 .nil))) (by decide +kernel)
private theorem p41711809 : Nat.Prime 41711809 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (89, 1), (2441, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p2441 .nil)))) (by decide +kernel)
private theorem p4671722609 : Nat.Prime 4671722609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (41711809, 1)]) (.cons p2 (.cons p7 (.cons p41711809 .nil))) (by decide +kernel)
private theorem row17086 : Covered 17086 17087 :=
  one (certified_pair (j:=17086) (d:=111) p4671722387 p4671722609 (by decide +kernel))
private theorem p7297 : Nat.Prime 7297 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p4672269101 : Nat.Prime 4672269101 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (19, 1), (337, 1), (7297, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p337 (.cons p7297 .nil))))) (by decide +kernel)
private theorem p34687 : Nat.Prime 34687 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (41, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p47 .nil)))) (by decide +kernel)
private theorem p67349 : Nat.Prime 67349 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (149, 1)]) (.cons p2 (.cons p113 (.cons p149 .nil))) (by decide +kernel)
private theorem p4672269527 : Nat.Prime 4672269527 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (34687, 1), (67349, 1)]) (.cons p2 (.cons p34687 (.cons p67349 .nil))) (by decide +kernel)
private theorem row17087 : Covered 17087 17088 :=
  one (certified_pair (j:=17087) (d:=213) p4672269101 p4672269527 (by decide +kernel))
private theorem p4672816021 : Nat.Prime 4672816021 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (43, 1), (53, 1), (3797, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p53 (.cons p3797 .nil)))))) (by decide +kernel)
private theorem p1444903 : Nat.Prime 1444903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (281, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p857 .nil)))) (by decide +kernel)
private theorem p4672816303 : Nat.Prime 4672816303 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (1444903, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1444903 .nil))))) (by decide +kernel)
private theorem row17088 : Covered 17088 17089 :=
  one (certified_pair (j:=17088) (d:=141) p4672816021 p4672816303 (by decide +kernel))
private theorem p5297 : Nat.Prime 5297 :=
  certified_prime (a:=3) (f:=[(2, 4), (331, 1)]) (.cons p2 (.cons p331 .nil)) (by decide +kernel)
private theorem p4673363003 : Nat.Prime 4673363003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (11, 1), (17, 1), (337, 1), (5297, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p337 (.cons p5297 .nil)))))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p116834077 : Nat.Prime 116834077 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 4), (211, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p1709 .nil)))) (by decide +kernel)
private theorem p4673363081 : Nat.Prime 4673363081 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (116834077, 1)]) (.cons p2 (.cons p5 (.cons p116834077 .nil))) (by decide +kernel)
private theorem row17089 : Covered 17089 17090 :=
  one (certified_pair (j:=17089) (d:=39) p4673363003 p4673363081 (by decide +kernel))
private theorem p541087 : Nat.Prime 541087 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p991 .nil))))) (by decide +kernel)
private theorem p4673909507 : Nat.Prime 4673909507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (617, 1), (541087, 1)]) (.cons p2 (.cons p7 (.cons p617 (.cons p541087 .nil)))) (by decide +kernel)
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p4673910401 : Nat.Prime 4673910401 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (5, 2), (449, 1), (3253, 1)]) (.cons p2 (.cons p5 (.cons p449 (.cons p3253 .nil)))) (by decide +kernel)
private theorem row17090 : Covered 17090 17091 :=
  one (certified_pair (j:=17090) (d:=447) p4673909507 p4673910401 (by decide +kernel))
private theorem p4674456889 : Nat.Prime 4674456889 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (23, 1), (73, 1), (311, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p73 (.cons p311 (.cons p373 .nil)))))) (by decide +kernel)
private theorem p746957 : Nat.Prime 746957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1), (103, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4674456907 : Nat.Prime 4674456907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (149, 1), (746957, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 (.cons p746957 .nil))))) (by decide +kernel)
private theorem row17091 : Covered 17091 17092 :=
  one (certified_pair (j:=17091) (d:=9) p4674456889 p4674456907 (by decide +kernel))
private theorem p1826173 : Nat.Prime 1826173 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 3), (37, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p457 .nil)))) (by decide +kernel)
private theorem p29218769 : Nat.Prime 29218769 :=
  certified_prime (a:=3) (f:=[(2, 4), (1826173, 1)]) (.cons p2 (.cons p1826173 .nil)) (by decide +kernel)
private theorem p58437539 : Nat.Prime 58437539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29218769, 1)]) (.cons p2 (.cons p29218769 .nil)) (by decide +kernel)
private theorem p4675003121 : Nat.Prime 4675003121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (58437539, 1)]) (.cons p2 (.cons p5 (.cons p58437539 .nil))) (by decide +kernel)
private theorem p10061 : Nat.Prime 10061 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p232333 : Nat.Prime 232333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (19, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p4675004627 : Nat.Prime 4675004627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (10061, 1), (232333, 1)]) (.cons p2 (.cons p10061 (.cons p232333 .nil))) (by decide +kernel)
private theorem row17092 : Covered 17092 17093 :=
  one (certified_pair (j:=17092) (d:=753) p4675003121 p4675004627 (by decide +kernel))
private theorem p10891 : Nat.Prime 10891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11348423 : Nat.Prime 11348423 :=
  certified_prime (a:=5) (f:=[(2, 1), (521, 1), (10891, 1)]) (.cons p2 (.cons p521 (.cons p10891 .nil))) (by decide +kernel)
private theorem p22696847 : Nat.Prime 22696847 :=
  certified_prime (a:=5) (f:=[(2, 1), (11348423, 1)]) (.cons p2 (.cons p11348423 .nil)) (by decide +kernel)
private theorem p4675550483 : Nat.Prime 4675550483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (103, 1), (22696847, 1)]) (.cons p2 (.cons p103 (.cons p22696847 .nil))) (by decide +kernel)
private theorem p86201 : Nat.Prime 86201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (431, 1)]) (.cons p2 (.cons p5 (.cons p431 .nil))) (by decide +kernel)
private theorem p517207 : Nat.Prime 517207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (86201, 1)]) (.cons p2 (.cons p3 (.cons p86201 .nil))) (by decide +kernel)
private theorem p4675551281 : Nat.Prime 4675551281 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (113, 1), (517207, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p517207 .nil)))) (by decide +kernel)
private theorem row17093 : Covered 17093 17094 :=
  one (certified_pair (j:=17093) (d:=399) p4675550483 p4675551281 (by decide +kernel))
private theorem p4676097421 : Nat.Prime 4676097421 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (157, 1), (337, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p157 (.cons p337 (.cons p491 .nil)))))) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1424771 : Nat.Prime 1424771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 3), (29, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p29 .nil)))) (by decide +kernel)
private theorem p4676098423 : Nat.Prime 4676098423 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (547, 1), (1424771, 1)]) (.cons p2 (.cons p3 (.cons p547 (.cons p1424771 .nil)))) (by decide +kernel)
private theorem row17094 : Covered 17094 17095 :=
  one (certified_pair (j:=17094) (d:=501) p4676097421 p4676098423 (by decide +kernel))
private theorem p18679 : Nat.Prime 18679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p224149 : Nat.Prime 224149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (18679, 1)]) (.cons p2 (.cons p3 (.cons p18679 .nil))) (by decide +kernel)
private theorem p146145149 : Nat.Prime 146145149 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1), (224149, 1)]) (.cons p2 (.cons p163 (.cons p224149 .nil))) (by decide +kernel)
private theorem p4676644769 : Nat.Prime 4676644769 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (146145149, 1)]) (.cons p2 (.cons p146145149 .nil)) (by decide +kernel)
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4676645219 : Nat.Prime 4676645219 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (101, 1), (109, 1), (1597, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p101 (.cons p109 (.cons p1597 .nil)))))) (by decide +kernel)
private theorem row17095 : Covered 17095 17096 :=
  one (certified_pair (j:=17095) (d:=225) p4676644769 p4676645219 (by decide +kernel))
private theorem p11813 : Nat.Prime 11813 :=
  certified_prime (a:=2) (f:=[(2, 2), (2953, 1)]) (.cons p2 (.cons p2953 .nil)) (by decide +kernel)
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p12373 : Nat.Prime 12373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p1031 .nil))) (by decide +kernel)
private theorem p4677191969 : Nat.Prime 4677191969 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11813, 1), (12373, 1)]) (.cons p2 (.cons p11813 (.cons p12373 .nil))) (by decide +kernel)
private theorem p9091 : Nat.Prime 9091 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101 .nil)))) (by decide +kernel)
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9187 : Nat.Prime 9187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p36749 : Nat.Prime 36749 :=
  certified_prime (a:=2) (f:=[(2, 2), (9187, 1)]) (.cons p2 (.cons p9187 .nil)) (by decide +kernel)
private theorem p4677192227 : Nat.Prime 4677192227 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (9091, 1), (36749, 1)]) (.cons p2 (.cons p7 (.cons p9091 (.cons p36749 .nil)))) (by decide +kernel)
private theorem row17096 : Covered 17096 17097 :=
  one (certified_pair (j:=17096) (d:=129) p4677191969 p4677192227 (by decide +kernel))
private theorem p152419 : Nat.Prime 152419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p191 .nil))))) (by decide +kernel)
private theorem p4677739111 : Nat.Prime 4677739111 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (31, 1), (152419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p152419 .nil)))))) (by decide +kernel)
private theorem p458063 : Nat.Prime 458063 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (47, 1), (443, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p443 .nil)))) (by decide +kernel)
private theorem p4677739357 : Nat.Prime 4677739357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (37, 1), (458063, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 (.cons p458063 .nil))))) (by decide +kernel)
private theorem row17097 : Covered 17097 17098 :=
  one (certified_pair (j:=17097) (d:=123) p4677739111 p4677739357 (by decide +kernel))
private theorem p6277 : Nat.Prime 6277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p523 .nil))) (by decide +kernel)
private theorem p13309 : Nat.Prime 13309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1109, 1)]) (.cons p2 (.cons p3 (.cons p1109 .nil))) (by decide +kernel)
private theorem p372653 : Nat.Prime 372653 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13309, 1)]) (.cons p2 (.cons p7 (.cons p13309 .nil))) (by decide +kernel)
private theorem p4678285763 : Nat.Prime 4678285763 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (6277, 1), (372653, 1)]) (.cons p2 (.cons p6277 (.cons p372653 .nil))) (by decide +kernel)
private theorem p6803 : Nat.Prime 6803 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (179, 1)]) (.cons p2 (.cons p19 (.cons p179 .nil))) (by decide +kernel)
private theorem p4678287041 : Nat.Prime 4678287041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (5, 1), (7, 1), (307, 1), (6803, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p307 (.cons p6803 .nil))))) (by decide +kernel)
private theorem row17098 : Covered 17098 17099 :=
  one (certified_pair (j:=17098) (d:=639) p4678285763 p4678287041 (by decide +kernel))
private theorem p4349 : Nat.Prime 4349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p78283 : Nat.Prime 78283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4349, 1)]) (.cons p2 (.cons p3 (.cons p4349 .nil))) (by decide +kernel)
private theorem p313133 : Nat.Prime 313133 :=
  certified_prime (a:=2) (f:=[(2, 2), (78283, 1)]) (.cons p2 (.cons p78283 .nil)) (by decide +kernel)
private theorem p4678833287 : Nat.Prime 4678833287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (31, 1), (241, 1), (313133, 1)]) (.cons p2 (.cons p31 (.cons p241 (.cons p313133 .nil)))) (by decide +kernel)
private theorem p3229 : Nat.Prime 3229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p269 .nil))) (by decide +kernel)
private theorem p3517 : Nat.Prime 3517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p4678833917 : Nat.Prime 4678833917 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (103, 1), (3229, 1), (3517, 1)]) (.cons p2 (.cons p103 (.cons p3229 (.cons p3517 .nil)))) (by decide +kernel)
private theorem row17099 : Covered 17099 17100 :=
  one (certified_pair (j:=17099) (d:=315) p4678833287 p4678833917 (by decide +kernel))
private theorem p3627427 : Nat.Prime 3627427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (53, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p53 (.cons p61 .nil)))))) (by decide +kernel)
private theorem p4679380831 : Nat.Prime 4679380831 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (43, 1), (3627427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p3627427 .nil))))) (by decide +kernel)
private theorem p4679380837 : Nat.Prime 4679380837 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (13, 2), (877, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p877 .nil)))) (by decide +kernel)
private theorem row17100 : Covered 17100 17101 :=
  one (certified_pair (j:=17100) (d:=3) p4679380831 p4679380837 (by decide +kernel))
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p9319 : Nat.Prime 9319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p1553 .nil))) (by decide +kernel)
private theorem p5231 : Nat.Prime 5231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p31387 : Nat.Prime 31387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5231, 1)]) (.cons p2 (.cons p3 (.cons p5231 .nil))) (by decide +kernel)
private theorem p4679927249 : Nat.Prime 4679927249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (9319, 1), (31387, 1)]) (.cons p2 (.cons p9319 (.cons p31387 .nil))) (by decide +kernel)
private theorem p25537 : Nat.Prime 25537 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p255371 : Nat.Prime 255371 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (25537, 1)]) (.cons p2 (.cons p5 (.cons p25537 .nil))) (by decide +kernel)
private theorem p4679928947 : Nat.Prime 4679928947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (11, 1), (17, 1), (255371, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p17 (.cons p255371 .nil))))) (by decide +kernel)
private theorem row17101 : Covered 17101 17102 :=
  one (certified_pair (j:=17101) (d:=849) p4679927249 p4679928947 (by decide +kernel))
private theorem p584767 : Nat.Prime 584767 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 2), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p80697847 : Nat.Prime 80697847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (584767, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p584767 .nil)))) (by decide +kernel)
private theorem p4680475127 : Nat.Prime 4680475127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (80697847, 1)]) (.cons p2 (.cons p29 (.cons p80697847 .nil))) (by decide +kernel)
private theorem p8821 : Nat.Prime 8821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p88211 : Nat.Prime 88211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (8821, 1)]) (.cons p2 (.cons p5 (.cons p8821 .nil))) (by decide +kernel)
private theorem p4680475661 : Nat.Prime 4680475661 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (379, 1), (88211, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p379 (.cons p88211 .nil))))) (by decide +kernel)
private theorem row17102 : Covered 17102 17103 :=
  one (certified_pair (j:=17102) (d:=267) p4680475127 p4680475661 (by decide +kernel))
private theorem p38651 : Nat.Prime 38651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (773, 1)]) (.cons p2 (.cons p5 (.cons p773 .nil))) (by decide +kernel)
private theorem p4681022611 : Nat.Prime 4681022611 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (367, 1), (38651, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p367 (.cons p38651 .nil)))))) (by decide +kernel)
private theorem p1901 : Nat.Prime 1901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p10835701 : Nat.Prime 10835701 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (19, 1), (1901, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p1901 .nil))))) (by decide +kernel)
private theorem p4681022833 : Nat.Prime 4681022833 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 3), (10835701, 1)]) (.cons p2 (.cons p3 (.cons p10835701 .nil))) (by decide +kernel)
private theorem row17103 : Covered 17103 17104 :=
  one (certified_pair (j:=17103) (d:=111) p4681022611 p4681022833 (by decide +kernel))
private theorem p2381 : Nat.Prime 2381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p4681569821 : Nat.Prime 4681569821 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (2381, 1), (5783, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2381 (.cons p5783 .nil))))) (by decide +kernel)
private theorem p17977 : Nat.Prime 17977 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2340785171 : Nat.Prime 2340785171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (29, 1), (449, 1), (17977, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p449 (.cons p17977 .nil))))) (by decide +kernel)
private theorem p4681570343 : Nat.Prime 4681570343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2340785171, 1)]) (.cons p2 (.cons p2340785171 .nil)) (by decide +kernel)
private theorem row17104 : Covered 17104 17105 :=
  one (certified_pair (j:=17104) (d:=261) p4681569821 p4681570343 (by decide +kernel))
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p245909 : Nat.Prime 245909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (4729, 1)]) (.cons p2 (.cons p13 (.cons p4729 .nil))) (by decide +kernel)
private theorem p491819 : Nat.Prime 491819 :=
  certified_prime (a:=2) (f:=[(2, 1), (245909, 1)]) (.cons p2 (.cons p245909 .nil)) (by decide +kernel)
private theorem p9836381 : Nat.Prime 9836381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (491819, 1)]) (.cons p2 (.cons p5 (.cons p491819 .nil))) (by decide +kernel)
private theorem p4682117357 : Nat.Prime 4682117357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (9836381, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p9836381 .nil)))) (by decide +kernel)
private theorem p4682117591 : Nat.Prime 4682117591 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (23, 1), (41, 1), (521, 1), (953, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p41 (.cons p521 (.cons p953 .nil)))))) (by decide +kernel)
private theorem row17105 : Covered 17105 17106 :=
  one (certified_pair (j:=17105) (d:=117) p4682117357 p4682117591 (by decide +kernel))
private theorem p90371 : Nat.Prime 90371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (1291, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p6145229 : Nat.Prime 6145229 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (90371, 1)]) (.cons p2 (.cons p17 (.cons p90371 .nil))) (by decide +kernel)
private theorem p4682664499 : Nat.Prime 4682664499 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (127, 1), (6145229, 1)]) (.cons p2 (.cons p3 (.cons p127 (.cons p6145229 .nil)))) (by decide +kernel)
private theorem p3463 : Nat.Prime 3463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p577 .nil))) (by decide +kernel)
private theorem p34631 : Nat.Prime 34631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (3463, 1)]) (.cons p2 (.cons p5 (.cons p3463 .nil))) (by decide +kernel)
private theorem p4682665297 : Nat.Prime 4682665297 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 3), (313, 1), (34631, 1)]) (.cons p2 (.cons p3 (.cons p313 (.cons p34631 .nil)))) (by decide +kernel)
private theorem row17106 : Covered 17106 17107 :=
  one (certified_pair (j:=17106) (d:=399) p4682664499 p4682665297 (by decide +kernel))
private theorem p3637 : Nat.Prime 3637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p4683212147 : Nat.Prime 4683212147 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (149, 2), (3637, 1)]) (.cons p2 (.cons p29 (.cons p149 (.cons p3637 .nil)))) (by decide +kernel)
private theorem p52361 : Nat.Prime 52361 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 .nil))))) (by decide +kernel)
private theorem p104723 : Nat.Prime 104723 :=
  certified_prime (a:=2) (f:=[(2, 1), (52361, 1)]) (.cons p2 (.cons p52361 .nil)) (by decide +kernel)
private theorem p4683212561 : Nat.Prime 4683212561 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (5, 1), (13, 1), (43, 1), (104723, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p43 (.cons p104723 .nil))))) (by decide +kernel)
private theorem row17107 : Covered 17107 17108 :=
  one (certified_pair (j:=17107) (d:=207) p4683212147 p4683212561 (by decide +kernel))
private theorem p4683759653 : Nat.Prime 4683759653 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (11, 1), (13, 1), (23, 3), (673, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p673 .nil))))) (by decide +kernel)
private theorem p322351 : Nat.Prime 322351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p307 .nil))))) (by decide +kernel)
private theorem p4683760031 : Nat.Prime 4683760031 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (1453, 1), (322351, 1)]) (.cons p2 (.cons p5 (.cons p1453 (.cons p322351 .nil)))) (by decide +kernel)
private theorem row17108 : Covered 17108 17109 :=
  one (certified_pair (j:=17108) (d:=189) p4683759653 p4683760031 (by decide +kernel))
private theorem p780717887 : Nat.Prime 780717887 :=
  certified_prime (a:=10) (f:=[(2, 1), (13, 1), (97, 1), (349, 1), (887, 1)]) (.cons p2 (.cons p13 (.cons p97 (.cons p349 (.cons p887 .nil))))) (by decide +kernel)
private theorem p4684307323 : Nat.Prime 4684307323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (780717887, 1)]) (.cons p2 (.cons p3 (.cons p780717887 .nil))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p63473 : Nat.Prime 63473 :=
  certified_prime (a:=3) (f:=[(2, 4), (3967, 1)]) (.cons p2 (.cons p3967 .nil)) (by decide +kernel)
private theorem p4684307401 : Nat.Prime 4684307401 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 2), (5, 2), (41, 1), (63473, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p63473 .nil))))) (by decide +kernel)
private theorem row17109 : Covered 17109 17110 :=
  one (certified_pair (j:=17109) (d:=39) p4684307323 p4684307401 (by decide +kernel))
private theorem p1789 : Nat.Prime 1789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p66926491 : Nat.Prime 66926491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (29, 1), (43, 1), (1789, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p43 (.cons p1789 .nil)))))) (by decide +kernel)
private theorem p4684854371 : Nat.Prime 4684854371 :=
  certified_prime_with_fuel (fuel:=33) (a:=18) (f:=[(2, 1), (5, 1), (7, 1), (66926491, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p66926491 .nil)))) (by decide +kernel)
private theorem p214351 : Nat.Prime 214351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (1429, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p4684855457 : Nat.Prime 4684855457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (683, 1), (214351, 1)]) (.cons p2 (.cons p683 (.cons p214351 .nil))) (by decide +kernel)
private theorem row17110 : Covered 17110 17111 :=
  one (certified_pair (j:=17110) (d:=543) p4684854371 p4684855457 (by decide +kernel))
private theorem p10337 : Nat.Prime 10337 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p392807 : Nat.Prime 392807 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (10337, 1)]) (.cons p2 (.cons p19 (.cons p10337 .nil))) (by decide +kernel)
private theorem p32995789 : Nat.Prime 32995789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (392807, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p392807 .nil)))) (by decide +kernel)
private theorem p4685402039 : Nat.Prime 4685402039 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (71, 1), (32995789, 1)]) (.cons p2 (.cons p71 (.cons p32995789 .nil))) (by decide +kernel)
private theorem p2647 : Nat.Prime 2647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3917561 : Nat.Prime 3917561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (2647, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p2647 .nil)))) (by decide +kernel)
private theorem p4685402957 : Nat.Prime 4685402957 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (3917561, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p3917561 .nil)))) (by decide +kernel)
private theorem row17111 : Covered 17111 17112 :=
  one (certified_pair (j:=17111) (d:=459) p4685402039 p4685402957 (by decide +kernel))
private theorem p6599 : Nat.Prime 6599 :=
  certified_prime (a:=13) (f:=[(2, 1), (3299, 1)]) (.cons p2 (.cons p3299 .nil)) (by decide +kernel)
private theorem p52066111 : Nat.Prime 52066111 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (263, 1), (6599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p263 (.cons p6599 .nil))))) (by decide +kernel)
private theorem p4685949991 : Nat.Prime 4685949991 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (52066111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p52066111 .nil)))) (by decide +kernel)
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p25969 : Nat.Prime 25969 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p4685950237 : Nat.Prime 4685950237 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (1367, 1), (25969, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1367 (.cons p25969 .nil))))) (by decide +kernel)
private theorem row17112 : Covered 17112 17113 :=
  one (certified_pair (j:=17112) (d:=123) p4685949991 p4685950237 (by decide +kernel))
private theorem p12323 : Nat.Prime 12323 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (101, 1)]) (.cons p2 (.cons p61 (.cons p101 .nil))) (by decide +kernel)
private theorem p443629 : Nat.Prime 443629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (12323, 1)]) (.cons p2 (.cons p3 (.cons p12323 .nil))) (by decide +kernel)
private theorem p4686496757 : Nat.Prime 4686496757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (139, 1), (443629, 1)]) (.cons p2 (.cons p19 (.cons p139 (.cons p443629 .nil)))) (by decide +kernel)
private theorem p2711 : Nat.Prime 2711 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p271 .nil))) (by decide +kernel)
private theorem p1209107 : Nat.Prime 1209107 :=
  certified_prime (a:=2) (f:=[(2, 1), (223, 1), (2711, 1)]) (.cons p2 (.cons p223 (.cons p2711 .nil))) (by decide +kernel)
private theorem p137838199 : Nat.Prime 137838199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (1209107, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1209107 .nil)))) (by decide +kernel)
private theorem p4686498767 : Nat.Prime 4686498767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (137838199, 1)]) (.cons p2 (.cons p17 (.cons p137838199 .nil))) (by decide +kernel)
private theorem row17113 : Covered 17113 17114 :=
  one (certified_pair (j:=17113) (d:=1005) p4686496757 p4686498767 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2493109 : Nat.Prime 2493109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1), (3011, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p3011 .nil)))) (by decide +kernel)
private theorem p234352247 : Nat.Prime 234352247 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (2493109, 1)]) (.cons p2 (.cons p47 (.cons p2493109 .nil))) (by decide +kernel)
private theorem p4687044941 : Nat.Prime 4687044941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (234352247, 1)]) (.cons p2 (.cons p5 (.cons p234352247 .nil))) (by decide +kernel)
private theorem p4289 : Nat.Prime 4289 :=
  certified_prime (a:=3) (f:=[(2, 6), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p488947 : Nat.Prime 488947 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (4289, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p4289 .nil)))) (by decide +kernel)
private theorem p4687045943 : Nat.Prime 4687045943 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (4793, 1), (488947, 1)]) (.cons p2 (.cons p4793 (.cons p488947 .nil))) (by decide +kernel)
private theorem row17114 : Covered 17114 17115 :=
  one (certified_pair (j:=17114) (d:=501) p4687044941 p4687045943 (by decide +kernel))
private theorem p23087 : Nat.Prime 23087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p97 .nil)))) (by decide +kernel)
private theorem p554089 : Nat.Prime 554089 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (23087, 1)]) (.cons p2 (.cons p3 (.cons p23087 .nil))) (by decide +kernel)
private theorem p4687592941 : Nat.Prime 4687592941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (47, 1), (554089, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p554089 .nil))))) (by decide +kernel)
private theorem p781265561 : Nat.Prime 781265561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (19, 1), (67, 2), (229, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p67 (.cons p229 .nil))))) (by decide +kernel)
private theorem p4687593367 : Nat.Prime 4687593367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (781265561, 1)]) (.cons p2 (.cons p3 (.cons p781265561 .nil))) (by decide +kernel)
private theorem row17115 : Covered 17115 17116 :=
  one (certified_pair (j:=17115) (d:=213) p4687592941 p4687593367 (by decide +kernel))
private theorem p10993 : Nat.Prime 10993 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p4688140739 : Nat.Prime 4688140739 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (73, 1), (127, 1), (10993, 1)]) (.cons p2 (.cons p23 (.cons p73 (.cons p127 (.cons p10993 .nil))))) (by decide +kernel)
private theorem p65171 : Nat.Prime 65171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4688141057 : Nat.Prime 4688141057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 8), (281, 1), (65171, 1)]) (.cons p2 (.cons p281 (.cons p65171 .nil))) (by decide +kernel)
private theorem row17116 : Covered 17116 17117 :=
  one (certified_pair (j:=17116) (d:=159) p4688140739 p4688141057 (by decide +kernel))
private theorem p468868867 : Nat.Prime 468868867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (101, 1), (113, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p101 (.cons p113 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p4688688671 : Nat.Prime 4688688671 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (468868867, 1)]) (.cons p2 (.cons p5 (.cons p468868867 .nil))) (by decide +kernel)
private theorem p4688688677 : Nat.Prime 4688688677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (67, 2), (73, 2)]) (.cons p2 (.cons p7 (.cons p67 (.cons p73 .nil)))) (by decide +kernel)
private theorem row17117 : Covered 17117 17118 :=
  one (certified_pair (j:=17117) (d:=3) p4688688671 p4688688677 (by decide +kernel))
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p4689235867 : Nat.Prime 4689235867 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (59, 1), (379, 1), (4993, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p379 (.cons p4993 .nil)))))) (by decide +kernel)
private theorem p5869 : Nat.Prime 5869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p4689237097 : Nat.Prime 4689237097 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 6), (137, 1), (5869, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p5869 .nil)))) (by decide +kernel)
private theorem row17118 : Covered 17118 17119 :=
  one (certified_pair (j:=17118) (d:=615) p4689235867 p4689237097 (by decide +kernel))
private theorem p41999 : Nat.Prime 41999 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (23, 1), (83, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p83 .nil)))) (by decide +kernel)
private theorem p587987 : Nat.Prime 587987 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (41999, 1)]) (.cons p2 (.cons p7 (.cons p41999 .nil))) (by decide +kernel)
private theorem p4689784313 : Nat.Prime 4689784313 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (997, 1), (587987, 1)]) (.cons p2 (.cons p997 (.cons p587987 .nil))) (by decide +kernel)
private theorem p103231 : Nat.Prime 103231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p37 .nil))))) (by decide +kernel)
private theorem p4689784331 : Nat.Prime 4689784331 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (59, 1), (103231, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p59 (.cons p103231 .nil)))))) (by decide +kernel)
private theorem row17119 : Covered 17119 17120 :=
  one (certified_pair (j:=17119) (d:=9) p4689784313 p4689784331 (by decide +kernel))
private theorem p9209 : Nat.Prime 9209 :=
  certified_prime (a:=3) (f:=[(2, 3), (1151, 1)]) (.cons p2 (.cons p1151 .nil)) (by decide +kernel)
private theorem p1289261 : Nat.Prime 1289261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (9209, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9209 .nil)))) (by decide +kernel)
private theorem p4690331519 : Nat.Prime 4690331519 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (17, 1), (107, 1), (1289261, 1)]) (.cons p2 (.cons p17 (.cons p107 (.cons p1289261 .nil)))) (by decide +kernel)
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p36997 : Nat.Prime 36997 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3083, 1)]) (.cons p2 (.cons p3 (.cons p3083 .nil))) (by decide +kernel)
private theorem p3921683 : Nat.Prime 3921683 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (36997, 1)]) (.cons p2 (.cons p53 (.cons p36997 .nil))) (by decide +kernel)
private theorem p4690332869 : Nat.Prime 4690332869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (3921683, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p3921683 .nil)))) (by decide +kernel)
private theorem row17120 : Covered 17120 17121 :=
  one (certified_pair (j:=17120) (d:=675) p4690331519 p4690332869 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p781813321 : Nat.Prime 781813321 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (271, 1), (829, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p271 (.cons p829 .nil)))))) (by decide +kernel)
private theorem p4690879927 : Nat.Prime 4690879927 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (781813321, 1)]) (.cons p2 (.cons p3 (.cons p781813321 .nil))) (by decide +kernel)
private theorem p22541 : Nat.Prime 22541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p586067 : Nat.Prime 586067 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (22541, 1)]) (.cons p2 (.cons p13 (.cons p22541 .nil))) (by decide +kernel)
private theorem p4690880269 : Nat.Prime 4690880269 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (23, 1), (29, 1), (586067, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 (.cons p586067 .nil))))) (by decide +kernel)
private theorem row17121 : Covered 17121 17122 :=
  one (certified_pair (j:=17121) (d:=171) p4690879927 p4690880269 (by decide +kernel))
private theorem p617293 : Nat.Prime 617293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (1319, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1319 .nil)))) (by decide +kernel)
private theorem p6172931 : Nat.Prime 6172931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (617293, 1)]) (.cons p2 (.cons p5 (.cons p617293 .nil))) (by decide +kernel)
private theorem p12345863 : Nat.Prime 12345863 :=
  certified_prime (a:=5) (f:=[(2, 1), (6172931, 1)]) (.cons p2 (.cons p6172931 .nil)) (by decide +kernel)
private theorem p4691427941 : Nat.Prime 4691427941 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (12345863, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p12345863 .nil)))) (by decide +kernel)
private theorem p30463819 : Nat.Prime 30463819 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (233, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p233 (.cons p283 .nil)))))) (by decide +kernel)
private theorem p4691428127 : Nat.Prime 4691428127 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (30463819, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p30463819 .nil)))) (by decide +kernel)
private theorem row17122 : Covered 17122 17123 :=
  one (certified_pair (j:=17122) (d:=93) p4691427941 p4691428127 (by decide +kernel))
private theorem p23279 : Nat.Prime 23279 :=
  certified_prime (a:=7) (f:=[(2, 1), (103, 1), (113, 1)]) (.cons p2 (.cons p103 (.cons p113 .nil))) (by decide +kernel)
private theorem p4691975567 : Nat.Prime 4691975567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (179, 1), (563, 1), (23279, 1)]) (.cons p2 (.cons p179 (.cons p563 (.cons p23279 .nil)))) (by decide +kernel)
private theorem p3103159 : Nat.Prime 3103159 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (311, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p311 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p167570587 : Nat.Prime 167570587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (3103159, 1)]) (.cons p2 (.cons p3 (.cons p3103159 .nil))) (by decide +kernel)
private theorem p4691976437 : Nat.Prime 4691976437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (167570587, 1)]) (.cons p2 (.cons p7 (.cons p167570587 .nil))) (by decide +kernel)
private theorem row17123 : Covered 17123 17124 :=
  one (certified_pair (j:=17123) (d:=435) p4691975567 p4691976437 (by decide +kernel))
private theorem p44029 : Nat.Prime 44029 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (1223, 1)]) (.cons p2 (.cons p3 (.cons p1223 .nil))) (by decide +kernel)
private theorem p4692522763 : Nat.Prime 4692522763 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (191, 1), (44029, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p191 (.cons p44029 .nil))))) (by decide +kernel)
private theorem p3008029 : Nat.Prime 3008029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (439, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p439 (.cons p571 .nil)))) (by decide +kernel)
private theorem p4692525241 : Nat.Prime 4692525241 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (13, 1), (3008029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p3008029 .nil))))) (by decide +kernel)
private theorem row17124 : Covered 17124 17125 :=
  one (certified_pair (j:=17124) (d:=1239) p4692522763 p4692525241 (by decide +kernel))
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p143519 : Nat.Prime 143519 :=
  certified_prime (a:=17) (f:=[(2, 1), (73, 1), (983, 1)]) (.cons p2 (.cons p73 (.cons p983 .nil))) (by decide +kernel)
private theorem p469307131 : Nat.Prime 469307131 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (109, 1), (143519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 (.cons p143519 .nil))))) (by decide +kernel)
private theorem p4693071311 : Nat.Prime 4693071311 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (469307131, 1)]) (.cons p2 (.cons p5 (.cons p469307131 .nil))) (by decide +kernel)
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p21503 : Nat.Prime 21503 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (827, 1)]) (.cons p2 (.cons p13 (.cons p827 .nil))) (by decide +kernel)
private theorem p27281 : Nat.Prime 27281 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p31 .nil)))) (by decide +kernel)
private theorem p54563 : Nat.Prime 54563 :=
  certified_prime (a:=2) (f:=[(2, 1), (27281, 1)]) (.cons p2 (.cons p27281 .nil)) (by decide +kernel)
private theorem p4693072757 : Nat.Prime 4693072757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (21503, 1), (54563, 1)]) (.cons p2 (.cons p21503 (.cons p54563 .nil))) (by decide +kernel)
private theorem row17125 : Covered 17125 17126 :=
  one (certified_pair (j:=17125) (d:=723) p4693071311 p4693072757 (by decide +kernel))
private theorem p388931 : Nat.Prime 388931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (23, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p89 .nil))))) (by decide +kernel)
private theorem p4693619309 : Nat.Prime 4693619309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (431, 1), (388931, 1)]) (.cons p2 (.cons p7 (.cons p431 (.cons p388931 .nil)))) (by decide +kernel)
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2663803 : Nat.Prime 2663803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (83, 1), (1783, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p4693620887 : Nat.Prime 4693620887 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (881, 1), (2663803, 1)]) (.cons p2 (.cons p881 (.cons p2663803 .nil))) (by decide +kernel)
private theorem row17126 : Covered 17126 17127 :=
  one (certified_pair (j:=17126) (d:=789) p4693619309 p4693620887 (by decide +kernel))
private theorem p1133857 : Nat.Prime 1133857 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (31, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127 .nil)))) (by decide +kernel)
private theorem p4694167981 : Nat.Prime 4694167981 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (23, 1), (1133857, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1133857 .nil))))) (by decide +kernel)
private theorem p38149 : Nat.Prime 38149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (17, 2)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p457789 : Nat.Prime 457789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (38149, 1)]) (.cons p2 (.cons p3 (.cons p38149 .nil))) (by decide +kernel)
private theorem p4694168407 : Nat.Prime 4694168407 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (1709, 1), (457789, 1)]) (.cons p2 (.cons p3 (.cons p1709 (.cons p457789 .nil)))) (by decide +kernel)
private theorem row17127 : Covered 17127 17128 :=
  one (certified_pair (j:=17127) (d:=213) p4694167981 p4694168407 (by decide +kernel))
private theorem p34253 : Nat.Prime 34253 :=
  certified_prime (a:=2) (f:=[(2, 2), (8563, 1)]) (.cons p2 (.cons p8563 .nil)) (by decide +kernel)
private theorem p4694716181 : Nat.Prime 4694716181 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (89, 1), (34253, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p89 (.cons p34253 .nil)))))) (by decide +kernel)
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p3167 : Nat.Prime 3167 :=
  certified_prime (a:=5) (f:=[(2, 1), (1583, 1)]) (.cons p2 (.cons p1583 .nil)) (by decide +kernel)
private theorem p741193 : Nat.Prime 741193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (89, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p347 .nil)))) (by decide +kernel)
private theorem p4694716463 : Nat.Prime 4694716463 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3167, 1), (741193, 1)]) (.cons p2 (.cons p3167 (.cons p741193 .nil))) (by decide +kernel)
private theorem row17128 : Covered 17128 17129 :=
  one (certified_pair (j:=17128) (d:=141) p4694716181 p4694716463 (by decide +kernel))
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p44111 : Nat.Prime 44111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p401 .nil)))) (by decide +kernel)
private theorem p4695263063 : Nat.Prime 4695263063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (7603, 1), (44111, 1)]) (.cons p2 (.cons p7 (.cons p7603 (.cons p44111 .nil)))) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4695265901 : Nat.Prime 4695265901 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (653, 1), (5531, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p653 (.cons p5531 .nil))))) (by decide +kernel)
private theorem row17129 : Covered 17129 17130 :=
  one (certified_pair (j:=17129) (d:=1419) p4695263063 p4695265901 (by decide +kernel))
private theorem p1397563 : Nat.Prime 1397563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1429 .nil)))) (by decide +kernel)
private theorem p5590253 : Nat.Prime 5590253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1397563, 1)]) (.cons p2 (.cons p1397563 .nil)) (by decide +kernel)
private theorem p4695812521 : Nat.Prime 4695812521 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (5590253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p5590253 .nil))))) (by decide +kernel)
private theorem p28729 : Nat.Prime 28729 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 3), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p14766707 : Nat.Prime 14766707 :=
  certified_prime (a:=2) (f:=[(2, 1), (257, 1), (28729, 1)]) (.cons p2 (.cons p257 (.cons p28729 .nil))) (by decide +kernel)
private theorem p4695812827 : Nat.Prime 4695812827 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (3, 1), (53, 1), (14766707, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p14766707 .nil)))) (by decide +kernel)
private theorem row17130 : Covered 17130 17131 :=
  one (certified_pair (j:=17130) (d:=153) p4695812521 p4695812827 (by decide +kernel))
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p25867 : Nat.Prime 25867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p4696360787 : Nat.Prime 4696360787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (6983, 1), (25867, 1)]) (.cons p2 (.cons p13 (.cons p6983 (.cons p25867 .nil)))) (by decide +kernel)
private theorem p799789 : Nat.Prime 799789 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (73, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p73 (.cons p83 .nil))))) (by decide +kernel)
private theorem p4696361009 : Nat.Prime 4696361009 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (367, 1), (799789, 1)]) (.cons p2 (.cons p367 (.cons p799789 .nil))) (by decide +kernel)
private theorem row17131 : Covered 17131 17132 :=
  one (certified_pair (j:=17131) (d:=111) p4696360787 p4696361009 (by decide +kernel))
private theorem p17167 : Nat.Prime 17167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p2861 .nil))) (by decide +kernel)
private theorem p309007 : Nat.Prime 309007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17167, 1)]) (.cons p2 (.cons p3 (.cons p17167 .nil))) (by decide +kernel)
private theorem p3090071 : Nat.Prime 3090071 :=
  certified_prime (a:=41) (f:=[(2, 1), (5, 1), (309007, 1)]) (.cons p2 (.cons p5 (.cons p309007 .nil))) (by decide +kernel)
private theorem p6180143 : Nat.Prime 6180143 :=
  certified_prime (a:=5) (f:=[(2, 1), (3090071, 1)]) (.cons p2 (.cons p3090071 .nil)) (by decide +kernel)
private theorem p123602861 : Nat.Prime 123602861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (6180143, 1)]) (.cons p2 (.cons p5 (.cons p6180143 .nil))) (by decide +kernel)
private theorem p4696908719 : Nat.Prime 4696908719 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (19, 1), (123602861, 1)]) (.cons p2 (.cons p19 (.cons p123602861 .nil))) (by decide +kernel)
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p74521 : Nat.Prime 74521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 4), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4696909589 : Nat.Prime 4696909589 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (2251, 1), (74521, 1)]) (.cons p2 (.cons p7 (.cons p2251 (.cons p74521 .nil)))) (by decide +kernel)
private theorem row17132 : Covered 17132 17133 :=
  one (certified_pair (j:=17132) (d:=435) p4696908719 p4696909589 (by decide +kernel))
private theorem p2633 : Nat.Prime 2633 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p4697456311 : Nat.Prime 4697456311 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (43, 1), (461, 1), (2633, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p461 (.cons p2633 .nil)))))) (by decide +kernel)
private theorem p19891 : Nat.Prime 19891 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 .nil))))) (by decide +kernel)
private theorem p391454881 : Nat.Prime 391454881 :=
  certified_prime (a:=14) (f:=[(2, 5), (3, 1), (5, 1), (41, 1), (19891, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p19891 .nil))))) (by decide +kernel)
private theorem p4697458573 : Nat.Prime 4697458573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (391454881, 1)]) (.cons p2 (.cons p3 (.cons p391454881 .nil))) (by decide +kernel)
private theorem row17133 : Covered 17133 17134 :=
  one (certified_pair (j:=17133) (d:=1131) p4697456311 p4697458573 (by decide +kernel))
private theorem p4698003971 : Nat.Prime 4698003971 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (71, 1), (607, 1), (991, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p71 (.cons p607 (.cons p991 .nil)))))) (by decide +kernel)
private theorem p163853 : Nat.Prime 163853 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (137, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p137 .nil)))) (by decide +kernel)
private theorem p327707 : Nat.Prime 327707 :=
  certified_prime (a:=2) (f:=[(2, 1), (163853, 1)]) (.cons p2 (.cons p163853 .nil)) (by decide +kernel)
private theorem p4698007553 : Nat.Prime 4698007553 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 11), (7, 1), (327707, 1)]) (.cons p2 (.cons p7 (.cons p327707 .nil))) (by decide +kernel)
private theorem row17134 : Covered 17134 17135 :=
  one (certified_pair (j:=17134) (d:=1791) p4698003971 p4698007553 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p931883 : Nat.Prime 931883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (37, 1), (257, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p257 .nil)))) (by decide +kernel)
private theorem p4698554087 : Nat.Prime 4698554087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2521, 1), (931883, 1)]) (.cons p2 (.cons p2521 (.cons p931883 .nil))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p4794443 : Nat.Prime 4794443 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (23, 1), (6131, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p6131 .nil)))) (by decide +kernel)
private theorem p4698554141 : Nat.Prime 4698554141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (4794443, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p4794443 .nil)))) (by decide +kernel)
private theorem row17135 : Covered 17135 17136 :=
  one (certified_pair (j:=17135) (d:=27) p4698554087 p4698554141 (by decide +kernel))
private theorem p20353 : Nat.Prime 20353 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p2645891 : Nat.Prime 2645891 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (13, 1), (20353, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p20353 .nil)))) (by decide +kernel)
private theorem p4699102417 : Nat.Prime 4699102417 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (37, 1), (2645891, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p2645891 .nil)))) (by decide +kernel)
private theorem p60449 : Nat.Prime 60449 :=
  certified_prime (a:=3) (f:=[(2, 5), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p120899 : Nat.Prime 120899 :=
  certified_prime (a:=2) (f:=[(2, 1), (60449, 1)]) (.cons p2 (.cons p60449 .nil)) (by decide +kernel)
private theorem p19102043 : Nat.Prime 19102043 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (120899, 1)]) (.cons p2 (.cons p79 (.cons p120899 .nil))) (by decide +kernel)
private theorem p4699102579 : Nat.Prime 4699102579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (19102043, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p19102043 .nil)))) (by decide +kernel)
private theorem row17136 : Covered 17136 17137 :=
  one (certified_pair (j:=17136) (d:=81) p4699102417 p4699102579 (by decide +kernel))
private theorem p44249 : Nat.Prime 44249 :=
  certified_prime (a:=3) (f:=[(2, 3), (5531, 1)]) (.cons p2 (.cons p5531 .nil)) (by decide +kernel)
private theorem p88499 : Nat.Prime 88499 :=
  certified_prime (a:=2) (f:=[(2, 1), (44249, 1)]) (.cons p2 (.cons p44249 .nil)) (by decide +kernel)
private theorem p2349825449 : Nat.Prime 2349825449 :=
  certified_prime (a:=3) (f:=[(2, 3), (3319, 1), (88499, 1)]) (.cons p2 (.cons p3319 (.cons p88499 .nil))) (by decide +kernel)
private theorem p4699650899 : Nat.Prime 4699650899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2349825449, 1)]) (.cons p2 (.cons p2349825449 .nil)) (by decide +kernel)
private theorem p41961169 : Nat.Prime 41961169 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (17, 1), (61, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p61 (.cons p281 .nil))))) (by decide +kernel)
private theorem p4699650929 : Nat.Prime 4699650929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (41961169, 1)]) (.cons p2 (.cons p7 (.cons p41961169 .nil))) (by decide +kernel)
private theorem row17137 : Covered 17137 17138 :=
  one (certified_pair (j:=17137) (d:=15) p4699650899 p4699650929 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p46141 : Nat.Prime 46141 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p769 .nil)))) (by decide +kernel)
private theorem p4700199107 : Nat.Prime 4700199107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (31, 2), (53, 1), (46141, 1)]) (.cons p2 (.cons p31 (.cons p53 (.cons p46141 .nil)))) (by decide +kernel)
private theorem p10491517 : Nat.Prime 10491517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (17, 1), (31, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31 (.cons p79 .nil)))))) (by decide +kernel)
private theorem p4700199617 : Nat.Prime 4700199617 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 6), (7, 1), (10491517, 1)]) (.cons p2 (.cons p7 (.cons p10491517 .nil))) (by decide +kernel)
private theorem row17138 : Covered 17138 17139 :=
  one (certified_pair (j:=17138) (d:=255) p4700199107 p4700199617 (by decide +kernel))
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p5087 : Nat.Prime 5087 :=
  certified_prime (a:=5) (f:=[(2, 1), (2543, 1)]) (.cons p2 (.cons p2543 .nil)) (by decide +kernel)
private theorem p40697 : Nat.Prime 40697 :=
  certified_prime (a:=3) (f:=[(2, 3), (5087, 1)]) (.cons p2 (.cons p5087 .nil)) (by decide +kernel)
private theorem p4700747683 : Nat.Prime 4700747683 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (23, 1), (31, 1), (40697, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p40697 .nil))))) (by decide +kernel)
private theorem p30133 : Nat.Prime 30133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 5), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p4700748001 : Nat.Prime 4700748001 :=
  certified_prime_with_fuel (fuel:=33) (a:=34) (f:=[(2, 5), (3, 1), (5, 3), (13, 1), (30133, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p30133 .nil))))) (by decide +kernel)
private theorem row17139 : Covered 17139 17140 :=
  one (certified_pair (j:=17139) (d:=159) p4700747683 p4700748001 (by decide +kernel))
private theorem p603349 : Nat.Prime 603349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (137, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p367 .nil)))) (by decide +kernel)
private theorem p4701295409 : Nat.Prime 4701295409 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (487, 1), (603349, 1)]) (.cons p2 (.cons p487 (.cons p603349 .nil))) (by decide +kernel)
private theorem p17807 : Nat.Prime 17807 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (307, 1)]) (.cons p2 (.cons p29 (.cons p307 .nil))) (by decide +kernel)
private theorem p4701297299 : Nat.Prime 4701297299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (101, 1), (1307, 1), (17807, 1)]) (.cons p2 (.cons p101 (.cons p1307 (.cons p17807 .nil)))) (by decide +kernel)
private theorem row17140 : Covered 17140 17141 :=
  one (certified_pair (j:=17140) (d:=945) p4701295409 p4701297299 (by decide +kernel))
private theorem p7589 : Nat.Prime 7589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p1366021 : Nat.Prime 1366021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (7589, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7589 .nil)))) (by decide +kernel)
private theorem p4701844283 : Nat.Prime 4701844283 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1721, 1), (1366021, 1)]) (.cons p2 (.cons p1721 (.cons p1366021 .nil))) (by decide +kernel)
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p4701845513 : Nat.Prime 4701845513 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (1249, 1), (5171, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p1249 (.cons p5171 .nil))))) (by decide +kernel)
private theorem row17141 : Covered 17141 17142 :=
  one (certified_pair (j:=17141) (d:=615) p4701844283 p4701845513 (by decide +kernel))
private theorem p702269 : Nat.Prime 702269 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (3583, 1)]) (.cons p2 (.cons p7 (.cons p3583 .nil))) (by decide +kernel)
private theorem p391866103 : Nat.Prime 391866103 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (31, 1), (702269, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p702269 .nil)))) (by decide +kernel)
private theorem p4702393237 : Nat.Prime 4702393237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (391866103, 1)]) (.cons p2 (.cons p3 (.cons p391866103 .nil))) (by decide +kernel)
private theorem p52937 : Nat.Prime 52937 :=
  certified_prime (a:=5) (f:=[(2, 3), (13, 1), (509, 1)]) (.cons p2 (.cons p13 (.cons p509 .nil))) (by decide +kernel)
private theorem p4702393711 : Nat.Prime 4702393711 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (47, 1), (52937, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p52937 .nil)))))) (by decide +kernel)
private theorem row17142 : Covered 17142 17143 :=
  one (certified_pair (j:=17142) (d:=237) p4702393237 p4702393711 (by decide +kernel))
private theorem p11583601 : Nat.Prime 11583601 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2), (7, 2), (197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p197 .nil))))) (by decide +kernel)
private theorem p4702942007 : Nat.Prime 4702942007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (11583601, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p11583601 .nil)))) (by decide +kernel)
private theorem p1913 : Nat.Prime 1913 :=
  certified_prime (a:=3) (f:=[(2, 3), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p4702942157 : Nat.Prime 4702942157 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (59, 1), (947, 1), (1913, 1)]) (.cons p2 (.cons p11 (.cons p59 (.cons p947 (.cons p1913 .nil))))) (by decide +kernel)
private theorem row17143 : Covered 17143 17144 :=
  one (certified_pair (j:=17143) (d:=75) p4702942007 p4702942157 (by decide +kernel))
private theorem p34297 : Nat.Prime 34297 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1429, 1)]) (.cons p2 (.cons p3 (.cons p1429 .nil))) (by decide +kernel)
private theorem p4703490581 : Nat.Prime 4703490581 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (6857, 1), (34297, 1)]) (.cons p2 (.cons p5 (.cons p6857 (.cons p34297 .nil)))) (by decide +kernel)
private theorem p335963633 : Nat.Prime 335963633 :=
  certified_prime (a:=3) (f:=[(2, 4), (227, 1), (233, 1), (397, 1)]) (.cons p2 (.cons p227 (.cons p233 (.cons p397 .nil)))) (by decide +kernel)
private theorem p4703490863 : Nat.Prime 4703490863 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (335963633, 1)]) (.cons p2 (.cons p7 (.cons p335963633 .nil))) (by decide +kernel)
private theorem row17144 : Covered 17144 17145 :=
  one (certified_pair (j:=17144) (d:=141) p4703490581 p4703490863 (by decide +kernel))
private theorem p4704039157 : Nat.Prime 4704039157 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (61, 1), (1511, 1), (4253, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1511 (.cons p4253 .nil))))) (by decide +kernel)
private theorem p37307 : Nat.Prime 37307 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (811, 1)]) (.cons p2 (.cons p23 (.cons p811 .nil))) (by decide +kernel)
private theorem p4704039631 : Nat.Prime 4704039631 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (467, 1), (37307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p467 (.cons p37307 .nil))))) (by decide +kernel)
private theorem row17145 : Covered 17145 17146 :=
  one (certified_pair (j:=17145) (d:=237) p4704039157 p4704039631 (by decide +kernel))
private theorem p7499 : Nat.Prime 7499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (163, 1)]) (.cons p2 (.cons p23 (.cons p163 .nil))) (by decide +kernel)
private theorem p4704587639 : Nat.Prime 4704587639 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (73, 1), (4297, 1), (7499, 1)]) (.cons p2 (.cons p73 (.cons p4297 (.cons p7499 .nil)))) (by decide +kernel)
private theorem p6971 : Nat.Prime 6971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p61902481 : Nat.Prime 61902481 :=
  certified_prime (a:=34) (f:=[(2, 4), (3, 1), (5, 1), (37, 1), (6971, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p6971 .nil))))) (by decide +kernel)
private theorem p4704588557 : Nat.Prime 4704588557 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 1), (61902481, 1)]) (.cons p2 (.cons p19 (.cons p61902481 .nil))) (by decide +kernel)
private theorem row17146 : Covered 17146 17147 :=
  one (certified_pair (j:=17146) (d:=459) p4704587639 p4704588557 (by decide +kernel))
private theorem p39233 : Nat.Prime 39233 :=
  certified_prime (a:=3) (f:=[(2, 6), (613, 1)]) (.cons p2 (.cons p613 .nil)) (by decide +kernel)
private theorem p4472563 : Nat.Prime 4472563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (39233, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p39233 .nil)))) (by decide +kernel)
private theorem p2352568139 : Nat.Prime 2352568139 :=
  certified_prime (a:=2) (f:=[(2, 1), (263, 1), (4472563, 1)]) (.cons p2 (.cons p263 (.cons p4472563 .nil))) (by decide +kernel)
private theorem p4705136279 : Nat.Prime 4705136279 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2352568139, 1)]) (.cons p2 (.cons p2352568139 .nil)) (by decide +kernel)
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p24005803 : Nat.Prime 24005803 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (59, 1), (3989, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p3989 .nil))))) (by decide +kernel)
private theorem p4705137389 : Nat.Prime 4705137389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (24005803, 1)]) (.cons p2 (.cons p7 (.cons p24005803 .nil))) (by decide +kernel)
private theorem row17147 : Covered 17147 17148 :=
  one (certified_pair (j:=17147) (d:=555) p4705136279 p4705137389 (by decide +kernel))
private theorem p13633 : Nat.Prime 13633 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p463523 : Nat.Prime 463523 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (13633, 1)]) (.cons p2 (.cons p17 (.cons p13633 .nil))) (by decide +kernel)
private theorem p130713487 : Nat.Prime 130713487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (47, 1), (463523, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p463523 .nil)))) (by decide +kernel)
private theorem p4705685533 : Nat.Prime 4705685533 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (130713487, 1)]) (.cons p2 (.cons p3 (.cons p130713487 .nil))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2909 : Nat.Prime 2909 :=
  certified_prime (a:=2) (f:=[(2, 2), (727, 1)]) (.cons p2 (.cons p727 .nil)) (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p7703 : Nat.Prime 7703 :=
  certified_prime (a:=5) (f:=[(2, 1), (3851, 1)]) (.cons p2 (.cons p3851 .nil)) (by decide +kernel)
private theorem p4705685671 : Nat.Prime 4705685671 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (2909, 1), (7703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2909 (.cons p7703 .nil)))))) (by decide +kernel)
private theorem row17148 : Covered 17148 17149 :=
  one (certified_pair (j:=17148) (d:=69) p4705685533 p4705685671 (by decide +kernel))
private theorem p71569 : Nat.Prime 71569 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 2), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4706234303 : Nat.Prime 4706234303 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 2), (11, 1), (61, 1), (71569, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p61 (.cons p71569 .nil))))) (by decide +kernel)
private theorem p4706234501 : Nat.Prime 4706234501 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 3), (11, 2), (107, 1), (727, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p107 (.cons p727 .nil))))) (by decide +kernel)
private theorem row17149 : Covered 17149 17150 :=
  one (certified_pair (j:=17149) (d:=99) p4706234303 p4706234501 (by decide +kernel))
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p4423 : Nat.Prime 4423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p1592281 : Nat.Prime 1592281 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (4423, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4423 .nil)))) (by decide +kernel)
private theorem p4706782637 : Nat.Prime 4706782637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (739, 1), (1592281, 1)]) (.cons p2 (.cons p739 (.cons p1592281 .nil))) (by decide +kernel)
private theorem p7457 : Nat.Prime 7457 :=
  certified_prime (a:=3) (f:=[(2, 5), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p4706783831 : Nat.Prime 4706783831 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (71, 1), (127, 1), (7457, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p71 (.cons p127 (.cons p7457 .nil)))))) (by decide +kernel)
private theorem row17150 : Covered 17150 17151 :=
  one (certified_pair (j:=17150) (d:=597) p4706782637 p4706783831 (by decide +kernel))
private theorem p11887201 : Nat.Prime 11887201 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 2), (5, 2), (13, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p127 .nil))))) (by decide +kernel)
private theorem p4707331597 : Nat.Prime 4707331597 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (11887201, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p11887201 .nil)))) (by decide +kernel)
private theorem p24517357 : Nat.Prime 24517357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (211, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p211 (.cons p421 .nil))))) (by decide +kernel)
private theorem p98069429 : Nat.Prime 98069429 :=
  certified_prime (a:=2) (f:=[(2, 2), (24517357, 1)]) (.cons p2 (.cons p24517357 .nil)) (by decide +kernel)
private theorem p784555433 : Nat.Prime 784555433 :=
  certified_prime (a:=3) (f:=[(2, 3), (98069429, 1)]) (.cons p2 (.cons p98069429 .nil)) (by decide +kernel)
private theorem p4707332599 : Nat.Prime 4707332599 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3, 1), (784555433, 1)]) (.cons p2 (.cons p3 (.cons p784555433 .nil))) (by decide +kernel)
private theorem row17151 : Covered 17151 17152 :=
  one (certified_pair (j:=17151) (d:=501) p4707331597 p4707332599 (by decide +kernel))
private theorem p15186709 : Nat.Prime 15186709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (97, 1), (4349, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p4349 .nil)))) (by decide +kernel)
private theorem p4707879791 : Nat.Prime 4707879791 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (31, 1), (15186709, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p15186709 .nil)))) (by decide +kernel)
private theorem p62869 : Nat.Prime 62869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4707882197 : Nat.Prime 4707882197 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (97, 1), (193, 1), (62869, 1)]) (.cons p2 (.cons p97 (.cons p193 (.cons p62869 .nil)))) (by decide +kernel)
private theorem row17152 : Covered 17152 17153 :=
  one (certified_pair (j:=17152) (d:=1203) p4707879791 p4707882197 (by decide +kernel))
private theorem p515371 : Nat.Prime 515371 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (41, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 (.cons p419 .nil))))) (by decide +kernel)
private theorem p4708429457 : Nat.Prime 4708429457 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (571, 1), (515371, 1)]) (.cons p2 (.cons p571 (.cons p515371 .nil))) (by decide +kernel)
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p214019563 : Nat.Prime 214019563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (467, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p467 (.cons p4493 .nil))))) (by decide +kernel)
private theorem p4708430387 : Nat.Prime 4708430387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (214019563, 1)]) (.cons p2 (.cons p11 (.cons p214019563 .nil))) (by decide +kernel)
private theorem row17153 : Covered 17153 17154 :=
  one (certified_pair (j:=17153) (d:=465) p4708429457 p4708430387 (by decide +kernel))
private theorem p365377 : Nat.Prime 365377 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (11, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p173 .nil)))) (by decide +kernel)
private theorem p4708978777 : Nat.Prime 4708978777 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 3), (3, 2), (179, 1), (365377, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p365377 .nil)))) (by decide +kernel)
private theorem p2287 : Nat.Prime 2287 :=
  certified_prime (a:=19) (f:=[(2, 1), (3, 2), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p19142191 : Nat.Prime 19142191 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (31, 1), (2287, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p2287 .nil))))) (by decide +kernel)
private theorem p4708978987 : Nat.Prime 4708978987 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (41, 1), (19142191, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p19142191 .nil)))) (by decide +kernel)
private theorem row17154 : Covered 17154 17155 :=
  one (certified_pair (j:=17154) (d:=105) p4708978777 p4708978987 (by decide +kernel))
private theorem p1177381927 : Nat.Prime 1177381927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (97, 1), (163, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p163 (.cons p197 .nil)))))) (by decide +kernel)
private theorem p4709527709 : Nat.Prime 4709527709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1177381927, 1)]) (.cons p2 (.cons p1177381927 .nil)) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p568921 : Nat.Prime 568921 :=
  certified_prime (a:=47) (f:=[(2, 3), (3, 1), (5, 1), (11, 1), (431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p431 .nil))))) (by decide +kernel)
private theorem p4709528039 : Nat.Prime 4709528039 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (4139, 1), (568921, 1)]) (.cons p2 (.cons p4139 (.cons p568921 .nil))) (by decide +kernel)
private theorem row17155 : Covered 17155 17156 :=
  one (certified_pair (j:=17155) (d:=165) p4709527709 p4709528039 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p12202271 : Nat.Prime 12202271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (571, 1), (2137, 1)]) (.cons p2 (.cons p5 (.cons p571 (.cons p2137 .nil)))) (by decide +kernel)
private theorem p4710076607 : Nat.Prime 4710076607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (193, 1), (12202271, 1)]) (.cons p2 (.cons p193 (.cons p12202271 .nil))) (by decide +kernel)
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p5381 : Nat.Prime 5381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p43049 : Nat.Prime 43049 :=
  certified_prime (a:=3) (f:=[(2, 3), (5381, 1)]) (.cons p2 (.cons p5381 .nil)) (by decide +kernel)
private theorem p4710077189 : Nat.Prime 4710077189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (1609, 1), (43049, 1)]) (.cons p2 (.cons p17 (.cons p1609 (.cons p43049 .nil)))) (by decide +kernel)
private theorem row17156 : Covered 17156 17157 :=
  one (certified_pair (j:=17156) (d:=291) p4710076607 p4710077189 (by decide +kernel))
private theorem p23593 : Nat.Prime 23593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (983, 1)]) (.cons p2 (.cons p3 (.cons p983 .nil))) (by decide +kernel)
private theorem p4710625567 : Nat.Prime 4710625567 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (107, 1), (311, 1), (23593, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p311 (.cons p23593 .nil))))) (by decide +kernel)
private theorem p35381 : Nat.Prime 35381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4710626341 : Nat.Prime 4710626341 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (317, 1), (35381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p317 (.cons p35381 .nil)))))) (by decide +kernel)
private theorem row17157 : Covered 17157 17158 :=
  one (certified_pair (j:=17157) (d:=387) p4710625567 p4710626341 (by decide +kernel))
private theorem p3607 : Nat.Prime 3607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p601 .nil))) (by decide +kernel)
private theorem p32653 : Nat.Prime 32653 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p4711174841 : Nat.Prime 4711174841 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (3607, 1), (32653, 1)]) (.cons p2 (.cons p5 (.cons p3607 (.cons p32653 .nil)))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p1300711 : Nat.Prime 1300711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (191, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p227 .nil))))) (by decide +kernel)
private theorem p4711175243 : Nat.Prime 4711175243 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1811, 1), (1300711, 1)]) (.cons p2 (.cons p1811 (.cons p1300711 .nil))) (by decide +kernel)
private theorem row17158 : Covered 17158 17159 :=
  one (certified_pair (j:=17158) (d:=201) p4711174841 p4711175243 (by decide +kernel))
private theorem p13679 : Nat.Prime 13679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p977 .nil))) (by decide +kernel)
private theorem p246223 : Nat.Prime 246223 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (13679, 1)]) (.cons p2 (.cons p3 (.cons p13679 .nil))) (by decide +kernel)
private theorem p45305033 : Nat.Prime 45305033 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (246223, 1)]) (.cons p2 (.cons p23 (.cons p246223 .nil))) (by decide +kernel)
private theorem p4711723433 : Nat.Prime 4711723433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (45305033, 1)]) (.cons p2 (.cons p13 (.cons p45305033 .nil))) (by decide +kernel)
private theorem p1033273 : Nat.Prime 1033273 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (113, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p127 .nil)))) (by decide +kernel)
private theorem p471172489 : Nat.Prime 471172489 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (19, 1), (1033273, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1033273 .nil)))) (by decide +kernel)
private theorem p4711724891 : Nat.Prime 4711724891 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (471172489, 1)]) (.cons p2 (.cons p5 (.cons p471172489 .nil))) (by decide +kernel)
private theorem row17159 : Covered 17159 17160 :=
  one (certified_pair (j:=17159) (d:=729) p4711723433 p4711724891 (by decide +kernel))
private theorem p551143 : Nat.Prime 551143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (67, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p457 .nil)))) (by decide +kernel)
private theorem p4712272651 : Nat.Prime 4712272651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (19, 1), (551143, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p551143 .nil))))) (by decide +kernel)
private theorem p460903 : Nat.Prime 460903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (19, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p311 .nil))))) (by decide +kernel)
private theorem p2765419 : Nat.Prime 2765419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (460903, 1)]) (.cons p2 (.cons p3 (.cons p460903 .nil))) (by decide +kernel)
private theorem p4712273977 : Nat.Prime 4712273977 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (71, 1), (2765419, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p2765419 .nil)))) (by decide +kernel)
private theorem row17160 : Covered 17160 17161 :=
  one (certified_pair (j:=17160) (d:=663) p4712272651 p4712273977 (by decide +kernel))
private theorem p99259 : Nat.Prime 99259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (71, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p233 .nil)))) (by decide +kernel)
private theorem p992591 : Nat.Prime 992591 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (99259, 1)]) (.cons p2 (.cons p5 (.cons p99259 .nil))) (by decide +kernel)
private theorem p4712822069 : Nat.Prime 4712822069 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1187, 1), (992591, 1)]) (.cons p2 (.cons p1187 (.cons p992591 .nil))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p638767 : Nat.Prime 638767 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (3943, 1)]) (.cons p2 (.cons p3 (.cons p3943 .nil))) (by decide +kernel)
private theorem p4712822927 : Nat.Prime 4712822927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (31, 1), (638767, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p31 (.cons p638767 .nil))))) (by decide +kernel)
private theorem row17161 : Covered 17161 17162 :=
  one (certified_pair (j:=17161) (d:=429) p4712822069 p4712822927 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p31081 : Nat.Prime 31081 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p4713371489 : Nat.Prime 4713371489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (677, 1), (31081, 1)]) (.cons p2 (.cons p7 (.cons p677 (.cons p31081 .nil)))) (by decide +kernel)
private theorem p87877 : Nat.Prime 87877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (2441, 1)]) (.cons p2 (.cons p3 (.cons p2441 .nil))) (by decide +kernel)
private theorem p4042343 : Nat.Prime 4042343 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (87877, 1)]) (.cons p2 (.cons p23 (.cons p87877 .nil))) (by decide +kernel)
private theorem p4713371939 : Nat.Prime 4713371939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (53, 1), (4042343, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p4042343 .nil)))) (by decide +kernel)
private theorem row17162 : Covered 17162 17163 :=
  one (certified_pair (j:=17162) (d:=225) p4713371489 p4713371939 (by decide +kernel))
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p152111 : Nat.Prime 152111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p53 .nil))))) (by decide +kernel)
private theorem p4713919891 : Nat.Prime 4713919891 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1033, 1), (152111, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1033 (.cons p152111 .nil))))) (by decide +kernel)
private theorem p8363 : Nat.Prime 8363 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (113, 1)]) (.cons p2 (.cons p37 (.cons p113 .nil))) (by decide +kernel)
private theorem p4713922033 : Nat.Prime 4713922033 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (8363, 1), (11743, 1)]) (.cons p2 (.cons p3 (.cons p8363 (.cons p11743 .nil)))) (by decide +kernel)
private theorem row17163 : Covered 17163 17164 :=
  one (certified_pair (j:=17163) (d:=1071) p4713919891 p4713922033 (by decide +kernel))
private theorem p1423451 : Nat.Prime 1423451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 3), (83, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p25622119 : Nat.Prime 25622119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1423451, 1)]) (.cons p2 (.cons p3 (.cons p1423451 .nil))) (by decide +kernel)
private theorem p4714469897 : Nat.Prime 4714469897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (25622119, 1)]) (.cons p2 (.cons p23 (.cons p25622119 .nil))) (by decide +kernel)
private theorem p13709 : Nat.Prime 13709 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (149, 1)]) (.cons p2 (.cons p23 (.cons p149 .nil))) (by decide +kernel)
private theorem p14641213 : Nat.Prime 14641213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (89, 1), (13709, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p13709 .nil)))) (by decide +kernel)
private theorem p4714470587 : Nat.Prime 4714470587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (23, 1), (14641213, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p14641213 .nil)))) (by decide +kernel)
private theorem row17164 : Covered 17164 17165 :=
  one (certified_pair (j:=17164) (d:=345) p4714469897 p4714470587 (by decide +kernel))
private theorem p36877 : Nat.Prime 36877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p63929 : Nat.Prime 63929 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (131, 1)]) (.cons p2 (.cons p61 (.cons p131 .nil))) (by decide +kernel)
private theorem p4715019467 : Nat.Prime 4715019467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (36877, 1), (63929, 1)]) (.cons p2 (.cons p36877 (.cons p63929 .nil))) (by decide +kernel)
private theorem p3929183 : Nat.Prime 3929183 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (229, 1), (373, 1)]) (.cons p2 (.cons p23 (.cons p229 (.cons p373 .nil)))) (by decide +kernel)
private theorem p117875491 : Nat.Prime 117875491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (3929183, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3929183 .nil)))) (by decide +kernel)
private theorem p4715019641 : Nat.Prime 4715019641 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (117875491, 1)]) (.cons p2 (.cons p5 (.cons p117875491 .nil))) (by decide +kernel)
private theorem row17165 : Covered 17165 17166 :=
  one (certified_pair (j:=17165) (d:=87) p4715019467 p4715019641 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p1984667 : Nat.Prime 1984667 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (4703, 1)]) (.cons p2 (.cons p211 (.cons p4703 .nil))) (by decide +kernel)
private theorem p130988023 : Nat.Prime 130988023 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (1984667, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1984667 .nil)))) (by decide +kernel)
private theorem p4715568829 : Nat.Prime 4715568829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (130988023, 1)]) (.cons p2 (.cons p3 (.cons p130988023 .nil))) (by decide +kernel)
private theorem p7345123 : Nat.Prime 7345123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (107, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p107 (.cons p673 .nil))))) (by decide +kernel)
private theorem p4715568967 : Nat.Prime 4715568967 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (107, 1), (7345123, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p7345123 .nil)))) (by decide +kernel)
private theorem row17166 : Covered 17166 17167 :=
  one (certified_pair (j:=17166) (d:=69) p4715568829 p4715568967 (by decide +kernel))
private theorem p12601 : Nat.Prime 12601 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p277223 : Nat.Prime 277223 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (12601, 1)]) (.cons p2 (.cons p11 (.cons p12601 .nil))) (by decide +kernel)
private theorem p4716117677 : Nat.Prime 4716117677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (4253, 1), (277223, 1)]) (.cons p2 (.cons p4253 (.cons p277223 .nil))) (by decide +kernel)
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p18223 : Nat.Prime 18223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3037, 1)]) (.cons p2 (.cons p3 (.cons p3037 .nil))) (by decide +kernel)
private theorem p728921 : Nat.Prime 728921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (18223, 1)]) (.cons p2 (.cons p5 (.cons p18223 .nil))) (by decide +kernel)
private theorem p4716118871 : Nat.Prime 4716118871 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (647, 1), (728921, 1)]) (.cons p2 (.cons p5 (.cons p647 (.cons p728921 .nil)))) (by decide +kernel)
private theorem row17167 : Covered 17167 17168 :=
  one (certified_pair (j:=17167) (d:=597) p4716117677 p4716118871 (by decide +kernel))
private theorem p401077 : Nat.Prime 401077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (13, 1), (857, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p857 .nil)))) (by decide +kernel)
private theorem p2406463 : Nat.Prime 2406463 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (401077, 1)]) (.cons p2 (.cons p3 (.cons p401077 .nil))) (by decide +kernel)
private theorem p4716667481 : Nat.Prime 4716667481 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (2406463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2406463 .nil)))) (by decide +kernel)
private theorem p4716667883 : Nat.Prime 4716667883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 2), (71, 1), (101, 1), (911, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p101 (.cons p911 .nil))))) (by decide +kernel)
private theorem row17168 : Covered 17168 17169 :=
  one (certified_pair (j:=17168) (d:=201) p4716667481 p4716667883 (by decide +kernel))
private theorem p195427 : Nat.Prime 195427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (7, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p47 .nil))))) (by decide +kernel)
private theorem p4717216927 : Nat.Prime 4717216927 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 4), (149, 1), (195427, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p195427 .nil)))) (by decide +kernel)
private theorem p75991 : Nat.Prime 75991 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p149 .nil))))) (by decide +kernel)
private theorem p4717217317 : Nat.Prime 4717217317 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (739, 1), (75991, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p739 (.cons p75991 .nil))))) (by decide +kernel)
private theorem row17169 : Covered 17169 17170 :=
  one (certified_pair (j:=17169) (d:=195) p4717216927 p4717217317 (by decide +kernel))
private theorem p3584929 : Nat.Prime 3584929 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (107, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p349 .nil)))) (by decide +kernel)
private theorem p2358883283 : Nat.Prime 2358883283 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1), (3584929, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p3584929 .nil)))) (by decide +kernel)
private theorem p4717766567 : Nat.Prime 4717766567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2358883283, 1)]) (.cons p2 (.cons p2358883283 .nil)) (by decide +kernel)
private theorem p14891 : Nat.Prime 14891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1489, 1)]) (.cons p2 (.cons p5 (.cons p1489 .nil))) (by decide +kernel)
private theorem p4717766621 : Nat.Prime 4717766621 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (31, 1), (73, 1), (14891, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 (.cons p73 (.cons p14891 .nil)))))) (by decide +kernel)
private theorem row17170 : Covered 17170 17171 :=
  one (certified_pair (j:=17170) (d:=27) p4717766567 p4717766621 (by decide +kernel))
private theorem p2473 : Nat.Prime 2473 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p36691 : Nat.Prime 36691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (1223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1223 .nil)))) (by decide +kernel)
private theorem p4718315837 : Nat.Prime 4718315837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (2473, 1), (36691, 1)]) (.cons p2 (.cons p13 (.cons p2473 (.cons p36691 .nil)))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p4718316359 : Nat.Prime 4718316359 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (139, 1), (619, 1), (3917, 1)]) (.cons p2 (.cons p7 (.cons p139 (.cons p619 (.cons p3917 .nil))))) (by decide +kernel)
private theorem row17171 : Covered 17171 17172 :=
  one (certified_pair (j:=17171) (d:=261) p4718315837 p4718316359 (by decide +kernel))
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p393238789 : Nat.Prime 393238789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5479, 1), (5981, 1)]) (.cons p2 (.cons p3 (.cons p5479 (.cons p5981 .nil)))) (by decide +kernel)
private theorem p4718865469 : Nat.Prime 4718865469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (393238789, 1)]) (.cons p2 (.cons p3 (.cons p393238789 .nil))) (by decide +kernel)
private theorem p2333 : Nat.Prime 2333 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (53, 1)]) (.cons p2 (.cons p11 (.cons p53 .nil))) (by decide +kernel)
private theorem p262159211 : Nat.Prime 262159211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (661, 1), (2333, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p661 (.cons p2333 .nil))))) (by decide +kernel)
private theorem p4718865799 : Nat.Prime 4718865799 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (262159211, 1)]) (.cons p2 (.cons p3 (.cons p262159211 .nil))) (by decide +kernel)
private theorem row17172 : Covered 17172 17173 :=
  one (certified_pair (j:=17172) (d:=165) p4718865469 p4718865799 (by decide +kernel))
private theorem p6871 : Nat.Prime 6871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p229 .nil)))) (by decide +kernel)
private theorem p4719415061 : Nat.Prime 4719415061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (61, 1), (563, 1), (6871, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p563 (.cons p6871 .nil))))) (by decide +kernel)
private theorem p38959 : Nat.Prime 38959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (43, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p151 .nil)))) (by decide +kernel)
private theorem p4719415343 : Nat.Prime 4719415343 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (37, 1), (1637, 1), (38959, 1)]) (.cons p2 (.cons p37 (.cons p1637 (.cons p38959 .nil)))) (by decide +kernel)
private theorem row17173 : Covered 17173 17174 :=
  one (certified_pair (j:=17173) (d:=141) p4719415061 p4719415343 (by decide +kernel))
private theorem p80849 : Nat.Prime 80849 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (163, 1)]) (.cons p2 (.cons p31 (.cons p163 .nil))) (by decide +kernel)
private theorem p471996463 : Nat.Prime 471996463 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (139, 1), (80849, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p80849 .nil))))) (by decide +kernel)
private theorem p4719964631 : Nat.Prime 4719964631 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (471996463, 1)]) (.cons p2 (.cons p5 (.cons p471996463 .nil))) (by decide +kernel)
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4719964973 : Nat.Prime 4719964973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (653, 1), (971, 1), (1861, 1)]) (.cons p2 (.cons p653 (.cons p971 (.cons p1861 .nil)))) (by decide +kernel)
private theorem row17174 : Covered 17174 17175 :=
  one (certified_pair (j:=17174) (d:=171) p4719964631 p4719964973 (by decide +kernel))
private theorem p32497 : Nat.Prime 32497 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p677 .nil))) (by decide +kernel)
private theorem p4720514221 : Nat.Prime 4720514221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (269, 1), (32497, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p269 (.cons p32497 .nil))))) (by decide +kernel)
private theorem p13421 : Nat.Prime 13421 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (11, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4720514647 : Nat.Prime 4720514647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (31, 2), (61, 1), (13421, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p61 (.cons p13421 .nil))))) (by decide +kernel)
private theorem row17175 : Covered 17175 17176 :=
  one (certified_pair (j:=17175) (d:=213) p4720514221 p4720514647 (by decide +kernel))
private theorem p3130679 : Nat.Prime 3130679 :=
  certified_prime (a:=13) (f:=[(2, 1), (41, 1), (73, 1), (523, 1)]) (.cons p2 (.cons p41 (.cons p73 (.cons p523 .nil)))) (by decide +kernel)
private theorem p4721063933 : Nat.Prime 4721063933 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (13, 1), (29, 1), (3130679, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p3130679 .nil)))) (by decide +kernel)
private theorem p1950853 : Nat.Prime 1950853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (73, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p131 .nil))))) (by decide +kernel)
private theorem p2360532131 : Nat.Prime 2360532131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (1950853, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1950853 .nil)))) (by decide +kernel)
private theorem p4721064263 : Nat.Prime 4721064263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2360532131, 1)]) (.cons p2 (.cons p2360532131 .nil)) (by decide +kernel)
private theorem row17176 : Covered 17176 17177 :=
  one (certified_pair (j:=17176) (d:=165) p4721063933 p4721064263 (by decide +kernel))
private theorem p81559 : Nat.Prime 81559 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (23, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p197 .nil)))) (by decide +kernel)
private theorem p4721613629 : Nat.Prime 4721613629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (41, 1), (353, 1), (81559, 1)]) (.cons p2 (.cons p41 (.cons p353 (.cons p81559 .nil)))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p1591913 : Nat.Prime 1591913 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (31, 1), (131, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p131 .nil)))) (by decide +kernel)
private theorem p4721613959 : Nat.Prime 4721613959 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (1483, 1), (1591913, 1)]) (.cons p2 (.cons p1483 (.cons p1591913 .nil))) (by decide +kernel)
private theorem row17177 : Covered 17177 17178 :=
  one (certified_pair (j:=17177) (d:=165) p4721613629 p4721613959 (by decide +kernel))
private theorem p786241 : Nat.Prime 786241 :=
  certified_prime (a:=53) (f:=[(2, 6), (3, 3), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p4722163447 : Nat.Prime 4722163447 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (13, 1), (786241, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p13 (.cons p786241 .nil)))))) (by decide +kernel)
private theorem p4858193 : Nat.Prime 4858193 :=
  certified_prime (a:=5) (f:=[(2, 4), (17, 1), (53, 1), (337, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p337 .nil)))) (by decide +kernel)
private theorem p4722163597 : Nat.Prime 4722163597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 5), (4858193, 1)]) (.cons p2 (.cons p3 (.cons p4858193 .nil))) (by decide +kernel)
private theorem row17178 : Covered 17178 17179 :=
  one (certified_pair (j:=17178) (d:=75) p4722163447 p4722163597 (by decide +kernel))
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p152267 : Nat.Prime 152267 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (4007, 1)]) (.cons p2 (.cons p19 (.cons p4007 .nil))) (by decide +kernel)
private theorem p4722713273 : Nat.Prime 4722713273 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (3877, 1), (152267, 1)]) (.cons p2 (.cons p3877 (.cons p152267 .nil))) (by decide +kernel)
private theorem p2539093 : Nat.Prime 2539093 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (457, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p457 (.cons p463 .nil)))) (by decide +kernel)
private theorem p15234559 : Nat.Prime 15234559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2539093, 1)]) (.cons p2 (.cons p3 (.cons p2539093 .nil))) (by decide +kernel)
private theorem p4722713291 : Nat.Prime 4722713291 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (15234559, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p15234559 .nil)))) (by decide +kernel)
private theorem row17179 : Covered 17179 17180 :=
  one (certified_pair (j:=17179) (d:=9) p4722713273 p4722713291 (by decide +kernel))
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p161159 : Nat.Prime 161159 :=
  certified_prime (a:=11) (f:=[(2, 1), (19, 1), (4241, 1)]) (.cons p2 (.cons p19 (.cons p4241 .nil))) (by decide +kernel)
private theorem p322319 : Nat.Prime 322319 :=
  certified_prime (a:=7) (f:=[(2, 1), (161159, 1)]) (.cons p2 (.cons p161159 .nil)) (by decide +kernel)
private theorem p4723262627 : Nat.Prime 4723262627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (431, 1), (322319, 1)]) (.cons p2 (.cons p17 (.cons p431 (.cons p322319 .nil)))) (by decide +kernel)
private theorem p404389 : Nat.Prime 404389 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (47, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p239 .nil)))) (by decide +kernel)
private theorem p4723263521 : Nat.Prime 4723263521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (73, 1), (404389, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p404389 .nil)))) (by decide +kernel)
private theorem row17180 : Covered 17180 17181 :=
  one (certified_pair (j:=17180) (d:=447) p4723262627 p4723263521 (by decide +kernel))
private theorem p129193 : Nat.Prime 129193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (769, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p769 .nil)))) (by decide +kernel)
private theorem p4723812853 : Nat.Prime 4723812853 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 2), (3, 1), (11, 1), (277, 1), (129193, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p277 (.cons p129193 .nil))))) (by decide +kernel)
private theorem p2023913 : Nat.Prime 2023913 :=
  certified_prime (a:=5) (f:=[(2, 3), (11, 1), (109, 1), (211, 1)]) (.cons p2 (.cons p11 (.cons p109 (.cons p211 .nil)))) (by decide +kernel)
private theorem p4723812943 : Nat.Prime 4723812943 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 1), (389, 1), (2023913, 1)]) (.cons p2 (.cons p3 (.cons p389 (.cons p2023913 .nil)))) (by decide +kernel)
private theorem row17181 : Covered 17181 17182 :=
  one (certified_pair (j:=17181) (d:=45) p4723812853 p4723812943 (by decide +kernel))
private theorem p30529 : Nat.Prime 30529 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (53, 1)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p4724362751 : Nat.Prime 4724362751 :=
  certified_prime_with_fuel (fuel:=33) (a:=22) (f:=[(2, 1), (5, 3), (619, 1), (30529, 1)]) (.cons p2 (.cons p5 (.cons p619 (.cons p30529 .nil)))) (by decide +kernel)
private theorem p17183 : Nat.Prime 17183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (71, 1)]) (.cons p2 (.cons p11 (.cons p71 .nil))) (by decide +kernel)
private theorem p34367 : Nat.Prime 34367 :=
  certified_prime (a:=5) (f:=[(2, 1), (17183, 1)]) (.cons p2 (.cons p17183 .nil)) (by decide +kernel)
private theorem p4724362757 : Nat.Prime 4724362757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (34367, 2)]) (.cons p2 (.cons p34367 .nil)) (by decide +kernel)
private theorem row17182 : Covered 17182 17183 :=
  one (certified_pair (j:=17182) (d:=3) p4724362751 p4724362757 (by decide +kernel))
private theorem p366841 : Nat.Prime 366841 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (1019, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1019 .nil)))) (by decide +kernel)
private theorem p4724912081 : Nat.Prime 4724912081 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (7, 1), (23, 1), (366841, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p366841 .nil))))) (by decide +kernel)
private theorem p4987 : Nat.Prime 4987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p13933 : Nat.Prime 13933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p473723 : Nat.Prime 473723 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (13933, 1)]) (.cons p2 (.cons p17 (.cons p13933 .nil))) (by decide +kernel)
private theorem p4724913203 : Nat.Prime 4724913203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (4987, 1), (473723, 1)]) (.cons p2 (.cons p4987 (.cons p473723 .nil))) (by decide +kernel)
private theorem row17183 : Covered 17183 17184 :=
  one (certified_pair (j:=17183) (d:=561) p4724912081 p4724913203 (by decide +kernel))
private theorem p52505137 : Nat.Prime 52505137 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (23, 1), (83, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p83 (.cons p191 .nil))))) (by decide +kernel)
private theorem p4725462331 : Nat.Prime 4725462331 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (52505137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p52505137 .nil)))) (by decide +kernel)
private theorem p4725462793 : Nat.Prime 4725462793 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 3), (3, 1), (19, 1), (23, 1), (349, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p349 (.cons p1291 .nil)))))) (by decide +kernel)
private theorem row17184 : Covered 17184 17185 :=
  one (certified_pair (j:=17184) (d:=231) p4725462331 p4725462793 (by decide +kernel))
private theorem p4933207 : Nat.Prime 4933207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (223, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p223 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p4726012307 : Nat.Prime 4726012307 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (479, 1), (4933207, 1)]) (.cons p2 (.cons p479 (.cons p4933207 .nil))) (by decide +kernel)
private theorem p2459 : Nat.Prime 2459 :=
  certified_prime (a:=2) (f:=[(2, 1), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p413113 : Nat.Prime 413113 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (2459, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2459 .nil)))) (by decide +kernel)
private theorem p4726012721 : Nat.Prime 4726012721 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (13, 1), (413113, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p413113 .nil))))) (by decide +kernel)
private theorem row17185 : Covered 17185 17186 :=
  one (certified_pair (j:=17185) (d:=207) p4726012307 p4726012721 (by decide +kernel))
private theorem p14879 : Nat.Prime 14879 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (173, 1)]) (.cons p2 (.cons p43 (.cons p173 .nil))) (by decide +kernel)
private theorem p29759 : Nat.Prime 29759 :=
  certified_prime (a:=7) (f:=[(2, 1), (14879, 1)]) (.cons p2 (.cons p14879 .nil)) (by decide +kernel)
private theorem p4726562453 : Nat.Prime 4726562453 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (59, 1), (673, 1), (29759, 1)]) (.cons p2 (.cons p59 (.cons p673 (.cons p29759 .nil)))) (by decide +kernel)
private theorem p21277 : Nat.Prime 21277 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p1021297 : Nat.Prime 1021297 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (21277, 1)]) (.cons p2 (.cons p3 (.cons p21277 .nil))) (by decide +kernel)
private theorem p181790867 : Nat.Prime 181790867 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (1021297, 1)]) (.cons p2 (.cons p89 (.cons p1021297 .nil))) (by decide +kernel)
private theorem p4726562543 : Nat.Prime 4726562543 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (13, 1), (181790867, 1)]) (.cons p2 (.cons p13 (.cons p181790867 .nil))) (by decide +kernel)
private theorem row17186 : Covered 17186 17187 :=
  one (certified_pair (j:=17186) (d:=45) p4726562453 p4726562543 (by decide +kernel))
private theorem p17905729 : Nat.Prime 17905729 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 1), (179, 1), (521, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p521 .nil)))) (by decide +kernel)
private theorem p4727112457 : Nat.Prime 4727112457 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 3), (3, 1), (11, 1), (17905729, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17905729 .nil)))) (by decide +kernel)
private theorem p4481 : Nat.Prime 4481 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8963 : Nat.Prime 8963 :=
  certified_prime (a:=2) (f:=[(2, 1), (4481, 1)]) (.cons p2 (.cons p4481 .nil)) (by decide +kernel)
private theorem p179261 : Nat.Prime 179261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (8963, 1)]) (.cons p2 (.cons p5 (.cons p8963 .nil))) (by decide +kernel)
private theorem p4727112571 : Nat.Prime 4727112571 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (293, 1), (179261, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p293 (.cons p179261 .nil))))) (by decide +kernel)
private theorem row17187 : Covered 17187 17188 :=
  one (certified_pair (j:=17187) (d:=57) p4727112457 p4727112571 (by decide +kernel))
private theorem p4727662421 : Nat.Prime 4727662421 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 2), (37, 1), (929, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 (.cons p37 (.cons p929 .nil)))))) (by decide +kernel)
private theorem p19864129 : Nat.Prime 19864129 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (307, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p307 (.cons p337 .nil)))) (by decide +kernel)
private theorem p4727662703 : Nat.Prime 4727662703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (19864129, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19864129 .nil)))) (by decide +kernel)
private theorem row17188 : Covered 17188 17189 :=
  one (certified_pair (j:=17188) (d:=141) p4727662421 p4727662703 (by decide +kernel))
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p780233 : Nat.Prime 780233 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (5737, 1)]) (.cons p2 (.cons p17 (.cons p5737 .nil))) (by decide +kernel)
private theorem p23406991 : Nat.Prime 23406991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (780233, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p780233 .nil)))) (by decide +kernel)
private theorem p4728212183 : Nat.Prime 4728212183 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (101, 1), (23406991, 1)]) (.cons p2 (.cons p101 (.cons p23406991 .nil))) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p10103 : Nat.Prime 10103 :=
  certified_prime (a:=5) (f:=[(2, 1), (5051, 1)]) (.cons p2 (.cons p5051 .nil)) (by decide +kernel)
private theorem p606181 : Nat.Prime 606181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (10103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p10103 .nil)))) (by decide +kernel)
private theorem p3637087 : Nat.Prime 3637087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (606181, 1)]) (.cons p2 (.cons p3 (.cons p606181 .nil))) (by decide +kernel)
private theorem p4728213101 : Nat.Prime 4728213101 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (3637087, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3637087 .nil)))) (by decide +kernel)
private theorem row17189 : Covered 17189 17190 :=
  one (certified_pair (j:=17189) (d:=459) p4728212183 p4728213101 (by decide +kernel))
private theorem p1694897 : Nat.Prime 1694897 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (37, 1), (409, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p409 .nil)))) (by decide +kernel)
private theorem p4728762631 : Nat.Prime 4728762631 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1), (1694897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p1694897 .nil))))) (by decide +kernel)
private theorem p246907 : Nat.Prime 246907 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (29, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p43 .nil))))) (by decide +kernel)
private theorem p394063573 : Nat.Prime 394063573 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (246907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p246907 .nil))))) (by decide +kernel)
private theorem p4728762877 : Nat.Prime 4728762877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (394063573, 1)]) (.cons p2 (.cons p3 (.cons p394063573 .nil))) (by decide +kernel)
private theorem row17190 : Covered 17190 17191 :=
  one (certified_pair (j:=17190) (d:=123) p4728762631 p4728762877 (by decide +kernel))
private theorem p1064201 : Nat.Prime 1064201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (17, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p313 .nil)))) (by decide +kernel)
private theorem p2128403 : Nat.Prime 2128403 :=
  certified_prime (a:=2) (f:=[(2, 1), (1064201, 1)]) (.cons p2 (.cons p1064201 .nil)) (by decide +kernel)
private theorem p4729311467 : Nat.Prime 4729311467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (101, 1), (2128403, 1)]) (.cons p2 (.cons p11 (.cons p101 (.cons p2128403 .nil)))) (by decide +kernel)
private theorem p3095101 : Nat.Prime 3095101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (19, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p181 .nil))))) (by decide +kernel)
private theorem p4729314329 : Nat.Prime 4729314329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (191, 1), (3095101, 1)]) (.cons p2 (.cons p191 (.cons p3095101 .nil))) (by decide +kernel)
private theorem row17191 : Covered 17191 17192 :=
  one (certified_pair (j:=17191) (d:=1431) p4729311467 p4729314329 (by decide +kernel))
private theorem p137177 : Nat.Prime 137177 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (1319, 1)]) (.cons p2 (.cons p13 (.cons p1319 .nil))) (by decide +kernel)
private theorem p236493149 : Nat.Prime 236493149 :=
  certified_prime (a:=2) (f:=[(2, 2), (431, 1), (137177, 1)]) (.cons p2 (.cons p431 (.cons p137177 .nil))) (by decide +kernel)
private theorem p4729862981 : Nat.Prime 4729862981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (236493149, 1)]) (.cons p2 (.cons p5 (.cons p236493149 .nil))) (by decide +kernel)
private theorem p337847369 : Nat.Prime 337847369 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (149, 1), (12323, 1)]) (.cons p2 (.cons p23 (.cons p149 (.cons p12323 .nil)))) (by decide +kernel)
private theorem p4729863167 : Nat.Prime 4729863167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (337847369, 1)]) (.cons p2 (.cons p7 (.cons p337847369 .nil))) (by decide +kernel)
private theorem row17192 : Covered 17192 17193 :=
  one (certified_pair (j:=17192) (d:=93) p4729862981 p4729863167 (by decide +kernel))
private theorem p46376591 : Nat.Prime 46376591 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (13, 1), (53, 2), (127, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 (.cons p127 .nil))))) (by decide +kernel)
private theorem p4730412283 : Nat.Prime 4730412283 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (46376591, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p46376591 .nil)))) (by decide +kernel)
private theorem p2463757 : Nat.Prime 2463757 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (31, 1), (37, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p179 .nil))))) (by decide +kernel)
private theorem p9855029 : Nat.Prime 9855029 :=
  certified_prime (a:=2) (f:=[(2, 2), (2463757, 1)]) (.cons p2 (.cons p2463757 .nil)) (by decide +kernel)
private theorem p19710059 : Nat.Prime 19710059 :=
  certified_prime (a:=2) (f:=[(2, 1), (9855029, 1)]) (.cons p2 (.cons p9855029 .nil)) (by decide +kernel)
private theorem p39420119 : Nat.Prime 39420119 :=
  certified_prime (a:=7) (f:=[(2, 1), (19710059, 1)]) (.cons p2 (.cons p19710059 .nil)) (by decide +kernel)
private theorem p4730414281 : Nat.Prime 4730414281 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (39420119, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p39420119 .nil)))) (by decide +kernel)
private theorem row17193 : Covered 17193 17194 :=
  one (certified_pair (j:=17193) (d:=999) p4730412283 p4730414281 (by decide +kernel))
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p5280091 : Nat.Prime 5280091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (2411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p2411 .nil))))) (by decide +kernel)
private theorem p84481457 : Nat.Prime 84481457 :=
  certified_prime (a:=3) (f:=[(2, 4), (5280091, 1)]) (.cons p2 (.cons p5280091 .nil)) (by decide +kernel)
private theorem p4730961593 : Nat.Prime 4730961593 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (84481457, 1)]) (.cons p2 (.cons p7 (.cons p84481457 .nil))) (by decide +kernel)
private theorem p4113883 : Nat.Prime 4113883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (29, 1), (37, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 (.cons p71 .nil))))) (by decide +kernel)
private theorem p4730965451 : Nat.Prime 4730965451 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 2), (23, 1), (4113883, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p4113883 .nil)))) (by decide +kernel)
private theorem row17194 : Covered 17194 17195 :=
  one (certified_pair (j:=17194) (d:=1929) p4730961593 p4730965451 (by decide +kernel))
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p734479 : Nat.Prime 734479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (163, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p751 .nil)))) (by decide +kernel)
private theorem p4731513719 : Nat.Prime 4731513719 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (3221, 1), (734479, 1)]) (.cons p2 (.cons p3221 (.cons p734479 .nil))) (by decide +kernel)
private theorem p4759 : Nat.Prime 4759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2560343 : Nat.Prime 2560343 :=
  certified_prime (a:=5) (f:=[(2, 1), (269, 1), (4759, 1)]) (.cons p2 (.cons p269 (.cons p4759 .nil))) (by decide +kernel)
private theorem p1182878467 : Nat.Prime 1182878467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (2560343, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p2560343 .nil))))) (by decide +kernel)
private theorem p4731513869 : Nat.Prime 4731513869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1182878467, 1)]) (.cons p2 (.cons p1182878467 .nil)) (by decide +kernel)
private theorem row17195 : Covered 17195 17196 :=
  one (certified_pair (j:=17195) (d:=75) p4731513719 p4731513869 (by decide +kernel))
private theorem p4732064047 : Nat.Prime 4732064047 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (331, 1), (503, 1), (1579, 1)]) (.cons p2 (.cons p3 (.cons p331 (.cons p503 (.cons p1579 .nil))))) (by decide +kernel)
private theorem p1433 : Nat.Prime 1433 :=
  certified_prime (a:=3) (f:=[(2, 3), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p56334097 : Nat.Prime 56334097 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (7, 1), (13, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p1433 .nil))))) (by decide +kernel)
private theorem p4732064149 : Nat.Prime 4732064149 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (56334097, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p56334097 .nil)))) (by decide +kernel)
private theorem row17196 : Covered 17196 17197 :=
  one (certified_pair (j:=17196) (d:=51) p4732064047 p4732064149 (by decide +kernel))
private theorem p90469 : Nat.Prime 90469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p359 .nil)))) (by decide +kernel)
private theorem p4732614329 : Nat.Prime 4732614329 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (503, 1), (90469, 1)]) (.cons p2 (.cons p13 (.cons p503 (.cons p90469 .nil)))) (by decide +kernel)
private theorem p86491 : Nat.Prime 86491 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (31, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4732614539 : Nat.Prime 4732614539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (109, 1), (251, 1), (86491, 1)]) (.cons p2 (.cons p109 (.cons p251 (.cons p86491 .nil)))) (by decide +kernel)
private theorem row17197 : Covered 17197 17198 :=
  one (certified_pair (j:=17197) (d:=105) p4732614329 p4732614539 (by decide +kernel))
private theorem p1183291033 : Nat.Prime 1183291033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (11, 1), (521, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p521 (.cons p1229 .nil)))))) (by decide +kernel)
private theorem p4733164133 : Nat.Prime 4733164133 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1183291033, 1)]) (.cons p2 (.cons p1183291033 .nil)) (by decide +kernel)
private theorem p47129 : Nat.Prime 47129 :=
  certified_prime (a:=3) (f:=[(2, 3), (43, 1), (137, 1)]) (.cons p2 (.cons p43 (.cons p137 .nil))) (by decide +kernel)
private theorem p4733165471 : Nat.Prime 4733165471 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 2), (83, 1), (47129, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p47129 .nil))))) (by decide +kernel)
private theorem row17198 : Covered 17198 17199 :=
  one (certified_pair (j:=17198) (d:=669) p4733164133 p4733165471 (by decide +kernel))
private theorem p10211 : Nat.Prime 10211 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1021, 1)]) (.cons p2 (.cons p5 (.cons p1021 .nil))) (by decide +kernel)
private theorem p81689 : Nat.Prime 81689 :=
  certified_prime (a:=3) (f:=[(2, 3), (10211, 1)]) (.cons p2 (.cons p10211 .nil)) (by decide +kernel)
private theorem p4733714173 : Nat.Prime 4733714173 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (439, 1), (81689, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p439 (.cons p81689 .nil))))) (by decide +kernel)
private theorem p4733716231 : Nat.Prime 4733716231 :=
  certified_prime_with_fuel (fuel:=33) (a:=12) (f:=[(2, 1), (3, 2), (5, 1), (103, 1), (691, 1), (739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p103 (.cons p691 (.cons p739 .nil)))))) (by decide +kernel)
private theorem row17199 : Covered 17199 17200 :=
  one (certified_pair (j:=17199) (d:=1029) p4733714173 p4733716231 (by decide +kernel))
private theorem p94837 : Nat.Prime 94837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1129 .nil)))) (by decide +kernel)
private theorem p2276089 : Nat.Prime 2276089 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (94837, 1)]) (.cons p2 (.cons p3 (.cons p94837 .nil))) (by decide +kernel)
private theorem p22760891 : Nat.Prime 22760891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2276089, 1)]) (.cons p2 (.cons p5 (.cons p2276089 .nil))) (by decide +kernel)
private theorem p591783167 : Nat.Prime 591783167 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (22760891, 1)]) (.cons p2 (.cons p13 (.cons p22760891 .nil))) (by decide +kernel)
private theorem p4734265337 : Nat.Prime 4734265337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (591783167, 1)]) (.cons p2 (.cons p591783167 .nil)) (by decide +kernel)
private theorem p473426593 : Nat.Prime 473426593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (101, 1), (157, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p101 (.cons p157 (.cons p311 .nil))))) (by decide +kernel)
private theorem p4734265931 : Nat.Prime 4734265931 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (473426593, 1)]) (.cons p2 (.cons p5 (.cons p473426593 .nil))) (by decide +kernel)
private theorem row17200 : Covered 17200 17201 :=
  one (certified_pair (j:=17200) (d:=297) p4734265337 p4734265931 (by decide +kernel))
private theorem p9247687 : Nat.Prime 9247687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (421, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 (.cons p523 .nil))))) (by decide +kernel)
private theorem p36990749 : Nat.Prime 36990749 :=
  certified_prime (a:=2) (f:=[(2, 2), (9247687, 1)]) (.cons p2 (.cons p9247687 .nil)) (by decide +kernel)
private theorem p4734815873 : Nat.Prime 4734815873 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (36990749, 1)]) (.cons p2 (.cons p36990749 .nil)) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p5903761 : Nat.Prime 5903761 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (1447, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1447 .nil))))) (by decide +kernel)
private theorem p4734816323 : Nat.Prime 4734816323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (401, 1), (5903761, 1)]) (.cons p2 (.cons p401 (.cons p5903761 .nil))) (by decide +kernel)
private theorem row17201 : Covered 17201 17202 :=
  one (certified_pair (j:=17201) (d:=225) p4734815873 p4734816323 (by decide +kernel))
private theorem p17683 : Nat.Prime 17683 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 .nil)))) (by decide +kernel)
private theorem p4735365937 : Nat.Prime 4735365937 :=
  certified_prime_with_fuel (fuel:=33) (a:=15) (f:=[(2, 4), (3, 1), (7, 1), (797, 1), (17683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p797 (.cons p17683 .nil))))) (by decide +kernel)
private theorem p34883 : Nat.Prime 34883 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (163, 1)]) (.cons p2 (.cons p107 (.cons p163 .nil))) (by decide +kernel)
private theorem p4735367251 : Nat.Prime 4735367251 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (181, 1), (34883, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p34883 .nil))))) (by decide +kernel)
private theorem row17202 : Covered 17202 17203 :=
  one (certified_pair (j:=17202) (d:=657) p4735365937 p4735367251 (by decide +kernel))
private theorem p62603 : Nat.Prime 62603 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (277, 1)]) (.cons p2 (.cons p113 (.cons p277 .nil))) (by decide +kernel)
private theorem p4735916951 : Nat.Prime 4735916951 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 2), (17, 1), (89, 1), (62603, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p89 (.cons p62603 .nil))))) (by decide +kernel)
private theorem p26641 : Nat.Prime 26641 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1183979323 : Nat.Prime 1183979323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (823, 1), (26641, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p26641 .nil)))) (by decide +kernel)
private theorem p4735917293 : Nat.Prime 4735917293 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1183979323, 1)]) (.cons p2 (.cons p1183979323 .nil)) (by decide +kernel)
private theorem row17203 : Covered 17203 17204 :=
  one (certified_pair (j:=17203) (d:=171) p4735916951 p4735917293 (by decide +kernel))
private theorem p1148513 : Nat.Prime 1148513 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (1889, 1)]) (.cons p2 (.cons p19 (.cons p1889 .nil))) (by decide +kernel)
private theorem p4736467613 : Nat.Prime 4736467613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1031, 1), (1148513, 1)]) (.cons p2 (.cons p1031 (.cons p1148513 .nil))) (by decide +kernel)
private theorem p159209 : Nat.Prime 159209 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2843, 1)]) (.cons p2 (.cons p7 (.cons p2843 .nil))) (by decide +kernel)
private theorem p4736467751 : Nat.Prime 4736467751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (17, 1), (159209, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p159209 .nil))))) (by decide +kernel)
private theorem row17204 : Covered 17204 17205 :=
  one (certified_pair (j:=17204) (d:=69) p4736467613 p4736467751 (by decide +kernel))
private theorem p4737018109 : Nat.Prime 4737018109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (29, 1), (523, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p523 (.cons p1531 .nil)))))) (by decide +kernel)
private theorem p3581 : Nat.Prime 3581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p7349 : Nat.Prime 7349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p167 .nil))) (by decide +kernel)
private theorem p263167691 : Nat.Prime 263167691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3581, 1), (7349, 1)]) (.cons p2 (.cons p5 (.cons p3581 (.cons p7349 .nil)))) (by decide +kernel)
private theorem p4737018439 : Nat.Prime 4737018439 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (263167691, 1)]) (.cons p2 (.cons p3 (.cons p263167691 .nil))) (by decide +kernel)
private theorem row17205 : Covered 17205 17206 :=
  one (certified_pair (j:=17205) (d:=165) p4737018109 p4737018439 (by decide +kernel))
private theorem p897947 : Nat.Prime 897947 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (31, 1), (2069, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p2069 .nil)))) (by decide +kernel)
private theorem p4737568373 : Nat.Prime 4737568373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1319, 1), (897947, 1)]) (.cons p2 (.cons p1319 (.cons p897947 .nil))) (by decide +kernel)
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p20771 : Nat.Prime 20771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p67 .nil)))) (by decide +kernel)
private theorem p41543 : Nat.Prime 41543 :=
  certified_prime (a:=5) (f:=[(2, 1), (20771, 1)]) (.cons p2 (.cons p20771 .nil)) (by decide +kernel)
private theorem p830861 : Nat.Prime 830861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (41543, 1)]) (.cons p2 (.cons p5 (.cons p41543 .nil))) (by decide +kernel)
private theorem p4737569423 : Nat.Prime 4737569423 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2851, 1), (830861, 1)]) (.cons p2 (.cons p2851 (.cons p830861 .nil))) (by decide +kernel)
private theorem row17206 : Covered 17206 17207 :=
  one (certified_pair (j:=17206) (d:=525) p4737568373 p4737569423 (by decide +kernel))
private theorem p207521 : Nat.Prime 207521 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (1297, 1)]) (.cons p2 (.cons p5 (.cons p1297 .nil))) (by decide +kernel)
private theorem p1184529869 : Nat.Prime 1184529869 :=
  certified_prime (a:=2) (f:=[(2, 2), (1427, 1), (207521, 1)]) (.cons p2 (.cons p1427 (.cons p207521 .nil))) (by decide +kernel)
private theorem p2369059739 : Nat.Prime 2369059739 :=
  certified_prime (a:=2) (f:=[(2, 1), (1184529869, 1)]) (.cons p2 (.cons p1184529869 .nil)) (by decide +kernel)
private theorem p4738119479 : Nat.Prime 4738119479 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (2369059739, 1)]) (.cons p2 (.cons p2369059739 .nil)) (by decide +kernel)
private theorem p34603 : Nat.Prime 34603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p79 .nil)))) (by decide +kernel)
private theorem p107684537 : Nat.Prime 107684537 :=
  certified_prime (a:=3) (f:=[(2, 3), (389, 1), (34603, 1)]) (.cons p2 (.cons p389 (.cons p34603 .nil))) (by decide +kernel)
private theorem p4738119629 : Nat.Prime 4738119629 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (107684537, 1)]) (.cons p2 (.cons p11 (.cons p107684537 .nil))) (by decide +kernel)
private theorem row17207 : Covered 17207 17208 :=
  one (certified_pair (j:=17207) (d:=75) p4738119479 p4738119629 (by decide +kernel))
private theorem p16803793 : Nat.Prime 16803793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (61, 1), (1913, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1913 .nil)))) (by decide +kernel)
private theorem p4738669627 : Nat.Prime 4738669627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (16803793, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p16803793 .nil)))) (by decide +kernel)
private theorem p85363 : Nat.Prime 85363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p347 .nil)))) (by decide +kernel)
private theorem p4738670857 : Nat.Prime 4738670857 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 3), (257, 1), (85363, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p85363 .nil)))) (by decide +kernel)
private theorem row17208 : Covered 17208 17209 :=
  one (certified_pair (j:=17208) (d:=615) p4738669627 p4738670857 (by decide +kernel))
private theorem p4739220851 : Nat.Prime 4739220851 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (37, 1), (28151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p37 (.cons p28151 .nil)))))) (by decide +kernel)
private theorem p3511 : Nat.Prime 3511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p35111 : Nat.Prime 35111 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (3511, 1)]) (.cons p2 (.cons p5 (.cons p3511 .nil))) (by decide +kernel)
private theorem p70223 : Nat.Prime 70223 :=
  certified_prime (a:=5) (f:=[(2, 1), (35111, 1)]) (.cons p2 (.cons p35111 .nil)) (by decide +kernel)
private theorem p421339 : Nat.Prime 421339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (70223, 1)]) (.cons p2 (.cons p3 (.cons p70223 .nil))) (by decide +kernel)
private theorem p4739221073 : Nat.Prime 4739221073 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (37, 1), (421339, 1)]) (.cons p2 (.cons p19 (.cons p37 (.cons p421339 .nil)))) (by decide +kernel)
private theorem row17209 : Covered 17209 17210 :=
  one (certified_pair (j:=17209) (d:=111) p4739220851 p4739221073 (by decide +kernel))
private theorem p1621 : Nat.Prime 1621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p48733 : Nat.Prime 48733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p131 .nil)))) (by decide +kernel)
private theorem p473977159 : Nat.Prime 473977159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1621, 1), (48733, 1)]) (.cons p2 (.cons p3 (.cons p1621 (.cons p48733 .nil)))) (by decide +kernel)
private theorem p4739771591 : Nat.Prime 4739771591 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (473977159, 1)]) (.cons p2 (.cons p5 (.cons p473977159 .nil))) (by decide +kernel)
private theorem p405247 : Nat.Prime 405247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (29, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p137 .nil))))) (by decide +kernel)
private theorem p1620989 : Nat.Prime 1620989 :=
  certified_prime (a:=2) (f:=[(2, 2), (405247, 1)]) (.cons p2 (.cons p405247 .nil)) (by decide +kernel)
private theorem p4739771837 : Nat.Prime 4739771837 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (17, 1), (43, 1), (1620989, 1)]) (.cons p2 (.cons p17 (.cons p43 (.cons p1620989 .nil)))) (by decide +kernel)
private theorem row17210 : Covered 17210 17211 :=
  one (certified_pair (j:=17210) (d:=123) p4739771591 p4739771837 (by decide +kernel))
private theorem p2393 : Nat.Prime 2393 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p41269 : Nat.Prime 41269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p181 .nil)))) (by decide +kernel)
private theorem p4740322417 : Nat.Prime 4740322417 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (2393, 1), (41269, 1)]) (.cons p2 (.cons p3 (.cons p2393 (.cons p41269 .nil)))) (by decide +kernel)
private theorem p41581777 : Nat.Prime 41581777 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (151, 1), (5737, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p5737 .nil)))) (by decide +kernel)
private theorem p4740322579 : Nat.Prime 4740322579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (41581777, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p41581777 .nil)))) (by decide +kernel)
private theorem row17211 : Covered 17211 17212 :=
  one (certified_pair (j:=17211) (d:=81) p4740322417 p4740322579 (by decide +kernel))
private theorem p296304553 : Nat.Prime 296304553 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (67, 1), (239, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p239 (.cons p257 .nil))))) (by decide +kernel)
private theorem p4740872849 : Nat.Prime 4740872849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (296304553, 1)]) (.cons p2 (.cons p296304553 .nil)) (by decide +kernel)
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2904947 : Nat.Prime 2904947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (5741, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p5741 .nil)))) (by decide +kernel)
private theorem p17429683 : Nat.Prime 17429683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2904947, 1)]) (.cons p2 (.cons p3 (.cons p2904947 .nil))) (by decide +kernel)
private theorem p2370436889 : Nat.Prime 2370436889 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (17429683, 1)]) (.cons p2 (.cons p17 (.cons p17429683 .nil))) (by decide +kernel)
private theorem p4740873779 : Nat.Prime 4740873779 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2370436889, 1)]) (.cons p2 (.cons p2370436889 .nil)) (by decide +kernel)
private theorem row17212 : Covered 17212 17213 :=
  one (certified_pair (j:=17212) (d:=465) p4740872849 p4740873779 (by decide +kernel))
private theorem p25768609 : Nat.Prime 25768609 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (181, 1), (1483, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p1483 .nil)))) (by decide +kernel)
private theorem p4741424057 : Nat.Prime 4741424057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (23, 1), (25768609, 1)]) (.cons p2 (.cons p23 (.cons p25768609 .nil))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2530109 : Nat.Prime 2530109 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (109, 1), (829, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p829 .nil)))) (by decide +kernel)
private theorem p4741424267 : Nat.Prime 4741424267 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (937, 1), (2530109, 1)]) (.cons p2 (.cons p937 (.cons p2530109 .nil))) (by decide +kernel)
private theorem row17213 : Covered 17213 17214 :=
  one (certified_pair (j:=17213) (d:=105) p4741424057 p4741424267 (by decide +kernel))
private theorem p2993671 : Nat.Prime 2993671 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (29, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p31 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p395164573 : Nat.Prime 395164573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (2993671, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2993671 .nil)))) (by decide +kernel)
private theorem p4741974877 : Nat.Prime 4741974877 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (395164573, 1)]) (.cons p2 (.cons p3 (.cons p395164573 .nil))) (by decide +kernel)
private theorem p11731 : Nat.Prime 11731 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p4741975207 : Nat.Prime 4741975207 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 2), (17, 1), (1321, 1), (11731, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p1321 (.cons p11731 .nil))))) (by decide +kernel)
private theorem row17214 : Covered 17214 17215 :=
  one (certified_pair (j:=17214) (d:=165) p4741974877 p4741975207 (by decide +kernel))
private theorem p4742523941 : Nat.Prime 4742523941 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (233, 1), (13217, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p233 (.cons p13217 .nil)))))) (by decide +kernel)
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p10133 : Nat.Prime 10133 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (149, 1)]) (.cons p2 (.cons p17 (.cons p149 .nil))) (by decide +kernel)
private theorem p19597223 : Nat.Prime 19597223 :=
  certified_prime (a:=5) (f:=[(2, 1), (967, 1), (10133, 1)]) (.cons p2 (.cons p967 (.cons p10133 .nil))) (by decide +kernel)
private theorem p4742527967 : Nat.Prime 4742527967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 2), (19597223, 1)]) (.cons p2 (.cons p11 (.cons p19597223 .nil))) (by decide +kernel)
private theorem row17215 : Covered 17215 17216 :=
  one (certified_pair (j:=17215) (d:=2013) p4742523941 p4742527967 (by decide +kernel))
private theorem p29581 : Nat.Prime 29581 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 .nil))))) (by decide +kernel)
private theorem p4743076703 : Nat.Prime 4743076703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (881, 1), (29581, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p881 (.cons p29581 .nil))))) (by decide +kernel)
private theorem p68171 : Nat.Prime 68171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (401, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p401 .nil)))) (by decide +kernel)
private theorem p409027 : Nat.Prime 409027 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (68171, 1)]) (.cons p2 (.cons p3 (.cons p68171 .nil))) (by decide +kernel)
private theorem p4743077093 : Nat.Prime 4743077093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (223, 1), (409027, 1)]) (.cons p2 (.cons p13 (.cons p223 (.cons p409027 .nil)))) (by decide +kernel)
private theorem row17216 : Covered 17216 17217 :=
  one (certified_pair (j:=17216) (d:=195) p4743076703 p4743077093 (by decide +kernel))
private theorem p39199 : Nat.Prime 39199 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (47, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p139 .nil)))) (by decide +kernel)
private theorem p4743627787 : Nat.Prime 4743627787 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 6), (83, 1), (39199, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p39199 .nil)))) (by decide +kernel)
private theorem p4231 : Nat.Prime 4231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 .nil)))) (by decide +kernel)
private theorem p9343 : Nat.Prime 9343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p4743627961 : Nat.Prime 4743627961 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (4231, 1), (9343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4231 (.cons p9343 .nil))))) (by decide +kernel)
private theorem row17217 : Covered 17217 17218 :=
  one (certified_pair (j:=17217) (d:=87) p4743627787 p4743627961 (by decide +kernel))
private theorem p2699 : Nat.Prime 2699 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (71, 1)]) (.cons p2 (.cons p19 (.cons p71 .nil))) (by decide +kernel)
private theorem p5399 : Nat.Prime 5399 :=
  certified_prime (a:=7) (f:=[(2, 1), (2699, 1)]) (.cons p2 (.cons p2699 .nil)) (by decide +kernel)
private theorem p10799 : Nat.Prime 10799 :=
  certified_prime (a:=19) (f:=[(2, 1), (5399, 1)]) (.cons p2 (.cons p5399 .nil)) (by decide +kernel)
private theorem p21599 : Nat.Prime 21599 :=
  certified_prime (a:=7) (f:=[(2, 1), (10799, 1)]) (.cons p2 (.cons p10799 .nil)) (by decide +kernel)
private theorem p4147009 : Nat.Prime 4147009 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (21599, 1)]) (.cons p2 (.cons p3 (.cons p21599 .nil))) (by decide +kernel)
private theorem p4744178297 : Nat.Prime 4744178297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (4147009, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p4147009 .nil)))) (by decide +kernel)
private theorem p59243 : Nat.Prime 59243 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1559, 1)]) (.cons p2 (.cons p19 (.cons p1559 .nil))) (by decide +kernel)
private theorem p182468441 : Nat.Prime 182468441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (11, 1), (59243, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p59243 .nil))))) (by decide +kernel)
private theorem p4744179467 : Nat.Prime 4744179467 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (182468441, 1)]) (.cons p2 (.cons p13 (.cons p182468441 .nil))) (by decide +kernel)
private theorem row17218 : Covered 17218 17219 :=
  one (certified_pair (j:=17218) (d:=585) p4744178297 p4744179467 (by decide +kernel))
private theorem p5407 : Nat.Prime 5407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4744729013 : Nat.Prime 4744729013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (431, 1), (509, 1), (5407, 1)]) (.cons p2 (.cons p431 (.cons p509 (.cons p5407 .nil)))) (by decide +kernel)
private theorem p111667 : Nat.Prime 111667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p503 .nil)))) (by decide +kernel)
private theorem p4744730831 : Nat.Prime 4744730831 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (607, 1), (111667, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p607 (.cons p111667 .nil))))) (by decide +kernel)
private theorem row17219 : Covered 17219 17220 :=
  one (certified_pair (j:=17219) (d:=909) p4744729013 p4744730831 (by decide +kernel))
private theorem p4745280361 : Nat.Prime 4745280361 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (67, 1), (79, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p67 (.cons p79 (.cons p241 .nil))))))) (by decide +kernel)
private theorem p3361 : Nat.Prime 3361 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p19609 : Nat.Prime 19609 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p78437 : Nat.Prime 78437 :=
  certified_prime (a:=2) (f:=[(2, 2), (19609, 1)]) (.cons p2 (.cons p19609 .nil)) (by decide +kernel)
private theorem p4745281627 : Nat.Prime 4745281627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (3361, 1), (78437, 1)]) (.cons p2 (.cons p3 (.cons p3361 (.cons p78437 .nil)))) (by decide +kernel)
private theorem row17220 : Covered 17220 17221 :=
  one (certified_pair (j:=17220) (d:=633) p4745280361 p4745281627 (by decide +kernel))
private theorem p5596499 : Nat.Prime 5596499 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (89, 1), (1367, 1)]) (.cons p2 (.cons p23 (.cons p89 (.cons p1367 .nil)))) (by decide +kernel)
private theorem p11192999 : Nat.Prime 11192999 :=
  certified_prime (a:=11) (f:=[(2, 1), (5596499, 1)]) (.cons p2 (.cons p5596499 .nil)) (by decide +kernel)
private theorem p2372915789 : Nat.Prime 2372915789 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (11192999, 1)]) (.cons p2 (.cons p53 (.cons p11192999 .nil))) (by decide +kernel)
private theorem p4745831579 : Nat.Prime 4745831579 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2372915789, 1)]) (.cons p2 (.cons p2372915789 .nil)) (by decide +kernel)
private theorem p12671 : Nat.Prime 12671 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p25343 : Nat.Prime 25343 :=
  certified_prime (a:=5) (f:=[(2, 1), (12671, 1)]) (.cons p2 (.cons p12671 .nil)) (by decide +kernel)
private theorem p4460369 : Nat.Prime 4460369 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (25343, 1)]) (.cons p2 (.cons p11 (.cons p25343 .nil))) (by decide +kernel)
private theorem p4745832617 : Nat.Prime 4745832617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (19, 1), (4460369, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p4460369 .nil)))) (by decide +kernel)
private theorem row17221 : Covered 17221 17222 :=
  one (certified_pair (j:=17221) (d:=519) p4745831579 p4745832617 (by decide +kernel))
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p156131 : Nat.Prime 156131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p94927649 : Nat.Prime 94927649 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (156131, 1)]) (.cons p2 (.cons p19 (.cons p156131 .nil))) (by decide +kernel)
private theorem p4746382451 : Nat.Prime 4746382451 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (94927649, 1)]) (.cons p2 (.cons p5 (.cons p94927649 .nil))) (by decide +kernel)
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p26968091 : Nat.Prime 26968091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1549, 1), (1741, 1)]) (.cons p2 (.cons p5 (.cons p1549 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p4746384017 : Nat.Prime 4746384017 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (26968091, 1)]) (.cons p2 (.cons p11 (.cons p26968091 .nil))) (by decide +kernel)
private theorem row17222 : Covered 17222 17223 :=
  one (certified_pair (j:=17222) (d:=783) p4746382451 p4746384017 (by decide +kernel))
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p791155727 : Nat.Prime 791155727 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (2281, 1), (2843, 1)]) (.cons p2 (.cons p61 (.cons p2281 (.cons p2843 .nil)))) (by decide +kernel)
private theorem p4746934363 : Nat.Prime 4746934363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (791155727, 1)]) (.cons p2 (.cons p3 (.cons p791155727 .nil))) (by decide +kernel)
private theorem p19477 : Nat.Prime 19477 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p4746934441 : Nat.Prime 4746934441 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (677, 1), (19477, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p677 (.cons p19477 .nil))))) (by decide +kernel)
private theorem row17223 : Covered 17223 17224 :=
  one (certified_pair (j:=17223) (d:=39) p4746934363 p4746934441 (by decide +kernel))
private theorem p4747485191 : Nat.Prime 4747485191 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (109, 1), (683, 1), (911, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p109 (.cons p683 (.cons p911 .nil)))))) (by decide +kernel)
private theorem p4621 : Nat.Prime 4621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p4747486013 : Nat.Prime 4747486013 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (101, 1), (2543, 1), (4621, 1)]) (.cons p2 (.cons p101 (.cons p2543 (.cons p4621 .nil)))) (by decide +kernel)
private theorem row17224 : Covered 17224 17225 :=
  one (certified_pair (j:=17224) (d:=411) p4747485191 p4747486013 (by decide +kernel))
private theorem p30829 : Nat.Prime 30829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p367 .nil)))) (by decide +kernel)
private theorem p4748035949 : Nat.Prime 4748035949 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (139, 1), (277, 1), (30829, 1)]) (.cons p2 (.cons p139 (.cons p277 (.cons p30829 .nil)))) (by decide +kernel)
private theorem p5827 : Nat.Prime 5827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (971, 1)]) (.cons p2 (.cons p3 (.cons p971 .nil))) (by decide +kernel)
private theorem p4748037719 : Nat.Prime 4748037719 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (19, 1), (41, 1), (523, 1), (5827, 1)]) (.cons p2 (.cons p19 (.cons p41 (.cons p523 (.cons p5827 .nil))))) (by decide +kernel)
private theorem row17225 : Covered 17225 17226 :=
  one (certified_pair (j:=17225) (d:=885) p4748035949 p4748037719 (by decide +kernel))
private theorem p29531 : Nat.Prime 29531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2953, 1)]) (.cons p2 (.cons p5 (.cons p2953 .nil))) (by decide +kernel)
private theorem p1476551 : Nat.Prime 1476551 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (29531, 1)]) (.cons p2 (.cons p5 (.cons p29531 .nil))) (by decide +kernel)
private theorem p4748588017 : Nat.Prime 4748588017 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (67, 1), (1476551, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p1476551 .nil)))) (by decide +kernel)
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p4748588179 : Nat.Prime 4748588179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (251, 1), (1237, 1), (2549, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p1237 (.cons p2549 .nil))))) (by decide +kernel)
private theorem row17226 : Covered 17226 17227 :=
  one (certified_pair (j:=17226) (d:=81) p4748588017 p4748588179 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p4749139121 : Nat.Prime 4749139121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (1777, 1), (3037, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1777 (.cons p3037 .nil))))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p613267 : Nat.Prime 613267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (2377, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p296821229 : Nat.Prime 296821229 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (613267, 1)]) (.cons p2 (.cons p11 (.cons p613267 .nil))) (by decide +kernel)
private theorem p2374569833 : Nat.Prime 2374569833 :=
  certified_prime (a:=3) (f:=[(2, 3), (296821229, 1)]) (.cons p2 (.cons p296821229 .nil)) (by decide +kernel)
private theorem p4749139667 : Nat.Prime 4749139667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2374569833, 1)]) (.cons p2 (.cons p2374569833 .nil)) (by decide +kernel)
private theorem row17227 : Covered 17227 17228 :=
  one (certified_pair (j:=17227) (d:=273) p4749139121 p4749139667 (by decide +kernel))
private theorem p118742251 : Nat.Prime 118742251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (11, 1), (37, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p389 .nil)))))) (by decide +kernel)
private theorem p4749690041 : Nat.Prime 4749690041 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (118742251, 1)]) (.cons p2 (.cons p5 (.cons p118742251 .nil))) (by decide +kernel)
private theorem p1760449 : Nat.Prime 1760449 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (53, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p173 .nil)))) (by decide +kernel)
private theorem p4749691403 : Nat.Prime 4749691403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (19, 1), (71, 1), (1760449, 1)]) (.cons p2 (.cons p19 (.cons p71 (.cons p1760449 .nil)))) (by decide +kernel)
private theorem row17228 : Covered 17228 17229 :=
  one (certified_pair (j:=17228) (d:=681) p4749690041 p4749691403 (by decide +kernel))
private theorem p7541 : Nat.Prime 7541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p104987 : Nat.Prime 104987 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (7499, 1)]) (.cons p2 (.cons p7 (.cons p7499 .nil))) (by decide +kernel)
private theorem p4750241803 : Nat.Prime 4750241803 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7541, 1), (104987, 1)]) (.cons p2 (.cons p3 (.cons p7541 (.cons p104987 .nil)))) (by decide +kernel)
private theorem p7879 : Nat.Prime 7879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p101 .nil)))) (by decide +kernel)
private theorem p31517 : Nat.Prime 31517 :=
  certified_prime (a:=2) (f:=[(2, 2), (7879, 1)]) (.cons p2 (.cons p7879 .nil)) (by decide +kernel)
private theorem p39585353 : Nat.Prime 39585353 :=
  certified_prime (a:=3) (f:=[(2, 3), (157, 1), (31517, 1)]) (.cons p2 (.cons p157 (.cons p31517 .nil))) (by decide +kernel)
private theorem p4750242361 : Nat.Prime 4750242361 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (39585353, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p39585353 .nil)))) (by decide +kernel)
private theorem row17229 : Covered 17229 17230 :=
  one (certified_pair (j:=17229) (d:=279) p4750241803 p4750242361 (by decide +kernel))
private theorem p123001 : Nat.Prime 123001 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 3), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1968017 : Nat.Prime 1968017 :=
  certified_prime (a:=3) (f:=[(2, 4), (123001, 1)]) (.cons p2 (.cons p123001 .nil)) (by decide +kernel)
private theorem p4750793039 : Nat.Prime 4750793039 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (17, 1), (71, 1), (1968017, 1)]) (.cons p2 (.cons p17 (.cons p71 (.cons p1968017 .nil)))) (by decide +kernel)
private theorem p919 : Nat.Prime 919 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p31247 : Nat.Prime 31247 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (919, 1)]) (.cons p2 (.cons p17 (.cons p919 .nil))) (by decide +kernel)
private theorem p169671211 : Nat.Prime 169671211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (181, 1), (31247, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 (.cons p31247 .nil))))) (by decide +kernel)
private theorem p4750793909 : Nat.Prime 4750793909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (169671211, 1)]) (.cons p2 (.cons p7 (.cons p169671211 .nil))) (by decide +kernel)
private theorem row17230 : Covered 17230 17231 :=
  one (certified_pair (j:=17230) (d:=435) p4750793039 p4750793909 (by decide +kernel))
private theorem p113381 : Nat.Prime 113381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (5669, 1)]) (.cons p2 (.cons p5 (.cons p5669 .nil))) (by decide +kernel)
private theorem p4751344187 : Nat.Prime 4751344187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (911, 1), (113381, 1)]) (.cons p2 (.cons p23 (.cons p911 (.cons p113381 .nil)))) (by decide +kernel)
private theorem p2969591 : Nat.Prime 2969591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (13, 1), (53, 1), (431, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 (.cons p431 .nil))))) (by decide +kernel)
private theorem p593918201 : Nat.Prime 593918201 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (2969591, 1)]) (.cons p2 (.cons p5 (.cons p2969591 .nil))) (by decide +kernel)
private theorem p4751345609 : Nat.Prime 4751345609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (593918201, 1)]) (.cons p2 (.cons p593918201 .nil)) (by decide +kernel)
private theorem row17231 : Covered 17231 17232 :=
  one (certified_pair (j:=17231) (d:=711) p4751344187 p4751345609 (by decide +kernel))
private theorem p18341 : Nat.Prime 18341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p4751896327 : Nat.Prime 4751896327 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (1489, 1), (18341, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1489 (.cons p18341 .nil))))) (by decide +kernel)
private theorem p33179 : Nat.Prime 33179 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (313, 1)]) (.cons p2 (.cons p53 (.cons p313 .nil))) (by decide +kernel)
private theorem p4751896381 : Nat.Prime 4751896381 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (11, 1), (31, 1), (33179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p31 (.cons p33179 .nil))))))) (by decide +kernel)
private theorem row17232 : Covered 17232 17233 :=
  one (certified_pair (j:=17232) (d:=27) p4751896327 p4751896381 (by decide +kernel))
private theorem p4752447701 : Nat.Prime 4752447701 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (5, 2), (7, 1), (11, 1), (13, 1), (197, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p197 (.cons p241 .nil))))))) (by decide +kernel)
private theorem p789181 : Nat.Prime 789181 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1879 .nil))))) (by decide +kernel)
private theorem p4752447983 : Nat.Prime 4752447983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3011, 1), (789181, 1)]) (.cons p2 (.cons p3011 (.cons p789181 .nil))) (by decide +kernel)
private theorem row17233 : Covered 17233 17234 :=
  one (certified_pair (j:=17233) (d:=141) p4752447701 p4752447983 (by decide +kernel))
private theorem p197269 : Nat.Prime 197269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p967 .nil)))) (by decide +kernel)
private theorem p4752999287 : Nat.Prime 4752999287 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (1721, 1), (197269, 1)]) (.cons p2 (.cons p7 (.cons p1721 (.cons p197269 .nil)))) (by decide +kernel)
private theorem p1177651 : Nat.Prime 1177651 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 2), (5, 2), (2617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2617 .nil)))) (by decide +kernel)
private theorem p4752999437 : Nat.Prime 4752999437 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1009, 1), (1177651, 1)]) (.cons p2 (.cons p1009 (.cons p1177651 .nil))) (by decide +kernel)
private theorem row17234 : Covered 17234 17235 :=
  one (certified_pair (j:=17234) (d:=75) p4752999287 p4752999437 (by decide +kernel))
private theorem p20314319 : Nat.Prime 20314319 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (199, 1), (1187, 1)]) (.cons p2 (.cons p43 (.cons p199 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p4753550647 : Nat.Prime 4753550647 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (20314319, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p20314319 .nil)))) (by decide +kernel)
private theorem p4753551181 : Nat.Prime 4753551181 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (569, 1), (19891, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p569 (.cons p19891 .nil)))))) (by decide +kernel)
private theorem row17235 : Covered 17235 17236 :=
  one (certified_pair (j:=17235) (d:=267) p4753550647 p4753551181 (by decide +kernel))
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p194267 : Nat.Prime 194267 :=
  certified_prime (a:=2) (f:=[(2, 1), (137, 1), (709, 1)]) (.cons p2 (.cons p137 (.cons p709 .nil))) (by decide +kernel)
private theorem p125107949 : Nat.Prime 125107949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (194267, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p194267 .nil)))) (by decide +kernel)
private theorem p4754102063 : Nat.Prime 4754102063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (125107949, 1)]) (.cons p2 (.cons p19 (.cons p125107949 .nil))) (by decide +kernel)
private theorem p26209 : Nat.Prime 26209 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1188525733 : Nat.Prime 1188525733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (3779, 1), (26209, 1)]) (.cons p2 (.cons p3 (.cons p3779 (.cons p26209 .nil)))) (by decide +kernel)
private theorem p4754102933 : Nat.Prime 4754102933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1188525733, 1)]) (.cons p2 (.cons p1188525733 .nil)) (by decide +kernel)
private theorem row17236 : Covered 17236 17237 :=
  one (certified_pair (j:=17236) (d:=435) p4754102063 p4754102933 (by decide +kernel))
private theorem p133109 : Nat.Prime 133109 :=
  certified_prime (a:=2) (f:=[(2, 2), (107, 1), (311, 1)]) (.cons p2 (.cons p107 (.cons p311 .nil))) (by decide +kernel)
private theorem p4754653481 : Nat.Prime 4754653481 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (47, 1), (133109, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p133109 .nil))))) (by decide +kernel)
private theorem p3968827 : Nat.Prime 3968827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (269, 1), (2459, 1)]) (.cons p2 (.cons p3 (.cons p269 (.cons p2459 .nil)))) (by decide +kernel)
private theorem p4754654747 : Nat.Prime 4754654747 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (599, 1), (3968827, 1)]) (.cons p2 (.cons p599 (.cons p3968827 .nil))) (by decide +kernel)
private theorem row17237 : Covered 17237 17238 :=
  one (certified_pair (j:=17237) (d:=633) p4754653481 p4754654747 (by decide +kernel))
private theorem p70229 : Nat.Prime 70229 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1), (181, 1)]) (.cons p2 (.cons p97 (.cons p181 .nil))) (by decide +kernel)
private theorem p4755205591 : Nat.Prime 4755205591 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (61, 1), (70229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p61 (.cons p70229 .nil)))))) (by decide +kernel)
private theorem p101347 : Nat.Prime 101347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p127 .nil))))) (by decide +kernel)
private theorem p1013471 : Nat.Prime 1013471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (101347, 1)]) (.cons p2 (.cons p5 (.cons p101347 .nil))) (by decide +kernel)
private theorem p4755205933 : Nat.Prime 4755205933 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (23, 1), (1013471, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p1013471 .nil))))) (by decide +kernel)
private theorem row17238 : Covered 17238 17239 :=
  one (certified_pair (j:=17238) (d:=171) p4755205591 p4755205933 (by decide +kernel))
private theorem p7411 : Nat.Prime 7411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p9437 : Nat.Prime 9437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p7 (.cons p337 .nil))) (by decide +kernel)
private theorem p4755757277 : Nat.Prime 4755757277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (7411, 1), (9437, 1)]) (.cons p2 (.cons p17 (.cons p7411 (.cons p9437 .nil)))) (by decide +kernel)
private theorem p23899 : Nat.Prime 23899 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p569 .nil)))) (by decide +kernel)
private theorem p99497 : Nat.Prime 99497 :=
  certified_prime (a:=3) (f:=[(2, 3), (12437, 1)]) (.cons p2 (.cons p12437 .nil)) (by decide +kernel)
private theorem p4755757607 : Nat.Prime 4755757607 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (23899, 1), (99497, 1)]) (.cons p2 (.cons p23899 (.cons p99497 .nil))) (by decide +kernel)
private theorem row17239 : Covered 17239 17240 :=
  one (certified_pair (j:=17239) (d:=165) p4755757277 p4755757607 (by decide +kernel))
private theorem p265271 : Nat.Prime 265271 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (41, 1), (647, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p647 .nil)))) (by decide +kernel)
private theorem p4756309031 : Nat.Prime 4756309031 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (163, 1), (265271, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p163 (.cons p265271 .nil))))) (by decide +kernel)
private theorem p225503 : Nat.Prime 225503 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (823, 1)]) (.cons p2 (.cons p137 (.cons p823 .nil))) (by decide +kernel)
private theorem p4756309277 : Nat.Prime 4756309277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5273, 1), (225503, 1)]) (.cons p2 (.cons p5273 (.cons p225503 .nil))) (by decide +kernel)
private theorem row17240 : Covered 17240 17241 :=
  one (certified_pair (j:=17240) (d:=123) p4756309031 p4756309277 (by decide +kernel))
private theorem p66701 : Nat.Prime 66701 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (23, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p400207 : Nat.Prime 400207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (66701, 1)]) (.cons p2 (.cons p3 (.cons p66701 .nil))) (by decide +kernel)
private theorem p4756860403 : Nat.Prime 4756860403 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (283, 1), (400207, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 (.cons p400207 .nil))))) (by decide +kernel)
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p4756861393 : Nat.Prime 4756861393 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (17, 2), (137, 1), (2503, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p137 (.cons p2503 .nil))))) (by decide +kernel)
private theorem row17241 : Covered 17241 17242 :=
  one (certified_pair (j:=17241) (d:=495) p4756860403 p4756861393 (by decide +kernel))
private theorem p4757412419 : Nat.Prime 4757412419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 2), (37, 1), (487, 1), (1091, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p487 (.cons p1091 .nil))))) (by decide +kernel)
private theorem p19603 : Nat.Prime 19603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p74334577 : Nat.Prime 74334577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1), (19603, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p19603 .nil)))) (by decide +kernel)
private theorem p4757412929 : Nat.Prime 4757412929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (74334577, 1)]) (.cons p2 (.cons p74334577 .nil)) (by decide +kernel)
private theorem row17242 : Covered 17242 17243 :=
  one (certified_pair (j:=17242) (d:=255) p4757412419 p4757412929 (by decide +kernel))
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p3089587 : Nat.Prime 3089587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (409, 1), (1259, 1)]) (.cons p2 (.cons p3 (.cons p409 (.cons p1259 .nil)))) (by decide +kernel)
private theorem p4757963981 : Nat.Prime 4757963981 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (11, 1), (3089587, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p3089587 .nil))))) (by decide +kernel)
private theorem p46957 : Nat.Prime 46957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p43 .nil))))) (by decide +kernel)
private theorem p4757964983 : Nat.Prime 4757964983 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (1747, 1), (46957, 1)]) (.cons p2 (.cons p29 (.cons p1747 (.cons p46957 .nil)))) (by decide +kernel)
private theorem row17243 : Covered 17243 17244 :=
  one (certified_pair (j:=17243) (d:=501) p4757963981 p4757964983 (by decide +kernel))
private theorem p4758516241 : Nat.Prime 4758516241 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (751, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p751 (.cons p1553 .nil)))))) (by decide +kernel)
private theorem p793086067 : Nat.Prime 793086067 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (43, 1), (257, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p257 (.cons p443 .nil))))) (by decide +kernel)
private theorem p4758516403 : Nat.Prime 4758516403 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (793086067, 1)]) (.cons p2 (.cons p3 (.cons p793086067 .nil))) (by decide +kernel)
private theorem row17244 : Covered 17244 17245 :=
  one (certified_pair (j:=17244) (d:=81) p4758516241 p4758516403 (by decide +kernel))
private theorem p959489 : Nat.Prime 959489 :=
  certified_prime (a:=3) (f:=[(2, 10), (937, 1)]) (.cons p2 (.cons p937 .nil)) (by decide +kernel)
private theorem p1918979 : Nat.Prime 1918979 :=
  certified_prime (a:=2) (f:=[(2, 1), (959489, 1)]) (.cons p2 (.cons p959489 .nil)) (by decide +kernel)
private theorem p118976699 : Nat.Prime 118976699 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1918979, 1)]) (.cons p2 (.cons p31 (.cons p1918979 .nil))) (by decide +kernel)
private theorem p237953399 : Nat.Prime 237953399 :=
  certified_prime (a:=13) (f:=[(2, 1), (118976699, 1)]) (.cons p2 (.cons p118976699 .nil)) (by decide +kernel)
private theorem p4759067981 : Nat.Prime 4759067981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (237953399, 1)]) (.cons p2 (.cons p5 (.cons p237953399 .nil))) (by decide +kernel)
private theorem p1388293 : Nat.Prime 1388293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (6089, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p6089 .nil)))) (by decide +kernel)
private theorem p2379534203 : Nat.Prime 2379534203 :=
  certified_prime (a:=2) (f:=[(2, 1), (857, 1), (1388293, 1)]) (.cons p2 (.cons p857 (.cons p1388293 .nil))) (by decide +kernel)
private theorem p4759068407 : Nat.Prime 4759068407 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2379534203, 1)]) (.cons p2 (.cons p2379534203 .nil)) (by decide +kernel)
private theorem row17245 : Covered 17245 17246 :=
  one (certified_pair (j:=17245) (d:=213) p4759067981 p4759068407 (by decide +kernel))
private theorem p950783 : Nat.Prime 950783 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1), (601, 1)]) (.cons p2 (.cons p7 (.cons p113 (.cons p601 .nil)))) (by decide +kernel)
private theorem p4759619699 : Nat.Prime 4759619699 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2503, 1), (950783, 1)]) (.cons p2 (.cons p2503 (.cons p950783 .nil))) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p297476281 : Nat.Prime 297476281 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 3), (5, 1), (53, 1), (5197, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p5197 .nil))))) (by decide +kernel)
private theorem p4759620497 : Nat.Prime 4759620497 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (297476281, 1)]) (.cons p2 (.cons p297476281 .nil)) (by decide +kernel)
private theorem row17246 : Covered 17246 17247 :=
  one (certified_pair (j:=17246) (d:=399) p4759619699 p4759620497 (by decide +kernel))
private theorem p396680989 : Nat.Prime 396680989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (691, 1), (4349, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p691 (.cons p4349 .nil))))) (by decide +kernel)
private theorem p4760171869 : Nat.Prime 4760171869 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (396680989, 1)]) (.cons p2 (.cons p3 (.cons p396680989 .nil))) (by decide +kernel)
private theorem p9794593 : Nat.Prime 9794593 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (71, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p479 .nil)))) (by decide +kernel)
private theorem p4760172199 : Nat.Prime 4760172199 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 5), (9794593, 1)]) (.cons p2 (.cons p3 (.cons p9794593 .nil))) (by decide +kernel)
private theorem row17247 : Covered 17247 17248 :=
  one (certified_pair (j:=17247) (d:=165) p4760171869 p4760172199 (by decide +kernel))
private theorem p108198269 : Nat.Prime 108198269 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (211, 1), (7541, 1)]) (.cons p2 (.cons p17 (.cons p211 (.cons p7541 .nil)))) (by decide +kernel)
private theorem p4760723837 : Nat.Prime 4760723837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (108198269, 1)]) (.cons p2 (.cons p11 (.cons p108198269 .nil))) (by decide +kernel)
private theorem p4457 : Nat.Prime 4457 :=
  certified_prime (a:=3) (f:=[(2, 3), (557, 1)]) (.cons p2 (.cons p557 .nil)) (by decide +kernel)
private theorem p748777 : Nat.Prime 748777 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (4457, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4457 .nil)))) (by decide +kernel)
private theorem p4760724167 : Nat.Prime 4760724167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (11, 1), (17, 2), (748777, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p748777 .nil)))) (by decide +kernel)
private theorem row17248 : Covered 17248 17249 :=
  one (certified_pair (j:=17248) (d:=165) p4760723837 p4760724167 (by decide +kernel))
private theorem p157951 : Nat.Prime 157951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p7581649 : Nat.Prime 7581649 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (157951, 1)]) (.cons p2 (.cons p3 (.cons p157951 .nil))) (by decide +kernel)
private theorem p4761275573 : Nat.Prime 4761275573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (157, 1), (7581649, 1)]) (.cons p2 (.cons p157 (.cons p7581649 .nil))) (by decide +kernel)
private theorem p75289 : Nat.Prime 75289 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (3137, 1)]) (.cons p2 (.cons p3 (.cons p3137 .nil))) (by decide +kernel)
private theorem p79354607 : Nat.Prime 79354607 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (31, 1), (75289, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p75289 .nil)))) (by decide +kernel)
private theorem p476127643 : Nat.Prime 476127643 :=
  certified_prime (a:=14) (f:=[(2, 1), (3, 1), (79354607, 1)]) (.cons p2 (.cons p3 (.cons p79354607 .nil))) (by decide +kernel)
private theorem p4761276431 : Nat.Prime 4761276431 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (476127643, 1)]) (.cons p2 (.cons p5 (.cons p476127643 .nil))) (by decide +kernel)
private theorem row17249 : Covered 17249 17250 :=
  one (certified_pair (j:=17249) (d:=429) p4761275573 p4761276431 (by decide +kernel))
private theorem p11467 : Nat.Prime 11467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p114671 : Nat.Prime 114671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (11467, 1)]) (.cons p2 (.cons p5 (.cons p11467 .nil))) (by decide +kernel)
private theorem p4761827947 : Nat.Prime 4761827947 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (769, 1), (114671, 1)]) (.cons p2 (.cons p3 (.cons p769 (.cons p114671 .nil)))) (by decide +kernel)
private theorem p4761828121 : Nat.Prime 4761828121 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (1429, 1), (3967, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1429 (.cons p3967 .nil)))))) (by decide +kernel)
private theorem row17250 : Covered 17250 17251 :=
  one (certified_pair (j:=17250) (d:=87) p4761827947 p4761828121 (by decide +kernel))
private theorem p774119 : Nat.Prime 774119 :=
  certified_prime (a:=11) (f:=[(2, 1), (53, 1), (67, 1), (109, 1)]) (.cons p2 (.cons p53 (.cons p67 (.cons p109 .nil)))) (by decide +kernel)
private theorem p4762380089 : Nat.Prime 4762380089 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (769, 1), (774119, 1)]) (.cons p2 (.cons p769 (.cons p774119 .nil))) (by decide +kernel)
private theorem p12703 : Nat.Prime 12703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p73 .nil)))) (by decide +kernel)
private theorem p17041 : Nat.Prime 17041 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4762380107 : Nat.Prime 4762380107 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (12703, 1), (17041, 1)]) (.cons p2 (.cons p11 (.cons p12703 (.cons p17041 .nil)))) (by decide +kernel)
private theorem row17251 : Covered 17251 17252 :=
  one (certified_pair (j:=17251) (d:=9) p4762380089 p4762380107 (by decide +kernel))
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p120349 : Nat.Prime 120349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (3343, 1)]) (.cons p2 (.cons p3 (.cons p3343 .nil))) (by decide +kernel)
private theorem p1190733007 : Nat.Prime 1190733007 :=
  certified_prime (a:=31) (f:=[(2, 1), (3, 1), (17, 1), (97, 1), (120349, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p97 (.cons p120349 .nil))))) (by decide +kernel)
private theorem p4762932029 : Nat.Prime 4762932029 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1190733007, 1)]) (.cons p2 (.cons p1190733007 .nil)) (by decide +kernel)
private theorem p101141 : Nat.Prime 101141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (389, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p389 .nil)))) (by decide +kernel)
private theorem p12339203 : Nat.Prime 12339203 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (101141, 1)]) (.cons p2 (.cons p61 (.cons p101141 .nil))) (by decide +kernel)
private theorem p4762932359 : Nat.Prime 4762932359 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (193, 1), (12339203, 1)]) (.cons p2 (.cons p193 (.cons p12339203 .nil))) (by decide +kernel)
private theorem row17252 : Covered 17252 17253 :=
  one (certified_pair (j:=17252) (d:=165) p4762932029 p4762932359 (by decide +kernel))
private theorem p96419 : Nat.Prime 96419 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (71, 1), (97, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p97 .nil)))) (by decide +kernel)
private theorem p4763484277 : Nat.Prime 4763484277 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (23, 1), (179, 1), (96419, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p179 (.cons p96419 .nil))))) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p10733 : Nat.Prime 10733 :=
  certified_prime (a:=2) (f:=[(2, 2), (2683, 1)]) (.cons p2 (.cons p2683 .nil)) (by decide +kernel)
private theorem p21467 : Nat.Prime 21467 :=
  certified_prime (a:=2) (f:=[(2, 1), (10733, 1)]) (.cons p2 (.cons p10733 .nil)) (by decide +kernel)
private theorem p4763484367 : Nat.Prime 4763484367 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (1193, 1), (21467, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p1193 (.cons p21467 .nil))))) (by decide +kernel)
private theorem row17253 : Covered 17253 17254 :=
  one (certified_pair (j:=17253) (d:=45) p4763484277 p4763484367 (by decide +kernel))
private theorem p26863 : Nat.Prime 26863 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 .nil)))) (by decide +kernel)
private theorem p107453 : Nat.Prime 107453 :=
  certified_prime (a:=2) (f:=[(2, 2), (26863, 1)]) (.cons p2 (.cons p26863 .nil)) (by decide +kernel)
private theorem p35029679 : Nat.Prime 35029679 :=
  certified_prime (a:=11) (f:=[(2, 1), (163, 1), (107453, 1)]) (.cons p2 (.cons p163 (.cons p107453 .nil))) (by decide +kernel)
private theorem p70059359 : Nat.Prime 70059359 :=
  certified_prime (a:=13) (f:=[(2, 1), (35029679, 1)]) (.cons p2 (.cons p35029679 .nil)) (by decide +kernel)
private theorem p4764036413 : Nat.Prime 4764036413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (17, 1), (70059359, 1)]) (.cons p2 (.cons p17 (.cons p70059359 .nil))) (by decide +kernel)
private theorem p1047041 : Nat.Prime 1047041 :=
  certified_prime (a:=3) (f:=[(2, 9), (5, 1), (409, 1)]) (.cons p2 (.cons p5 (.cons p409 .nil))) (by decide +kernel)
private theorem p4764036551 : Nat.Prime 4764036551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (13, 1), (1047041, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p1047041 .nil))))) (by decide +kernel)
private theorem row17254 : Covered 17254 17255 :=
  one (certified_pair (j:=17254) (d:=69) p4764036413 p4764036551 (by decide +kernel))
private theorem p28026989 : Nat.Prime 28026989 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (79, 1), (733, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p733 .nil)))) (by decide +kernel)
private theorem p4764588131 : Nat.Prime 4764588131 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (28026989, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p28026989 .nil)))) (by decide +kernel)
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7753 : Nat.Prime 7753 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p31013 : Nat.Prime 31013 :=
  certified_prime (a:=2) (f:=[(2, 2), (7753, 1)]) (.cons p2 (.cons p7753 .nil)) (by decide +kernel)
private theorem p4764589217 : Nat.Prime 4764589217 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (4801, 1), (31013, 1)]) (.cons p2 (.cons p4801 (.cons p31013 .nil))) (by decide +kernel)
private theorem row17255 : Covered 17255 17256 :=
  one (certified_pair (j:=17255) (d:=543) p4764588131 p4764589217 (by decide +kernel))
private theorem p106417 : Nat.Prime 106417 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (739, 1)]) (.cons p2 (.cons p3 (.cons p739 .nil))) (by decide +kernel)
private theorem p4765140427 : Nat.Prime 4765140427 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (439, 1), (106417, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p439 (.cons p106417 .nil))))) (by decide +kernel)
private theorem p2545481 : Nat.Prime 2545481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (9091, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p9091 .nil)))) (by decide +kernel)
private theorem p5090963 : Nat.Prime 5090963 :=
  certified_prime (a:=2) (f:=[(2, 1), (2545481, 1)]) (.cons p2 (.cons p2545481 .nil)) (by decide +kernel)
private theorem p4765141369 : Nat.Prime 4765141369 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 2), (13, 1), (5090963, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p5090963 .nil)))) (by decide +kernel)
private theorem row17256 : Covered 17256 17257 :=
  one (certified_pair (j:=17256) (d:=471) p4765140427 p4765141369 (by decide +kernel))
private theorem p54101 : Nat.Prime 54101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (541, 1)]) (.cons p2 (.cons p5 (.cons p541 .nil))) (by decide +kernel)
private theorem p108203 : Nat.Prime 108203 :=
  certified_prime (a:=2) (f:=[(2, 1), (54101, 1)]) (.cons p2 (.cons p54101 .nil)) (by decide +kernel)
private theorem p183295883 : Nat.Prime 183295883 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 2), (108203, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p108203 .nil)))) (by decide +kernel)
private theorem p4765692959 : Nat.Prime 4765692959 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (13, 1), (183295883, 1)]) (.cons p2 (.cons p13 (.cons p183295883 .nil))) (by decide +kernel)
private theorem p1091047 : Nat.Prime 1091047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 1), (61, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p61 (.cons p271 .nil))))) (by decide +kernel)
private theorem p91647949 : Nat.Prime 91647949 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (1091047, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1091047 .nil)))) (by decide +kernel)
private theorem p4765693349 : Nat.Prime 4765693349 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (91647949, 1)]) (.cons p2 (.cons p13 (.cons p91647949 .nil))) (by decide +kernel)
private theorem row17257 : Covered 17257 17258 :=
  one (certified_pair (j:=17257) (d:=195) p4765692959 p4765693349 (by decide +kernel))
private theorem p12959 : Nat.Prime 12959 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (19, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p25919 : Nat.Prime 25919 :=
  certified_prime (a:=11) (f:=[(2, 1), (12959, 1)]) (.cons p2 (.cons p12959 .nil)) (by decide +kernel)
private theorem p4766244911 : Nat.Prime 4766244911 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (71, 1), (25919, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p71 (.cons p25919 .nil)))))) (by decide +kernel)
private theorem p15619 : Nat.Prime 15619 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (19, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 .nil)))) (by decide +kernel)
private theorem p62477 : Nat.Prime 62477 :=
  certified_prime (a:=2) (f:=[(2, 2), (15619, 1)]) (.cons p2 (.cons p15619 .nil)) (by decide +kernel)
private theorem p7997057 : Nat.Prime 7997057 :=
  certified_prime (a:=3) (f:=[(2, 7), (62477, 1)]) (.cons p2 (.cons p62477 .nil)) (by decide +kernel)
private theorem p4766245973 : Nat.Prime 4766245973 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (149, 1), (7997057, 1)]) (.cons p2 (.cons p149 (.cons p7997057 .nil))) (by decide +kernel)
private theorem row17258 : Covered 17258 17259 :=
  one (certified_pair (j:=17258) (d:=531) p4766244911 p4766245973 (by decide +kernel))
private theorem p4766797597 : Nat.Prime 4766797597 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (19, 1), (41, 1), (151, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p41 (.cons p151 (.cons p307 .nil))))))) (by decide +kernel)
private theorem p1416161 : Nat.Prime 1416161 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (53, 1), (167, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p167 .nil)))) (by decide +kernel)
private theorem p4766797927 : Nat.Prime 4766797927 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (17, 1), (1416161, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p1416161 .nil))))) (by decide +kernel)
private theorem row17259 : Covered 17259 17260 :=
  one (certified_pair (j:=17259) (d:=165) p4766797597 p4766797927 (by decide +kernel))
private theorem p476735011 : Nat.Prime 476735011 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (311, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p311 (.cons p1381 .nil)))))) (by decide +kernel)
private theorem p4767350111 : Nat.Prime 4767350111 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 1), (5, 1), (476735011, 1)]) (.cons p2 (.cons p5 (.cons p476735011 .nil))) (by decide +kernel)
private theorem p4767350117 : Nat.Prime 4767350117 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (19, 2), (23, 2), (79, 2)]) (.cons p2 (.cons p19 (.cons p23 (.cons p79 .nil)))) (by decide +kernel)
private theorem row17260 : Covered 17260 17261 :=
  one (certified_pair (j:=17260) (d:=3) p4767350111 p4767350117 (by decide +kernel))
private theorem p141961 : Nat.Prime 141961 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p4767902147 : Nat.Prime 4767902147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (2399, 1), (141961, 1)]) (.cons p2 (.cons p7 (.cons p2399 (.cons p141961 .nil)))) (by decide +kernel)
private theorem p133033 : Nat.Prime 133033 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (23, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p241 .nil)))) (by decide +kernel)
private theorem p37249241 : Nat.Prime 37249241 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (133033, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p133033 .nil)))) (by decide +kernel)
private theorem p4767902849 : Nat.Prime 4767902849 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (37249241, 1)]) (.cons p2 (.cons p37249241 .nil)) (by decide +kernel)
private theorem row17261 : Covered 17261 17262 :=
  one (certified_pair (j:=17261) (d:=351) p4767902147 p4767902849 (by decide +kernel))
private theorem p700831 : Nat.Prime 700831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (13, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p599 .nil))))) (by decide +kernel)
private theorem p88304707 : Nat.Prime 88304707 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (700831, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p700831 .nil)))) (by decide +kernel)
private theorem p4768454179 : Nat.Prime 4768454179 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 3), (88304707, 1)]) (.cons p2 (.cons p3 (.cons p88304707 .nil))) (by decide +kernel)
private theorem p4021 : Nat.Prime 4021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4768455649 : Nat.Prime 4768455649 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (11, 1), (1123, 1), (4021, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1123 (.cons p4021 .nil))))) (by decide +kernel)
private theorem row17262 : Covered 17262 17263 :=
  one (certified_pair (j:=17262) (d:=735) p4768454179 p4768455649 (by decide +kernel))
private theorem p3864673 : Nat.Prime 3864673 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 5), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p4769006483 : Nat.Prime 4769006483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (617, 1), (3864673, 1)]) (.cons p2 (.cons p617 (.cons p3864673 .nil))) (by decide +kernel)
private theorem p4769008241 : Nat.Prime 4769008241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (29, 2), (73, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p73 (.cons p971 .nil))))) (by decide +kernel)
private theorem row17263 : Covered 17263 17264 :=
  one (certified_pair (j:=17263) (d:=879) p4769006483 p4769008241 (by decide +kernel))
private theorem p950869 : Nat.Prime 950869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (61, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p433 .nil)))) (by decide +kernel)
private theorem p11410429 : Nat.Prime 11410429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (950869, 1)]) (.cons p2 (.cons p3 (.cons p950869 .nil))) (by decide +kernel)
private theorem p4769559323 : Nat.Prime 4769559323 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (11410429, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p11410429 .nil)))) (by decide +kernel)
private theorem p19973 : Nat.Prime 19973 :=
  certified_prime (a:=2) (f:=[(2, 2), (4993, 1)]) (.cons p2 (.cons p4993 .nil)) (by decide +kernel)
private theorem p599191 : Nat.Prime 599191 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19973, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19973 .nil)))) (by decide +kernel)
private theorem p4769560361 : Nat.Prime 4769560361 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (199, 1), (599191, 1)]) (.cons p2 (.cons p5 (.cons p199 (.cons p599191 .nil)))) (by decide +kernel)
private theorem row17264 : Covered 17264 17265 :=
  one (certified_pair (j:=17264) (d:=519) p4769559323 p4769560361 (by decide +kernel))
private theorem p4770112147 : Nat.Prime 4770112147 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (73, 1), (617, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p73 (.cons p617 (.cons p929 .nil)))))) (by decide +kernel)
private theorem p685361 : Nat.Prime 685361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (13, 1), (659, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p659 .nil)))) (by decide +kernel)
private theorem p4770112561 : Nat.Prime 4770112561 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 1), (5, 1), (29, 1), (685361, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p685361 .nil))))) (by decide +kernel)
private theorem row17265 : Covered 17265 17266 :=
  one (certified_pair (j:=17265) (d:=207) p4770112147 p4770112561 (by decide +kernel))
private theorem p452453 : Nat.Prime 452453 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 (.cons p113 .nil))))) (by decide +kernel)
private theorem p4770664433 : Nat.Prime 4770664433 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (659, 1), (452453, 1)]) (.cons p2 (.cons p659 (.cons p452453 .nil))) (by decide +kernel)
private theorem p45006277 : Nat.Prime 45006277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (31517, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31517 .nil))))) (by decide +kernel)
private theorem p4770665363 : Nat.Prime 4770665363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 1), (45006277, 1)]) (.cons p2 (.cons p53 (.cons p45006277 .nil))) (by decide +kernel)
private theorem row17266 : Covered 17266 17267 :=
  one (certified_pair (j:=17266) (d:=465) p4770664433 p4770665363 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p758299 : Nat.Prime 758299 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p2689 .nil)))) (by decide +kernel)
private theorem p4771217309 : Nat.Prime 4771217309 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 2), (13, 1), (758299, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p758299 .nil)))) (by decide +kernel)
private theorem p15661 : Nat.Prime 15661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p216873529 : Nat.Prime 216873529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (577, 1), (15661, 1)]) (.cons p2 (.cons p3 (.cons p577 (.cons p15661 .nil)))) (by decide +kernel)
private theorem p4771217639 : Nat.Prime 4771217639 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (11, 1), (216873529, 1)]) (.cons p2 (.cons p11 (.cons p216873529 .nil))) (by decide +kernel)
private theorem row17267 : Covered 17267 17268 :=
  one (certified_pair (j:=17267) (d:=165) p4771217309 p4771217639 (by decide +kernel))
private theorem p151687 : Nat.Prime 151687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (53, 2)]) (.cons p2 (.cons p3 (.cons p53 .nil))) (by decide +kernel)
private theorem p4771769647 : Nat.Prime 4771769647 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 1), (3, 1), (7, 2), (107, 1), (151687, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p151687 .nil))))) (by decide +kernel)
private theorem p71263 : Nat.Prime 71263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (37, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p107 .nil)))) (by decide +kernel)
private theorem p132549181 : Nat.Prime 132549181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1), (71263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p71263 .nil))))) (by decide +kernel)
private theorem p4771770517 : Nat.Prime 4771770517 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (132549181, 1)]) (.cons p2 (.cons p3 (.cons p132549181 .nil))) (by decide +kernel)
private theorem row17268 : Covered 17268 17269 :=
  one (certified_pair (j:=17268) (d:=435) p4771769647 p4771770517 (by decide +kernel))
private theorem p31069 : Nat.Prime 31069 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (863, 1)]) (.cons p2 (.cons p3 (.cons p863 .nil))) (by decide +kernel)
private theorem p4772322677 : Nat.Prime 4772322677 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (3491, 1), (31069, 1)]) (.cons p2 (.cons p11 (.cons p3491 (.cons p31069 .nil)))) (by decide +kernel)
private theorem p4772322767 : Nat.Prime 4772322767 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (67, 1), (857, 1), (1433, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p857 (.cons p1433 .nil))))) (by decide +kernel)
private theorem row17269 : Covered 17269 17270 :=
  one (certified_pair (j:=17269) (d:=45) p4772322677 p4772322767 (by decide +kernel))
private theorem p2903 : Nat.Prime 2903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1451, 1)]) (.cons p2 (.cons p1451 .nil)) (by decide +kernel)
private theorem p17419 : Nat.Prime 17419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2903, 1)]) (.cons p2 (.cons p3 (.cons p2903 .nil))) (by decide +kernel)
private theorem p69677 : Nat.Prime 69677 :=
  certified_prime (a:=2) (f:=[(2, 2), (17419, 1)]) (.cons p2 (.cons p17419 .nil)) (by decide +kernel)
private theorem p95457491 : Nat.Prime 95457491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (137, 1), (69677, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p69677 .nil)))) (by decide +kernel)
private theorem p4772874551 : Nat.Prime 4772874551 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 2), (95457491, 1)]) (.cons p2 (.cons p5 (.cons p95457491 .nil))) (by decide +kernel)
private theorem p4421 : Nat.Prime 4421 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p44983 : Nat.Prime 44983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1193219059 : Nat.Prime 1193219059 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4421, 1), (44983, 1)]) (.cons p2 (.cons p3 (.cons p4421 (.cons p44983 .nil)))) (by decide +kernel)
private theorem p4772876237 : Nat.Prime 4772876237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1193219059, 1)]) (.cons p2 (.cons p1193219059 .nil)) (by decide +kernel)
private theorem row17270 : Covered 17270 17271 :=
  one (certified_pair (j:=17270) (d:=843) p4772874551 p4772876237 (by decide +kernel))
private theorem p229403 : Nat.Prime 229403 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (4987, 1)]) (.cons p2 (.cons p23 (.cons p4987 .nil))) (by decide +kernel)
private theorem p458807 : Nat.Prime 458807 :=
  certified_prime (a:=5) (f:=[(2, 1), (229403, 1)]) (.cons p2 (.cons p229403 .nil)) (by decide +kernel)
private theorem p4773428029 : Nat.Prime 4773428029 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (17, 2), (458807, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p458807 .nil)))) (by decide +kernel)
private theorem p2017 : Nat.Prime 2017 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p30341 : Nat.Prime 30341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p4773428167 : Nat.Prime 4773428167 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (13, 1), (2017, 1), (30341, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2017 (.cons p30341 .nil))))) (by decide +kernel)
private theorem row17271 : Covered 17271 17272 :=
  one (certified_pair (j:=17271) (d:=69) p4773428029 p4773428167 (by decide +kernel))
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p973487 : Nat.Prime 973487 :=
  certified_prime (a:=5) (f:=[(2, 1), (107, 1), (4549, 1)]) (.cons p2 (.cons p107 (.cons p4549 .nil))) (by decide +kernel)
private theorem p4773980249 : Nat.Prime 4773980249 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (613, 1), (973487, 1)]) (.cons p2 (.cons p613 (.cons p973487 .nil))) (by decide +kernel)
private theorem p1567 : Nat.Prime 1567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p6269 : Nat.Prime 6269 :=
  certified_prime (a:=2) (f:=[(2, 2), (1567, 1)]) (.cons p2 (.cons p1567 .nil)) (by decide +kernel)
private theorem p4773981419 : Nat.Prime 4773981419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (67, 1), (5683, 1), (6269, 1)]) (.cons p2 (.cons p67 (.cons p5683 (.cons p6269 .nil)))) (by decide +kernel)
private theorem row17272 : Covered 17272 17273 :=
  one (certified_pair (j:=17272) (d:=585) p4773980249 p4773981419 (by decide +kernel))
private theorem p256337 : Nat.Prime 256337 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1), (433, 1)]) (.cons p2 (.cons p37 (.cons p433 .nil))) (by decide +kernel)
private theorem p4774532963 : Nat.Prime 4774532963 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (67, 1), (139, 1), (256337, 1)]) (.cons p2 (.cons p67 (.cons p139 (.cons p256337 .nil)))) (by decide +kernel)
private theorem p99139 : Nat.Prime 99139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p41 .nil))))) (by decide +kernel)
private theorem p4774534241 : Nat.Prime 4774534241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (43, 1), (99139, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p99139 .nil))))) (by decide +kernel)
private theorem row17273 : Covered 17273 17274 :=
  one (certified_pair (j:=17273) (d:=639) p4774532963 p4774534241 (by decide +kernel))
private theorem p27443023 : Nat.Prime 27443023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (281, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p281 (.cons p397 .nil))))) (by decide +kernel)
private theorem p4775086003 : Nat.Prime 4775086003 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (27443023, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p27443023 .nil)))) (by decide +kernel)
private theorem p4775086801 : Nat.Prime 4775086801 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 4), (3, 2), (5, 2), (11, 1), (37, 1), (3259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p37 (.cons p3259 .nil)))))) (by decide +kernel)
private theorem row17274 : Covered 17274 17275 :=
  one (certified_pair (j:=17274) (d:=399) p4775086003 p4775086801 (by decide +kernel))
private theorem p36677 : Nat.Prime 36677 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (173, 1)]) (.cons p2 (.cons p53 (.cons p173 .nil))) (by decide +kernel)
private theorem p4775638817 : Nat.Prime 4775638817 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (13, 1), (313, 1), (36677, 1)]) (.cons p2 (.cons p13 (.cons p313 (.cons p36677 .nil)))) (by decide +kernel)
private theorem p11939099 : Nat.Prime 11939099 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (163, 1), (691, 1)]) (.cons p2 (.cons p53 (.cons p163 (.cons p691 .nil)))) (by decide +kernel)
private theorem p95512793 : Nat.Prime 95512793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11939099, 1)]) (.cons p2 (.cons p11939099 .nil)) (by decide +kernel)
private theorem p4775639651 : Nat.Prime 4775639651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (95512793, 1)]) (.cons p2 (.cons p5 (.cons p95512793 .nil))) (by decide +kernel)
private theorem row17275 : Covered 17275 17276 :=
  one (certified_pair (j:=17275) (d:=417) p4775638817 p4775639651 (by decide +kernel))
private theorem p25405277 : Nat.Prime 25405277 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (29, 1), (991, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p29 (.cons p991 .nil))))) (by decide +kernel)
private theorem p4776192077 : Nat.Prime 4776192077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (47, 1), (25405277, 1)]) (.cons p2 (.cons p47 (.cons p25405277 .nil))) (by decide +kernel)
private theorem p1163 : Nat.Prime 1163 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p21169 : Nat.Prime 21169 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 3), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4776192119 : Nat.Prime 4776192119 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (97, 1), (1163, 1), (21169, 1)]) (.cons p2 (.cons p97 (.cons p1163 (.cons p21169 .nil)))) (by decide +kernel)
private theorem row17276 : Covered 17276 17277 :=
  one (certified_pair (j:=17276) (d:=21) p4776192077 p4776192119 (by decide +kernel))
private theorem p458069 : Nat.Prime 458069 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (383, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p383 .nil)))) (by decide +kernel)
private theorem p72374903 : Nat.Prime 72374903 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (458069, 1)]) (.cons p2 (.cons p79 (.cons p458069 .nil))) (by decide +kernel)
private theorem p4776743599 : Nat.Prime 4776743599 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (72374903, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p72374903 .nil)))) (by decide +kernel)
private theorem p198733 : Nat.Prime 198733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (16561, 1)]) (.cons p2 (.cons p3 (.cons p16561 .nil))) (by decide +kernel)
private theorem p4776746389 : Nat.Prime 4776746389 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (2003, 1), (198733, 1)]) (.cons p2 (.cons p3 (.cons p2003 (.cons p198733 .nil)))) (by decide +kernel)
private theorem row17277 : Covered 17277 17278 :=
  one (certified_pair (j:=17277) (d:=1395) p4776743599 p4776746389 (by decide +kernel))
private theorem p130399 : Nat.Prime 130399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (103, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p103 (.cons p211 .nil)))) (by decide +kernel)
private theorem p33642943 : Nat.Prime 33642943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (43, 1), (130399, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p130399 .nil)))) (by decide +kernel)
private theorem p4777297907 : Nat.Prime 4777297907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (71, 1), (33642943, 1)]) (.cons p2 (.cons p71 (.cons p33642943 .nil))) (by decide +kernel)
private theorem p6943747 : Nat.Prime 6943747 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (67, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p67 (.cons p751 .nil))))) (by decide +kernel)
private theorem p4777297937 : Nat.Prime 4777297937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (43, 1), (6943747, 1)]) (.cons p2 (.cons p43 (.cons p6943747 .nil))) (by decide +kernel)
private theorem row17278 : Covered 17278 17279 :=
  one (certified_pair (j:=17278) (d:=15) p4777297907 p4777297937 (by decide +kernel))
private theorem p21587 : Nat.Prime 21587 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (251, 1)]) (.cons p2 (.cons p43 (.cons p251 .nil))) (by decide +kernel)
private theorem p22133 : Nat.Prime 22133 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (503, 1)]) (.cons p2 (.cons p11 (.cons p503 .nil))) (by decide +kernel)
private theorem p4777850711 : Nat.Prime 4777850711 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (21587, 1), (22133, 1)]) (.cons p2 (.cons p5 (.cons p21587 (.cons p22133 .nil)))) (by decide +kernel)
private theorem p543679 : Nat.Prime 543679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (37, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 (.cons p79 .nil))))) (by decide +kernel)
private theorem p4777851053 : Nat.Prime 4777851053 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 3), (543679, 1)]) (.cons p2 (.cons p13 (.cons p543679 .nil))) (by decide +kernel)
private theorem row17279 : Covered 17279 17280 :=
  one (certified_pair (j:=17279) (d:=171) p4777850711 p4777851053 (by decide +kernel))
private theorem p19441 : Nat.Prime 19441 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4778403391 : Nat.Prime 4778403391 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (2731, 1), (19441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2731 (.cons p19441 .nil))))) (by decide +kernel)
private theorem p4778404357 : Nat.Prime 4778404357 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (31, 1), (67, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p31 (.cons p67 (.cons p601 .nil))))))) (by decide +kernel)
private theorem row17280 : Covered 17280 17281 :=
  one (certified_pair (j:=17280) (d:=483) p4778403391 p4778404357 (by decide +kernel))
private theorem p14841481 : Nat.Prime 14841481 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (337, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p337 (.cons p367 .nil))))) (by decide +kernel)
private theorem p4778956883 : Nat.Prime 4778956883 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (23, 1), (14841481, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p14841481 .nil)))) (by decide +kernel)
private theorem p100129 : Nat.Prime 100129 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p4778956913 : Nat.Prime 4778956913 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (19, 1), (157, 1), (100129, 1)]) (.cons p2 (.cons p19 (.cons p157 (.cons p100129 .nil)))) (by decide +kernel)
private theorem row17281 : Covered 17281 17282 :=
  one (certified_pair (j:=17281) (d:=15) p4778956883 p4778956913 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1587877 : Nat.Prime 1587877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (113, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p1171 .nil)))) (by decide +kernel)
private theorem p4779509771 : Nat.Prime 4779509771 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (43, 1), (1587877, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p1587877 .nil))))) (by decide +kernel)
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p186583 : Nat.Prime 186583 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 2), (257, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p257 .nil)))) (by decide +kernel)
private theorem p597438767 : Nat.Prime 597438767 :=
  certified_prime (a:=5) (f:=[(2, 1), (1601, 1), (186583, 1)]) (.cons p2 (.cons p1601 (.cons p186583 .nil))) (by decide +kernel)
private theorem p4779510137 : Nat.Prime 4779510137 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (597438767, 1)]) (.cons p2 (.cons p597438767 .nil)) (by decide +kernel)
private theorem row17282 : Covered 17282 17283 :=
  one (certified_pair (j:=17282) (d:=183) p4779509771 p4779510137 (by decide +kernel))
private theorem p4780062751 : Nat.Prime 4780062751 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (19, 1), (29, 1), (43, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p29 (.cons p43 (.cons p269 .nil))))))) (by decide +kernel)
private theorem p710051 : Nat.Prime 710051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (11, 1), (1291, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p4780063333 : Nat.Prime 4780063333 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 2), (11, 1), (17, 1), (710051, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p710051 .nil))))) (by decide +kernel)
private theorem row17283 : Covered 17283 17284 :=
  one (certified_pair (j:=17283) (d:=291) p4780062751 p4780063333 (by decide +kernel))
private theorem p2659 : Nat.Prime 2659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (443, 1)]) (.cons p2 (.cons p3 (.cons p443 .nil))) (by decide +kernel)
private theorem p478061611 : Nat.Prime 478061611 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (461, 1), (2659, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p461 (.cons p2659 .nil)))))) (by decide +kernel)
private theorem p4780616111 : Nat.Prime 4780616111 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (478061611, 1)]) (.cons p2 (.cons p5 (.cons p478061611 .nil))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p99596171 : Nat.Prime 99596171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (67, 1), (3457, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p67 (.cons p3457 .nil))))) (by decide +kernel)
private theorem p1195154053 : Nat.Prime 1195154053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (99596171, 1)]) (.cons p2 (.cons p3 (.cons p99596171 .nil))) (by decide +kernel)
private theorem p4780616213 : Nat.Prime 4780616213 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1195154053, 1)]) (.cons p2 (.cons p1195154053 .nil)) (by decide +kernel)
private theorem row17284 : Covered 17284 17285 :=
  one (certified_pair (j:=17284) (d:=51) p4780616111 p4780616213 (by decide +kernel))
private theorem p7867 : Nat.Prime 7867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4781169251 : Nat.Prime 4781169251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (11, 1), (13, 1), (17, 1), (7867, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p17 (.cons p7867 .nil)))))) (by decide +kernel)
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p4781169377 : Nat.Prime 4781169377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (47, 1), (1667, 1), (1907, 1)]) (.cons p2 (.cons p47 (.cons p1667 (.cons p1907 .nil)))) (by decide +kernel)
private theorem row17285 : Covered 17285 17286 :=
  one (certified_pair (j:=17285) (d:=63) p4781169251 p4781169377 (by decide +kernel))
private theorem p15391 : Nat.Prime 15391 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 4), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p153911 : Nat.Prime 153911 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (15391, 1)]) (.cons p2 (.cons p5 (.cons p15391 .nil))) (by decide +kernel)
private theorem p307823 : Nat.Prime 307823 :=
  certified_prime (a:=5) (f:=[(2, 1), (153911, 1)]) (.cons p2 (.cons p153911 .nil)) (by decide +kernel)
private theorem p4781722483 : Nat.Prime 4781722483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (863, 1), (307823, 1)]) (.cons p2 (.cons p3 (.cons p863 (.cons p307823 .nil)))) (by decide +kernel)
private theorem p67447 : Nat.Prime 67447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1249, 1)]) (.cons p2 (.cons p3 (.cons p1249 .nil))) (by decide +kernel)
private theorem p4781722513 : Nat.Prime 4781722513 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (211, 1), (67447, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 (.cons p67447 .nil))))) (by decide +kernel)
private theorem row17286 : Covered 17286 17287 :=
  one (certified_pair (j:=17286) (d:=15) p4781722483 p4781722513 (by decide +kernel))
private theorem p4782275261 : Nat.Prime 4782275261 :=
  certified_prime_with_fuel (fuel:=33) (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (41, 1), (73, 1), (101, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p73 (.cons p101 (.cons p113 .nil))))))) (by decide +kernel)
private theorem p2161 : Nat.Prime 2161 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p10580257 : Nat.Prime 10580257 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (17, 1), (2161, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p2161 .nil)))) (by decide +kernel)
private theorem p2391138083 : Nat.Prime 2391138083 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1), (10580257, 1)]) (.cons p2 (.cons p113 (.cons p10580257 .nil))) (by decide +kernel)
private theorem p4782276167 : Nat.Prime 4782276167 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2391138083, 1)]) (.cons p2 (.cons p2391138083 .nil)) (by decide +kernel)
private theorem row17287 : Covered 17287 17288 :=
  one (certified_pair (j:=17287) (d:=453) p4782275261 p4782276167 (by decide +kernel))
private theorem p16607 : Nat.Prime 16607 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 2), (23, 1)]) (.cons p2 (.cons p19 (.cons p23 .nil))) (by decide +kernel)
private theorem p398569 : Nat.Prime 398569 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (16607, 1)]) (.cons p2 (.cons p3 (.cons p16607 .nil))) (by decide +kernel)
private theorem p19131313 : Nat.Prime 19131313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (398569, 1)]) (.cons p2 (.cons p3 (.cons p398569 .nil))) (by decide +kernel)
private theorem p4782828251 : Nat.Prime 4782828251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (19131313, 1)]) (.cons p2 (.cons p5 (.cons p19131313 .nil))) (by decide +kernel)
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p4012441 : Nat.Prime 4012441 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p1153 .nil))))) (by decide +kernel)
private theorem p4782829673 : Nat.Prime 4782829673 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (149, 1), (4012441, 1)]) (.cons p2 (.cons p149 (.cons p4012441 .nil))) (by decide +kernel)
private theorem row17288 : Covered 17288 17289 :=
  one (certified_pair (j:=17288) (d:=711) p4782828251 p4782829673 (by decide +kernel))
private theorem p3690881 : Nat.Prime 3690881 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (73, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p79 .nil)))) (by decide +kernel)
private theorem p4783381777 : Nat.Prime 4783381777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 4), (3690881, 1)]) (.cons p2 (.cons p3 (.cons p3690881 .nil))) (by decide +kernel)
private theorem p339247 : Nat.Prime 339247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (47, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p401 .nil)))) (by decide +kernel)
private theorem p797230451 : Nat.Prime 797230451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (47, 1), (339247, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p339247 .nil)))) (by decide +kernel)
private theorem p4783382707 : Nat.Prime 4783382707 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (797230451, 1)]) (.cons p2 (.cons p3 (.cons p797230451 .nil))) (by decide +kernel)
private theorem row17289 : Covered 17289 17290 :=
  one (certified_pair (j:=17289) (d:=465) p4783381777 p4783382707 (by decide +kernel))
private theorem p17293 : Nat.Prime 17293 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (11, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 .nil)))) (by decide +kernel)
private theorem p4783935521 : Nat.Prime 4783935521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (13, 1), (19, 1), (17293, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p19 (.cons p17293 .nil)))))) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p12721 : Nat.Prime 12721 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p4783935587 : Nat.Prime 4783935587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (59, 1), (3187, 1), (12721, 1)]) (.cons p2 (.cons p59 (.cons p3187 (.cons p12721 .nil)))) (by decide +kernel)
private theorem row17290 : Covered 17290 17291 :=
  one (certified_pair (j:=17290) (d:=33) p4783935521 p4783935587 (by decide +kernel))
private theorem p5443 : Nat.Prime 5443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p907 .nil))) (by decide +kernel)
private theorem p21773 : Nat.Prime 21773 :=
  certified_prime (a:=2) (f:=[(2, 2), (5443, 1)]) (.cons p2 (.cons p5443 .nil)) (by decide +kernel)
private theorem p1828933 : Nat.Prime 1828933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (21773, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p21773 .nil)))) (by decide +kernel)
private theorem p1196122183 : Nat.Prime 1196122183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (109, 1), (1828933, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p1828933 .nil)))) (by decide +kernel)
private theorem p4784488733 : Nat.Prime 4784488733 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1196122183, 1)]) (.cons p2 (.cons p1196122183 .nil)) (by decide +kernel)
private theorem p24767 : Nat.Prime 24767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2392244531 : Nat.Prime 2392244531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (743, 1), (24767, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p743 (.cons p24767 .nil))))) (by decide +kernel)
private theorem p4784489063 : Nat.Prime 4784489063 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2392244531, 1)]) (.cons p2 (.cons p2392244531 .nil)) (by decide +kernel)
private theorem row17291 : Covered 17291 17292 :=
  one (certified_pair (j:=17291) (d:=165) p4784488733 p4784489063 (by decide +kernel))
private theorem p33827 : Nat.Prime 33827 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1301, 1)]) (.cons p2 (.cons p13 (.cons p1301 .nil))) (by decide +kernel)
private theorem p473579 : Nat.Prime 473579 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (33827, 1)]) (.cons p2 (.cons p7 (.cons p33827 .nil))) (by decide +kernel)
private theorem p4785042217 : Nat.Prime 4785042217 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (421, 1), (473579, 1)]) (.cons p2 (.cons p3 (.cons p421 (.cons p473579 .nil)))) (by decide +kernel)
private theorem p43331 : Nat.Prime 43331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (619, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p619 .nil)))) (by decide +kernel)
private theorem p4785042331 : Nat.Prime 4785042331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (409, 1), (43331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p409 (.cons p43331 .nil))))) (by decide +kernel)
private theorem row17292 : Covered 17292 17293 :=
  one (certified_pair (j:=17292) (d:=57) p4785042217 p4785042331 (by decide +kernel))
private theorem p2077081 : Nat.Prime 2077081 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p911 .nil))))) (by decide +kernel)
private theorem p24924973 : Nat.Prime 24924973 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2077081, 1)]) (.cons p2 (.cons p3 (.cons p2077081 .nil))) (by decide +kernel)
private theorem p299099677 : Nat.Prime 299099677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (24924973, 1)]) (.cons p2 (.cons p3 (.cons p24924973 .nil))) (by decide +kernel)
private theorem p4785594833 : Nat.Prime 4785594833 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (299099677, 1)]) (.cons p2 (.cons p299099677 .nil)) (by decide +kernel)
private theorem p115399 : Nat.Prime 115399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (2137, 1)]) (.cons p2 (.cons p3 (.cons p2137 .nil))) (by decide +kernel)
private theorem p4785596531 : Nat.Prime 4785596531 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (29, 1), (115399, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p29 (.cons p115399 .nil)))))) (by decide +kernel)
private theorem row17293 : Covered 17293 17294 :=
  one (certified_pair (j:=17293) (d:=849) p4785594833 p4785596531 (by decide +kernel))
private theorem p137029 : Nat.Prime 137029 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (19, 1), (601, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p601 .nil)))) (by decide +kernel)
private theorem p64677689 : Nat.Prime 64677689 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (137029, 1)]) (.cons p2 (.cons p59 (.cons p137029 .nil))) (by decide +kernel)
private theorem p4786148987 : Nat.Prime 4786148987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (37, 1), (64677689, 1)]) (.cons p2 (.cons p37 (.cons p64677689 .nil))) (by decide +kernel)
private theorem p477469 : Nat.Prime 477469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (4421, 1)]) (.cons p2 (.cons p3 (.cons p4421 .nil))) (by decide +kernel)
private theorem p4786149257 : Nat.Prime 4786149257 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (179, 1), (477469, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p477469 .nil)))) (by decide +kernel)
private theorem row17294 : Covered 17294 17295 :=
  one (certified_pair (j:=17294) (d:=135) p4786148987 p4786149257 (by decide +kernel))
private theorem p6841 : Nat.Prime 6841 :=
  certified_prime (a:=22) (f:=[(2, 3), (3, 2), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p58309 : Nat.Prime 58309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (43, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p113 .nil)))) (by decide +kernel)
private theorem p4786702429 : Nat.Prime 4786702429 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (6841, 1), (58309, 1)]) (.cons p2 (.cons p3 (.cons p6841 (.cons p58309 .nil)))) (by decide +kernel)
private theorem p7561 : Nat.Prime 7561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p35171 : Nat.Prime 35171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3517, 1)]) (.cons p2 (.cons p5 (.cons p3517 .nil))) (by decide +kernel)
private theorem p4786702759 : Nat.Prime 4786702759 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (3, 2), (7561, 1), (35171, 1)]) (.cons p2 (.cons p3 (.cons p7561 (.cons p35171 .nil)))) (by decide +kernel)
private theorem row17295 : Covered 17295 17296 :=
  one (certified_pair (j:=17295) (d:=165) p4786702429 p4786702759 (by decide +kernel))
private theorem p6417233 : Nat.Prime 6417233 :=
  certified_prime (a:=3) (f:=[(2, 4), (401077, 1)]) (.cons p2 (.cons p401077 .nil)) (by decide +kernel)
private theorem p4787255819 : Nat.Prime 4787255819 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (373, 1), (6417233, 1)]) (.cons p2 (.cons p373 (.cons p6417233 .nil))) (by decide +kernel)
private theorem p1612957 : Nat.Prime 1612957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p967 .nil)))) (by decide +kernel)
private theorem p4787256377 : Nat.Prime 4787256377 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (53, 1), (1612957, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p1612957 .nil)))) (by decide +kernel)
private theorem row17296 : Covered 17296 17297 :=
  one (certified_pair (j:=17296) (d:=279) p4787255819 p4787256377 (by decide +kernel))
private theorem p573253 : Nat.Prime 573253 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (23, 1), (31, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p67 .nil))))) (by decide +kernel)
private theorem p20637109 : Nat.Prime 20637109 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (573253, 1)]) (.cons p2 (.cons p3 (.cons p573253 .nil))) (by decide +kernel)
private theorem p4787809289 : Nat.Prime 4787809289 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (20637109, 1)]) (.cons p2 (.cons p29 (.cons p20637109 .nil))) (by decide +kernel)
private theorem p1230167 : Nat.Prime 1230167 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (87869, 1)]) (.cons p2 (.cons p7 (.cons p87869 .nil))) (by decide +kernel)
private theorem p341986427 : Nat.Prime 341986427 :=
  certified_prime (a:=2) (f:=[(2, 1), (139, 1), (1230167, 1)]) (.cons p2 (.cons p139 (.cons p1230167 .nil))) (by decide +kernel)
private theorem p4787809979 : Nat.Prime 4787809979 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (341986427, 1)]) (.cons p2 (.cons p7 (.cons p341986427 .nil))) (by decide +kernel)
private theorem row17297 : Covered 17297 17298 :=
  one (certified_pair (j:=17297) (d:=345) p4787809289 p4787809979 (by decide +kernel))
private theorem p4049 : Nat.Prime 4049 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p364411 : Nat.Prime 364411 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (4049, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4049 .nil)))) (by decide +kernel)
private theorem p2186467 : Nat.Prime 2186467 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (364411, 1)]) (.cons p2 (.cons p3 (.cons p364411 .nil))) (by decide +kernel)
private theorem p4788362731 : Nat.Prime 4788362731 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (2186467, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p2186467 .nil))))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p16421 : Nat.Prime 16421 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (821, 1)]) (.cons p2 (.cons p5 (.cons p821 .nil))) (by decide +kernel)
private theorem p66505051 : Nat.Prime 66505051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 2), (16421, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16421 .nil)))) (by decide +kernel)
private theorem p4788363673 : Nat.Prime 4788363673 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 2), (66505051, 1)]) (.cons p2 (.cons p3 (.cons p66505051 .nil))) (by decide +kernel)
private theorem row17298 : Covered 17298 17299 :=
  one (certified_pair (j:=17298) (d:=471) p4788362731 p4788363673 (by decide +kernel))
private theorem p4788916397 : Nat.Prime 4788916397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (107, 1), (227, 1), (4481, 1)]) (.cons p2 (.cons p11 (.cons p107 (.cons p227 (.cons p4481 .nil))))) (by decide +kernel)
private theorem p2250431 : Nat.Prime 2250431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (2473, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p2473 .nil))))) (by decide +kernel)
private theorem p126024137 : Nat.Prime 126024137 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (2250431, 1)]) (.cons p2 (.cons p7 (.cons p2250431 .nil))) (by decide +kernel)
private theorem p4788917207 : Nat.Prime 4788917207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (19, 1), (126024137, 1)]) (.cons p2 (.cons p19 (.cons p126024137 .nil))) (by decide +kernel)
private theorem row17299 : Covered 17299 17300 :=
  one (certified_pair (j:=17299) (d:=405) p4788916397 p4788917207 (by decide +kernel))
private theorem p1181 : Nat.Prime 1181 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (59, 1)]) (.cons p2 (.cons p5 (.cons p59 .nil))) (by decide +kernel)
private theorem p217703179 : Nat.Prime 217703179 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (11, 1), (19, 1), (1181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p1181 .nil)))))) (by decide +kernel)
private theorem p4789469939 : Nat.Prime 4789469939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (217703179, 1)]) (.cons p2 (.cons p11 (.cons p217703179 .nil))) (by decide +kernel)
private theorem p15101 : Nat.Prime 15101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p30203 : Nat.Prime 30203 :=
  certified_prime (a:=2) (f:=[(2, 1), (15101, 1)]) (.cons p2 (.cons p15101 .nil)) (by decide +kernel)
private theorem p4789470929 : Nat.Prime 4789470929 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (11, 1), (17, 1), (53, 1), (30203, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p53 (.cons p30203 .nil))))) (by decide +kernel)
private theorem row17300 : Covered 17300 17301 :=
  one (certified_pair (j:=17300) (d:=495) p4789469939 p4789470929 (by decide +kernel))
private theorem p25873 : Nat.Prime 25873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p13764437 : Nat.Prime 13764437 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (25873, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p25873 .nil)))) (by decide +kernel)
private theorem p4790024077 : Nat.Prime 4790024077 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (29, 1), (13764437, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p13764437 .nil)))) (by decide +kernel)
private theorem p604801 : Nat.Prime 604801 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 3), (5, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p24192041 : Nat.Prime 24192041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (604801, 1)]) (.cons p2 (.cons p5 (.cons p604801 .nil))) (by decide +kernel)
private theorem p4790024119 : Nat.Prime 4790024119 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (24192041, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p24192041 .nil)))) (by decide +kernel)
private theorem row17301 : Covered 17301 17302 :=
  one (certified_pair (j:=17301) (d:=21) p4790024077 p4790024119 (by decide +kernel))
private theorem p1231511 : Nat.Prime 1231511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (73, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p73 (.cons p241 .nil))))) (by decide +kernel)
private theorem p4790577791 : Nat.Prime 4790577791 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (5, 1), (389, 1), (1231511, 1)]) (.cons p2 (.cons p5 (.cons p389 (.cons p1231511 .nil)))) (by decide +kernel)
private theorem p34607 : Nat.Prime 34607 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 3), (13, 1)]) (.cons p2 (.cons p11 (.cons p13 .nil))) (by decide +kernel)
private theorem p4790577797 : Nat.Prime 4790577797 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (34607, 2)]) (.cons p2 (.cons p34607 .nil)) (by decide +kernel)
private theorem row17302 : Covered 17302 17303 :=
  one (certified_pair (j:=17302) (d:=3) p4790577791 p4790577797 (by decide +kernel))
private theorem p4791131201 : Nat.Prime 4791131201 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 6), (5, 2), (19, 1), (173, 1), (911, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p173 (.cons p911 .nil))))) (by decide +kernel)
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p59239 : Nat.Prime 59239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1097, 1)]) (.cons p2 (.cons p3 (.cons p1097 .nil))) (by decide +kernel)
private theorem p4791131843 : Nat.Prime 4791131843 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (109, 1), (59239, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p109 (.cons p59239 .nil))))) (by decide +kernel)
private theorem row17303 : Covered 17303 17304 :=
  one (certified_pair (j:=17303) (d:=321) p4791131201 p4791131843 (by decide +kernel))
private theorem p2833 : Nat.Prime 2833 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p4791685207 : Nat.Prime 4791685207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (523, 1), (2833, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p523 (.cons p2833 .nil)))))) (by decide +kernel)
private theorem p19571 : Nat.Prime 19571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p103 .nil)))) (by decide +kernel)
private theorem p4791685357 : Nat.Prime 4791685357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (2267, 1), (19571, 1)]) (.cons p2 (.cons p3 (.cons p2267 (.cons p19571 .nil)))) (by decide +kernel)
private theorem row17304 : Covered 17304 17305 :=
  one (certified_pair (j:=17304) (d:=75) p4791685207 p4791685357 (by decide +kernel))
private theorem p1568141 : Nat.Prime 1568141 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p487 .nil))))) (by decide +kernel)
private theorem p4792238897 : Nat.Prime 4792238897 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (191, 1), (1568141, 1)]) (.cons p2 (.cons p191 (.cons p1568141 .nil))) (by decide +kernel)
private theorem p21611 : Nat.Prime 21611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (2161, 1)]) (.cons p2 (.cons p5 (.cons p2161 .nil))) (by decide +kernel)
private theorem p4792239251 : Nat.Prime 4792239251 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 3), (887, 1), (21611, 1)]) (.cons p2 (.cons p5 (.cons p887 (.cons p21611 .nil)))) (by decide +kernel)
private theorem row17305 : Covered 17305 17306 :=
  one (certified_pair (j:=17305) (d:=177) p4792238897 p4792239251 (by decide +kernel))
private theorem p27409 : Nat.Prime 27409 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p571 .nil))) (by decide +kernel)
private theorem p4792792559 : Nat.Prime 4792792559 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (37, 1), (139, 1), (27409, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p139 (.cons p27409 .nil))))) (by decide +kernel)
private theorem p9257 : Nat.Prime 9257 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (89, 1)]) (.cons p2 (.cons p13 (.cons p89 .nil))) (by decide +kernel)
private theorem p4792793237 : Nat.Prime 4792793237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (41, 2), (9257, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p41 (.cons p9257 .nil))))) (by decide +kernel)
private theorem row17306 : Covered 17306 17307 :=
  one (certified_pair (j:=17306) (d:=339) p4792792559 p4792793237 (by decide +kernel))
private theorem p8581 : Nat.Prime 8581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 .nil))))) (by decide +kernel)
private theorem p4793346601 : Nat.Prime 4793346601 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (7, 2), (19, 1), (8581, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p8581 .nil)))))) (by decide +kernel)
private theorem p1360973 : Nat.Prime 1360973 :=
  certified_prime (a:=2) (f:=[(2, 2), (113, 1), (3011, 1)]) (.cons p2 (.cons p113 (.cons p3011 .nil))) (by decide +kernel)
private theorem p4793346907 : Nat.Prime 4793346907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (587, 1), (1360973, 1)]) (.cons p2 (.cons p3 (.cons p587 (.cons p1360973 .nil)))) (by decide +kernel)
private theorem row17307 : Covered 17307 17308 :=
  one (certified_pair (j:=17307) (d:=153) p4793346601 p4793346907 (by decide +kernel))
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p1619561 : Nat.Prime 1619561 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (2131, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p2131 .nil)))) (by decide +kernel)
private theorem p4793900561 : Nat.Prime 4793900561 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (37, 1), (1619561, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1619561 .nil)))) (by decide +kernel)
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p1407487 : Nat.Prime 1407487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (8089, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p8089 .nil)))) (by decide +kernel)
private theorem p4793900723 : Nat.Prime 4793900723 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (13, 1), (131, 1), (1407487, 1)]) (.cons p2 (.cons p13 (.cons p131 (.cons p1407487 .nil)))) (by decide +kernel)
private theorem row17308 : Covered 17308 17309 :=
  one (certified_pair (j:=17308) (d:=81) p4793900561 p4793900723 (by decide +kernel))
private theorem p27529 : Nat.Prime 27529 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (31, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1927031 : Nat.Prime 1927031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (27529, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p27529 .nil)))) (by decide +kernel)
private theorem p3854063 : Nat.Prime 3854063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1927031, 1)]) (.cons p2 (.cons p1927031 .nil)) (by decide +kernel)
private theorem p4794454373 : Nat.Prime 4794454373 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (311, 1), (3854063, 1)]) (.cons p2 (.cons p311 (.cons p3854063 .nil))) (by decide +kernel)
private theorem p1128107 : Nat.Prime 1128107 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (4241, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p4241 .nil)))) (by decide +kernel)
private theorem p4794454751 : Nat.Prime 4794454751 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 3), (17, 1), (1128107, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1128107 .nil)))) (by decide +kernel)
private theorem row17309 : Covered 17309 17310 :=
  one (certified_pair (j:=17309) (d:=189) p4794454373 p4794454751 (by decide +kernel))
private theorem p18301 : Nat.Prime 18301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4795008409 : Nat.Prime 4795008409 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 3), (3, 3), (1213, 1), (18301, 1)]) (.cons p2 (.cons p3 (.cons p1213 (.cons p18301 .nil)))) (by decide +kernel)
private theorem p13037 : Nat.Prime 13037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3259, 1)]) (.cons p2 (.cons p3259 .nil)) (by decide +kernel)
private theorem p399584051 : Nat.Prime 399584051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (613, 1), (13037, 1)]) (.cons p2 (.cons p5 (.cons p613 (.cons p13037 .nil)))) (by decide +kernel)
private theorem p799168103 : Nat.Prime 799168103 :=
  certified_prime (a:=5) (f:=[(2, 1), (399584051, 1)]) (.cons p2 (.cons p399584051 .nil)) (by decide +kernel)
private theorem p4795008619 : Nat.Prime 4795008619 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (799168103, 1)]) (.cons p2 (.cons p3 (.cons p799168103 .nil))) (by decide +kernel)
private theorem row17310 : Covered 17310 17311 :=
  one (certified_pair (j:=17310) (d:=105) p4795008409 p4795008619 (by decide +kernel))
private theorem p2213 : Nat.Prime 2213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p82682107 : Nat.Prime 82682107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (479, 1), (2213, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p479 (.cons p2213 .nil))))) (by decide +kernel)
private theorem p4795562207 : Nat.Prime 4795562207 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (29, 1), (82682107, 1)]) (.cons p2 (.cons p29 (.cons p82682107 .nil))) (by decide +kernel)
private theorem p6211 : Nat.Prime 6211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p4795562789 : Nat.Prime 4795562789 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (43, 1), (67, 2), (6211, 1)]) (.cons p2 (.cons p43 (.cons p67 (.cons p6211 .nil)))) (by decide +kernel)
private theorem row17311 : Covered 17311 17312 :=
  one (certified_pair (j:=17311) (d:=291) p4795562207 p4795562789 (by decide +kernel))
private theorem p117127 : Nat.Prime 117127 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 5), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p4796116397 : Nat.Prime 4796116397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (29, 1), (353, 1), (117127, 1)]) (.cons p2 (.cons p29 (.cons p353 (.cons p117127 .nil)))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p4796116631 : Nat.Prime 4796116631 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (5, 1), (23, 1), (109, 1), (113, 1), (1693, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p109 (.cons p113 (.cons p1693 .nil)))))) (by decide +kernel)
private theorem row17312 : Covered 17312 17313 :=
  one (certified_pair (j:=17312) (d:=117) p4796116397 p4796116631 (by decide +kernel))
private theorem p745751 : Nat.Prime 745751 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 3), (19, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p157 .nil)))) (by decide +kernel)
private theorem p4796670433 : Nat.Prime 4796670433 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 5), (3, 1), (67, 1), (745751, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p745751 .nil)))) (by decide +kernel)
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p4796670691 : Nat.Prime 4796670691 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (643, 1), (3947, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p643 (.cons p3947 .nil)))))) (by decide +kernel)
private theorem row17313 : Covered 17313 17314 :=
  one (certified_pair (j:=17313) (d:=129) p4796670433 p4796670691 (by decide +kernel))
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p33769 : Nat.Prime 33769 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4797224141 : Nat.Prime 4797224141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7103, 1), (33769, 1)]) (.cons p2 (.cons p5 (.cons p7103 (.cons p33769 .nil)))) (by decide +kernel)
private theorem p12157 : Nat.Prime 12157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p4797225143 : Nat.Prime 4797225143 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (191, 1), (1033, 1), (12157, 1)]) (.cons p2 (.cons p191 (.cons p1033 (.cons p12157 .nil)))) (by decide +kernel)
private theorem row17314 : Covered 17314 17315 :=
  one (certified_pair (j:=17314) (d:=501) p4797224141 p4797225143 (by decide +kernel))
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p12379 : Nat.Prime 12379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2063, 1)]) (.cons p2 (.cons p3 (.cons p2063 .nil))) (by decide +kernel)
private theorem p4797778547 : Nat.Prime 4797778547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (79, 1), (223, 1), (12379, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p223 (.cons p12379 .nil))))) (by decide +kernel)
private theorem p9631 : Nat.Prime 9631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4797778961 : Nat.Prime 4797778961 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 4), (5, 1), (13, 1), (479, 1), (9631, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p479 (.cons p9631 .nil))))) (by decide +kernel)
private theorem row17315 : Covered 17315 17316 :=
  one (certified_pair (j:=17315) (d:=207) p4797778547 p4797778961 (by decide +kernel))
private theorem p4409 : Nat.Prime 4409 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p4798332337 : Nat.Prime 4798332337 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (41, 1), (79, 1), (4409, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p79 (.cons p4409 .nil)))))) (by decide +kernel)
private theorem p88858027 : Nat.Prime 88858027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (811, 1), (2029, 1)]) (.cons p2 (.cons p3 (.cons p811 (.cons p2029 .nil)))) (by decide +kernel)
private theorem p4798333459 : Nat.Prime 4798333459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (88858027, 1)]) (.cons p2 (.cons p3 (.cons p88858027 .nil))) (by decide +kernel)
private theorem row17316 : Covered 17316 17317 :=
  one (certified_pair (j:=17316) (d:=561) p4798332337 p4798333459 (by decide +kernel))
private theorem p7723 : Nat.Prime 7723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4798886849 : Nat.Prime 4798886849 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 6), (7, 1), (19, 1), (73, 1), (7723, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p73 (.cons p7723 .nil))))) (by decide +kernel)
private theorem p4798887299 : Nat.Prime 4798887299 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (89, 1), (107, 1), (197, 1), (1279, 1)]) (.cons p2 (.cons p89 (.cons p107 (.cons p197 (.cons p1279 .nil))))) (by decide +kernel)
private theorem row17317 : Covered 17317 17318 :=
  one (certified_pair (j:=17317) (d:=225) p4798886849 p4798887299 (by decide +kernel))
private theorem p183943 : Nat.Prime 183943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (929, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p929 .nil)))) (by decide +kernel)
private theorem p4799440757 : Nat.Prime 4799440757 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (593, 1), (183943, 1)]) (.cons p2 (.cons p11 (.cons p593 (.cons p183943 .nil)))) (by decide +kernel)
private theorem p21067 : Nat.Prime 21067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3511, 1)]) (.cons p2 (.cons p3 (.cons p3511 .nil))) (by decide +kernel)
private theorem p28477 : Nat.Prime 28477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 .nil)))) (by decide +kernel)
private theorem p113909 : Nat.Prime 113909 :=
  certified_prime (a:=2) (f:=[(2, 2), (28477, 1)]) (.cons p2 (.cons p28477 .nil)) (by decide +kernel)
private theorem p4799441807 : Nat.Prime 4799441807 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (21067, 1), (113909, 1)]) (.cons p2 (.cons p21067 (.cons p113909 .nil))) (by decide +kernel)
private theorem row17318 : Covered 17318 17319 :=
  one (certified_pair (j:=17318) (d:=525) p4799440757 p4799441807 (by decide +kernel))
private theorem p4799995471 : Nat.Prime 4799995471 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (71, 1), (337, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p337 (.cons p743 .nil)))))) (by decide +kernel)
private theorem p4799995573 : Nat.Prime 4799995573 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (61, 1), (73, 1), (2089, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p61 (.cons p73 (.cons p2089 .nil)))))) (by decide +kernel)
private theorem row17319 : Covered 17319 17320 :=
  one (certified_pair (j:=17319) (d:=51) p4799995471 p4799995573 (by decide +kernel))
private theorem p24683 : Nat.Prime 24683 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2270837 : Nat.Prime 2270837 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (24683, 1)]) (.cons p2 (.cons p23 (.cons p24683 .nil))) (by decide +kernel)
private theorem p4800549419 : Nat.Prime 4800549419 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (151, 1), (2270837, 1)]) (.cons p2 (.cons p7 (.cons p151 (.cons p2270837 .nil)))) (by decide +kernel)
private theorem p3559 : Nat.Prime 3559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p593 .nil))) (by decide +kernel)
private theorem p35298163 : Nat.Prime 35298163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (29, 1), (3559, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p29 (.cons p3559 .nil))))) (by decide +kernel)
private theorem p4800550169 : Nat.Prime 4800550169 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (35298163, 1)]) (.cons p2 (.cons p17 (.cons p35298163 .nil))) (by decide +kernel)
private theorem row17320 : Covered 17320 17321 :=
  one (certified_pair (j:=17320) (d:=375) p4800549419 p4800550169 (by decide +kernel))
private theorem p18869 : Nat.Prime 18869 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (89, 1)]) (.cons p2 (.cons p53 (.cons p89 .nil))) (by decide +kernel)
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p63611 : Nat.Prime 63611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6361, 1)]) (.cons p2 (.cons p5 (.cons p6361 .nil))) (by decide +kernel)
private theorem p4801103837 : Nat.Prime 4801103837 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (18869, 1), (63611, 1)]) (.cons p2 (.cons p18869 (.cons p63611 .nil))) (by decide +kernel)
private theorem p35829137 : Nat.Prime 35829137 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 1), (19, 1), (113, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p113 (.cons p149 .nil))))) (by decide +kernel)
private theorem p4801104359 : Nat.Prime 4801104359 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (67, 1), (35829137, 1)]) (.cons p2 (.cons p67 (.cons p35829137 .nil))) (by decide +kernel)
private theorem row17321 : Covered 17321 17322 :=
  one (certified_pair (j:=17321) (d:=261) p4801103837 p4801104359 (by decide +kernel))
private theorem p6709 : Nat.Prime 6709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p36376199 : Nat.Prime 36376199 :=
  certified_prime (a:=13) (f:=[(2, 1), (2711, 1), (6709, 1)]) (.cons p2 (.cons p2711 (.cons p6709 .nil))) (by decide +kernel)
private theorem p4801658269 : Nat.Prime 4801658269 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (36376199, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p36376199 .nil)))) (by decide +kernel)
private theorem p226643 : Nat.Prime 226643 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (23, 1), (379, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p379 .nil)))) (by decide +kernel)
private theorem p4801658599 : Nat.Prime 4801658599 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (3, 2), (11, 1), (107, 1), (226643, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p107 (.cons p226643 .nil))))) (by decide +kernel)
private theorem row17322 : Covered 17322 17323 :=
  one (certified_pair (j:=17322) (d:=165) p4801658269 p4801658599 (by decide +kernel))
private theorem p10711 : Nat.Prime 10711 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p92350243 : Nat.Prime 92350243 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (479, 1), (10711, 1)]) (.cons p2 (.cons p3 (.cons p479 (.cons p10711 .nil)))) (by decide +kernel)
private theorem p4802212637 : Nat.Prime 4802212637 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (92350243, 1)]) (.cons p2 (.cons p13 (.cons p92350243 .nil))) (by decide +kernel)
private theorem p10861 : Nat.Prime 10861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p52197967 : Nat.Prime 52197967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (89, 1), (10861, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p10861 .nil)))) (by decide +kernel)
private theorem p2401106483 : Nat.Prime 2401106483 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (52197967, 1)]) (.cons p2 (.cons p23 (.cons p52197967 .nil))) (by decide +kernel)
private theorem p4802212967 : Nat.Prime 4802212967 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2401106483, 1)]) (.cons p2 (.cons p2401106483 .nil)) (by decide +kernel)
private theorem row17323 : Covered 17323 17324 :=
  one (certified_pair (j:=17323) (d:=165) p4802212637 p4802212967 (by decide +kernel))
private theorem p9619 : Nat.Prime 9619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p229 .nil)))) (by decide +kernel)
private theorem p4802766701 : Nat.Prime 4802766701 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (4993, 1), (9619, 1)]) (.cons p2 (.cons p5 (.cons p4993 (.cons p9619 .nil)))) (by decide +kernel)
private theorem p2011 : Nat.Prime 2011 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4930973 : Nat.Prime 4930973 :=
  certified_prime (a:=2) (f:=[(2, 2), (613, 1), (2011, 1)]) (.cons p2 (.cons p613 (.cons p2011 .nil))) (by decide +kernel)
private theorem p4802767703 : Nat.Prime 4802767703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (487, 1), (4930973, 1)]) (.cons p2 (.cons p487 (.cons p4930973 .nil))) (by decide +kernel)
private theorem row17324 : Covered 17324 17325 :=
  one (certified_pair (j:=17324) (d:=501) p4802766701 p4802767703 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p12269 : Nat.Prime 12269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3067, 1)]) (.cons p2 (.cons p3067 .nil)) (by decide +kernel)
private theorem p613451 : Nat.Prime 613451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (12269, 1)]) (.cons p2 (.cons p5 (.cons p12269 .nil))) (by decide +kernel)
private theorem p4803321331 : Nat.Prime 4803321331 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (29, 1), (613451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p613451 .nil))))) (by decide +kernel)
private theorem p13759 : Nat.Prime 13759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (2293, 1)]) (.cons p2 (.cons p3 (.cons p2293 .nil))) (by decide +kernel)
private theorem p4803321937 : Nat.Prime 4803321937 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (1039, 1), (13759, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1039 (.cons p13759 .nil))))) (by decide +kernel)
private theorem row17325 : Covered 17325 17326 :=
  one (certified_pair (j:=17325) (d:=303) p4803321331 p4803321937 (by decide +kernel))
private theorem p1788487 : Nat.Prime 1788487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (97, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p97 (.cons p439 .nil))))) (by decide +kernel)
private theorem p4803876083 : Nat.Prime 4803876083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (79, 1), (1788487, 1)]) (.cons p2 (.cons p17 (.cons p79 (.cons p1788487 .nil)))) (by decide +kernel)
private theorem p4803876113 : Nat.Prime 4803876113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 2), (97, 1), (181, 1), (349, 1)]) (.cons p2 (.cons p7 (.cons p97 (.cons p181 (.cons p349 .nil))))) (by decide +kernel)
private theorem row17326 : Covered 17326 17327 :=
  one (certified_pair (j:=17326) (d:=15) p4803876083 p4803876113 (by decide +kernel))
private theorem p1825391 : Nat.Prime 1825391 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (89, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p89 (.cons p293 .nil))))) (by decide +kernel)
private theorem p3650783 : Nat.Prime 3650783 :=
  certified_prime (a:=5) (f:=[(2, 1), (1825391, 1)]) (.cons p2 (.cons p1825391 .nil)) (by decide +kernel)
private theorem p4804430429 : Nat.Prime 4804430429 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (47, 1), (3650783, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p3650783 .nil)))) (by decide +kernel)
private theorem p35531 : Nat.Prime 35531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p4804430759 : Nat.Prime 4804430759 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (17, 1), (41, 1), (97, 1), (35531, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p97 (.cons p35531 .nil))))) (by decide +kernel)
private theorem row17327 : Covered 17327 17328 :=
  one (certified_pair (j:=17327) (d:=165) p4804430429 p4804430759 (by decide +kernel))
private theorem p4804984801 : Nat.Prime 4804984801 :=
  certified_prime_with_fuel (fuel:=33) (a:=23) (f:=[(2, 5), (3, 6), (5, 2), (7, 1), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p7484401 : Nat.Prime 7484401 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 5), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p4804985443 : Nat.Prime 4804985443 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (107, 1), (7484401, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p7484401 .nil)))) (by decide +kernel)
private theorem row17328 : Covered 17328 17329 :=
  one (certified_pair (j:=17328) (d:=321) p4804984801 p4804985443 (by decide +kernel))
private theorem p267569 : Nat.Prime 267569 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (2389, 1)]) (.cons p2 (.cons p7 (.cons p2389 .nil))) (by decide +kernel)
private theorem p4805539241 : Nat.Prime 4805539241 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (449, 1), (267569, 1)]) (.cons p2 (.cons p5 (.cons p449 (.cons p267569 .nil)))) (by decide +kernel)
private theorem p16057 : Nat.Prime 16057 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (223, 1)]) (.cons p2 (.cons p3 (.cons p223 .nil))) (by decide +kernel)
private theorem p4142707 : Nat.Prime 4142707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (16057, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p16057 .nil)))) (by decide +kernel)
private theorem p2402770061 : Nat.Prime 2402770061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (4142707, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p4142707 .nil)))) (by decide +kernel)
private theorem p4805540123 : Nat.Prime 4805540123 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2402770061, 1)]) (.cons p2 (.cons p2402770061 .nil)) (by decide +kernel)
private theorem row17329 : Covered 17329 17330 :=
  one (certified_pair (j:=17329) (d:=441) p4805539241 p4805540123 (by decide +kernel))
private theorem p24571 : Nat.Prime 24571 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p737131 : Nat.Prime 737131 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (24571, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p24571 .nil)))) (by decide +kernel)
private theorem p4806094121 : Nat.Prime 4806094121 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (163, 1), (737131, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p737131 .nil)))) (by decide +kernel)
private theorem p25903 : Nat.Prime 25903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (1439, 1)]) (.cons p2 (.cons p3 (.cons p1439 .nil))) (by decide +kernel)
private theorem p4806094427 : Nat.Prime 4806094427 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (7, 1), (29, 1), (457, 1), (25903, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p457 (.cons p25903 .nil))))) (by decide +kernel)
private theorem row17330 : Covered 17330 17331 :=
  one (certified_pair (j:=17330) (d:=153) p4806094121 p4806094427 (by decide +kernel))
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p91639 : Nat.Prime 91639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1697, 1)]) (.cons p2 (.cons p3 (.cons p1697 .nil))) (by decide +kernel)
private theorem p4806648829 : Nat.Prime 4806648829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (31, 1), (47, 1), (91639, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p47 (.cons p91639 .nil))))) (by decide +kernel)
private theorem p4806648967 : Nat.Prime 4806648967 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (733, 1), (156131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p733 (.cons p156131 .nil))))) (by decide +kernel)
private theorem row17331 : Covered 17331 17332 :=
  one (certified_pair (j:=17331) (d:=69) p4806648829 p4806648967 (by decide +kernel))
private theorem p3191 : Nat.Prime 3191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p188311 : Nat.Prime 188311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (6277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6277 .nil)))) (by decide +kernel)
private theorem p4807203209 : Nat.Prime 4807203209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (3191, 1), (188311, 1)]) (.cons p2 (.cons p3191 (.cons p188311 .nil))) (by decide +kernel)
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p1043683 : Nat.Prime 1043683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1), (3701, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p3701 .nil)))) (by decide +kernel)
private theorem p4807203899 : Nat.Prime 4807203899 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (47, 1), (1043683, 1)]) (.cons p2 (.cons p7 (.cons p47 (.cons p1043683 .nil)))) (by decide +kernel)
private theorem row17332 : Covered 17332 17333 :=
  one (certified_pair (j:=17332) (d:=345) p4807203209 p4807203899 (by decide +kernel))
private theorem p500287 : Nat.Prime 500287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (199, 1), (419, 1)]) (.cons p2 (.cons p3 (.cons p199 (.cons p419 .nil)))) (by decide +kernel)
private theorem p4807758071 : Nat.Prime 4807758071 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (31, 2), (500287, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p500287 .nil)))) (by decide +kernel)
private theorem p19889 : Nat.Prime 19889 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p159113 : Nat.Prime 159113 :=
  certified_prime (a:=3) (f:=[(2, 3), (19889, 1)]) (.cons p2 (.cons p19889 .nil)) (by decide +kernel)
private theorem p1201939603 : Nat.Prime 1201939603 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1259, 1), (159113, 1)]) (.cons p2 (.cons p3 (.cons p1259 (.cons p159113 .nil)))) (by decide +kernel)
private theorem p4807758413 : Nat.Prime 4807758413 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1201939603, 1)]) (.cons p2 (.cons p1201939603 .nil)) (by decide +kernel)
private theorem row17333 : Covered 17333 17334 :=
  one (certified_pair (j:=17333) (d:=171) p4807758071 p4807758413 (by decide +kernel))
private theorem p4808311591 : Nat.Prime 4808311591 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (113, 1), (1181, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 (.cons p1181 (.cons p1201 .nil)))))) (by decide +kernel)
private theorem p169283 : Nat.Prime 169283 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (1597, 1)]) (.cons p2 (.cons p53 (.cons p1597 .nil))) (by decide +kernel)
private theorem p4808314333 : Nat.Prime 4808314333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (263, 1), (169283, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p169283 .nil)))) (by decide +kernel)
private theorem row17334 : Covered 17334 17335 :=
  one (certified_pair (j:=17334) (d:=1371) p4808311591 p4808314333 (by decide +kernel))
private theorem p2116579 : Nat.Prime 2116579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (5783, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p5783 .nil)))) (by decide +kernel)
private theorem p4808867489 : Nat.Prime 4808867489 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (71, 1), (2116579, 1)]) (.cons p2 (.cons p71 (.cons p2116579 .nil))) (by decide +kernel)
private theorem p32051 : Nat.Prime 32051 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (641, 1)]) (.cons p2 (.cons p5 (.cons p641 .nil))) (by decide +kernel)
private theorem p4808867939 : Nat.Prime 4808867939 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 2), (1531, 1), (32051, 1)]) (.cons p2 (.cons p7 (.cons p1531 (.cons p32051 .nil)))) (by decide +kernel)
private theorem row17335 : Covered 17335 17336 :=
  one (certified_pair (j:=17335) (d:=225) p4808867489 p4808867939 (by decide +kernel))
private theorem p4363 : Nat.Prime 4363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p727 .nil))) (by decide +kernel)
private theorem p66797531 : Nat.Prime 66797531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1531, 1), (4363, 1)]) (.cons p2 (.cons p5 (.cons p1531 (.cons p4363 .nil)))) (by decide +kernel)
private theorem p1202355559 : Nat.Prime 1202355559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (66797531, 1)]) (.cons p2 (.cons p3 (.cons p66797531 .nil))) (by decide +kernel)
private theorem p4809422237 : Nat.Prime 4809422237 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1202355559, 1)]) (.cons p2 (.cons p1202355559 .nil)) (by decide +kernel)
private theorem p67531 : Nat.Prime 67531 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2251 .nil)))) (by decide +kernel)
private theorem p4809422759 : Nat.Prime 4809422759 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (7, 1), (5087, 1), (67531, 1)]) (.cons p2 (.cons p7 (.cons p5087 (.cons p67531 .nil)))) (by decide +kernel)
private theorem row17336 : Covered 17336 17337 :=
  one (certified_pair (j:=17336) (d:=261) p4809422237 p4809422759 (by decide +kernel))
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p6173 : Nat.Prime 6173 :=
  certified_prime (a:=2) (f:=[(2, 2), (1543, 1)]) (.cons p2 (.cons p1543 .nil)) (by decide +kernel)
private theorem p4809976909 : Nat.Prime 4809976909 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (5903, 1), (6173, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5903 (.cons p6173 .nil))))) (by decide +kernel)
private theorem p4809977719 : Nat.Prime 4809977719 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (19, 2), (23, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 (.cons p23 (.cons p1061 .nil))))))) (by decide +kernel)
private theorem row17337 : Covered 17337 17338 :=
  one (certified_pair (j:=17337) (d:=405) p4809976909 p4809977719 (by decide +kernel))
private theorem p75164561 : Nat.Prime 75164561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (271, 1), (3467, 1)]) (.cons p2 (.cons p5 (.cons p271 (.cons p3467 .nil)))) (by decide +kernel)
private theorem p2405265953 : Nat.Prime 2405265953 :=
  certified_prime (a:=3) (f:=[(2, 5), (75164561, 1)]) (.cons p2 (.cons p75164561 .nil)) (by decide +kernel)
private theorem p4810531907 : Nat.Prime 4810531907 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2405265953, 1)]) (.cons p2 (.cons p2405265953 .nil)) (by decide +kernel)
private theorem p98641 : Nat.Prime 98641 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p591847 : Nat.Prime 591847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (98641, 1)]) (.cons p2 (.cons p3 (.cons p98641 .nil))) (by decide +kernel)
private theorem p4810532417 : Nat.Prime 4810532417 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 6), (127, 1), (591847, 1)]) (.cons p2 (.cons p127 (.cons p591847 .nil))) (by decide +kernel)
private theorem row17338 : Covered 17338 17339 :=
  one (certified_pair (j:=17338) (d:=255) p4810531907 p4810532417 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p19429 : Nat.Prime 19429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p1619 .nil))) (by decide +kernel)
private theorem p4811086697 : Nat.Prime 4811086697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (13, 1), (2381, 1), (19429, 1)]) (.cons p2 (.cons p13 (.cons p2381 (.cons p19429 .nil)))) (by decide +kernel)
private theorem p7043 : Nat.Prime 7043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p503 .nil))) (by decide +kernel)
private theorem p4811087387 : Nat.Prime 4811087387 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (59, 1), (827, 1), (7043, 1)]) (.cons p2 (.cons p7 (.cons p59 (.cons p827 (.cons p7043 .nil))))) (by decide +kernel)
private theorem row17339 : Covered 17339 17340 :=
  one (certified_pair (j:=17339) (d:=345) p4811086697 p4811087387 (by decide +kernel))
private theorem p1758641 : Nat.Prime 1758641 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (13, 1), (19, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p89 .nil))))) (by decide +kernel)
private theorem p4811641777 : Nat.Prime 4811641777 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 4), (3, 2), (19, 1), (1758641, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1758641 .nil)))) (by decide +kernel)
private theorem p160388071 : Nat.Prime 160388071 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (53, 1), (149, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p149 (.cons p677 .nil)))))) (by decide +kernel)
private theorem p4811642131 : Nat.Prime 4811642131 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (160388071, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p160388071 .nil)))) (by decide +kernel)
private theorem row17340 : Covered 17340 17341 :=
  one (certified_pair (j:=17340) (d:=177) p4811641777 p4811642131 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p9733 : Nat.Prime 9733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (811, 1)]) (.cons p2 (.cons p3 (.cons p811 .nil))) (by decide +kernel)
private theorem p38933 : Nat.Prime 38933 :=
  certified_prime (a:=2) (f:=[(2, 2), (9733, 1)]) (.cons p2 (.cons p9733 .nil)) (by decide +kernel)
private theorem p4812196667 : Nat.Prime 4812196667 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (2687, 1), (38933, 1)]) (.cons p2 (.cons p23 (.cons p2687 (.cons p38933 .nil)))) (by decide +kernel)
private theorem p20742229 : Nat.Prime 20742229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (23, 1), (41, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p23 (.cons p41 (.cons p47 .nil)))))) (by decide +kernel)
private theorem p4812197129 : Nat.Prime 4812197129 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (29, 1), (20742229, 1)]) (.cons p2 (.cons p29 (.cons p20742229 .nil))) (by decide +kernel)
private theorem row17341 : Covered 17341 17342 :=
  one (certified_pair (j:=17341) (d:=231) p4812196667 p4812197129 (by decide +kernel))
private theorem p4812751469 : Nat.Prime 4812751469 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (881, 1), (5273, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p881 (.cons p5273 .nil))))) (by decide +kernel)
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p25411 : Nat.Prime 25411 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p457399 : Nat.Prime 457399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (25411, 1)]) (.cons p2 (.cons p3 (.cons p25411 .nil))) (by decide +kernel)
private theorem p4812752279 : Nat.Prime 4812752279 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5261, 1), (457399, 1)]) (.cons p2 (.cons p5261 (.cons p457399 .nil))) (by decide +kernel)
private theorem row17342 : Covered 17342 17343 :=
  one (certified_pair (j:=17342) (d:=405) p4812751469 p4812752279 (by decide +kernel))
private theorem p26839 : Nat.Prime 26839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p13151111 : Nat.Prime 13151111 :=
  certified_prime (a:=28) (f:=[(2, 1), (5, 1), (7, 2), (26839, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p26839 .nil)))) (by decide +kernel)
private theorem p4813306627 : Nat.Prime 4813306627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (61, 1), (13151111, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p13151111 .nil)))) (by decide +kernel)
private theorem p4813307137 : Nat.Prime 4813307137 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 8), (3, 2), (11, 1), (179, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p179 (.cons p1061 .nil))))) (by decide +kernel)
private theorem row17343 : Covered 17343 17344 :=
  one (certified_pair (j:=17343) (d:=255) p4813306627 p4813307137 (by decide +kernel))
private theorem p4813861883 : Nat.Prime 4813861883 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 1), (181, 1), (659, 1), (1187, 1)]) (.cons p2 (.cons p17 (.cons p181 (.cons p659 (.cons p1187 .nil))))) (by decide +kernel)
private theorem p14821 : Nat.Prime 14821 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p4149881 : Nat.Prime 4149881 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (14821, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p14821 .nil)))) (by decide +kernel)
private theorem p4813861961 : Nat.Prime 4813861961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (5, 1), (29, 1), (4149881, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p4149881 .nil)))) (by decide +kernel)
private theorem row17344 : Covered 17344 17345 :=
  one (certified_pair (j:=17344) (d:=39) p4813861883 p4813861961 (by decide +kernel))
private theorem p511519 : Nat.Prime 511519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (19, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p641 .nil))))) (by decide +kernel)
private theorem p4814416829 : Nat.Prime 4814416829 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (181, 1), (511519, 1)]) (.cons p2 (.cons p13 (.cons p181 (.cons p511519 .nil)))) (by decide +kernel)
private theorem p29002513 : Nat.Prime 29002513 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 2), (11, 1), (19, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p4814417159 : Nat.Prime 4814417159 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 1), (83, 1), (29002513, 1)]) (.cons p2 (.cons p83 (.cons p29002513 .nil))) (by decide +kernel)
private theorem row17345 : Covered 17345 17346 :=
  one (certified_pair (j:=17345) (d:=165) p4814416829 p4814417159 (by decide +kernel))
private theorem p24091 : Nat.Prime 24091 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 .nil))))) (by decide +kernel)
private theorem p3331 : Nat.Prime 3331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p33311 : Nat.Prime 33311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (3331, 1)]) (.cons p2 (.cons p5 (.cons p3331 .nil))) (by decide +kernel)
private theorem p4814971807 : Nat.Prime 4814971807 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (24091, 1), (33311, 1)]) (.cons p2 (.cons p3 (.cons p24091 (.cons p33311 .nil)))) (by decide +kernel)
private theorem p40177 : Nat.Prime 40177 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p4814972389 : Nat.Prime 4814972389 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 2), (3, 2), (3329, 1), (40177, 1)]) (.cons p2 (.cons p3 (.cons p3329 (.cons p40177 .nil)))) (by decide +kernel)
private theorem row17346 : Covered 17346 17347 :=
  one (certified_pair (j:=17346) (d:=291) p4814971807 p4814972389 (by decide +kernel))
private theorem p60017 : Nat.Prime 60017 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 2), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1560443 : Nat.Prime 1560443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (60017, 1)]) (.cons p2 (.cons p13 (.cons p60017 .nil))) (by decide +kernel)
private theorem p4815527099 : Nat.Prime 4815527099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1543, 1), (1560443, 1)]) (.cons p2 (.cons p1543 (.cons p1560443 .nil))) (by decide +kernel)
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p79939 : Nat.Prime 79939 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4441, 1)]) (.cons p2 (.cons p3 (.cons p4441 .nil))) (by decide +kernel)
private theorem p2398171 : Nat.Prime 2398171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79939, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79939 .nil)))) (by decide +kernel)
private theorem p4815527369 : Nat.Prime 4815527369 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (251, 1), (2398171, 1)]) (.cons p2 (.cons p251 (.cons p2398171 .nil))) (by decide +kernel)
private theorem row17347 : Covered 17347 17348 :=
  one (certified_pair (j:=17347) (d:=135) p4815527099 p4815527369 (by decide +kernel))
private theorem p4816082321 : Nat.Prime 4816082321 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (7, 1), (17, 1), (521, 1), (971, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p521 (.cons p971 .nil)))))) (by decide +kernel)
private theorem p62827 : Nat.Prime 62827 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p283 .nil)))) (by decide +kernel)
private theorem p376963 : Nat.Prime 376963 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (62827, 1)]) (.cons p2 (.cons p3 (.cons p62827 .nil))) (by decide +kernel)
private theorem p1507853 : Nat.Prime 1507853 :=
  certified_prime (a:=2) (f:=[(2, 2), (376963, 1)]) (.cons p2 (.cons p376963 .nil)) (by decide +kernel)
private theorem p4816082483 : Nat.Prime 4816082483 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1597, 1), (1507853, 1)]) (.cons p2 (.cons p1597 (.cons p1507853 .nil))) (by decide +kernel)
private theorem row17348 : Covered 17348 17349 :=
  one (certified_pair (j:=17348) (d:=81) p4816082321 p4816082483 (by decide +kernel))
private theorem p253081 : Nat.Prime 253081 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem p4816637593 : Nat.Prime 4816637593 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (61, 1), (253081, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p61 (.cons p253081 .nil))))) (by decide +kernel)
private theorem p896953 : Nat.Prime 896953 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (19, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p281 .nil))))) (by decide +kernel)
private theorem p4816637611 : Nat.Prime 4816637611 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (179, 1), (896953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 (.cons p896953 .nil))))) (by decide +kernel)
private theorem row17349 : Covered 17349 17350 :=
  one (certified_pair (j:=17349) (d:=9) p4816637593 p4816637611 (by decide +kernel))
private theorem p677333 : Nat.Prime 677333 :=
  certified_prime (a:=2) (f:=[(2, 2), (313, 1), (541, 1)]) (.cons p2 (.cons p313 (.cons p541 .nil))) (by decide +kernel)
private theorem p4817192297 : Nat.Prime 4817192297 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (7, 1), (127, 1), (677333, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p677333 .nil)))) (by decide +kernel)
private theorem p1904029 : Nat.Prime 1904029 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 1), (19, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p1193 .nil))))) (by decide +kernel)
private theorem p4817193371 : Nat.Prime 4817193371 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (11, 1), (23, 1), (1904029, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p1904029 .nil))))) (by decide +kernel)
private theorem row17350 : Covered 17350 17351 :=
  one (certified_pair (j:=17350) (d:=537) p4817192297 p4817193371 (by decide +kernel))
private theorem p542539 : Nat.Prime 542539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (17, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p197 .nil)))) (by decide +kernel)
private theorem p5425391 : Nat.Prime 5425391 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (542539, 1)]) (.cons p2 (.cons p5 (.cons p542539 .nil))) (by decide +kernel)
private theorem p32552347 : Nat.Prime 32552347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5425391, 1)]) (.cons p2 (.cons p3 (.cons p5425391 .nil))) (by decide +kernel)
private theorem p4817747357 : Nat.Prime 4817747357 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (37, 1), (32552347, 1)]) (.cons p2 (.cons p37 (.cons p32552347 .nil))) (by decide +kernel)
private theorem p70001 : Nat.Prime 70001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 4), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p344124917 : Nat.Prime 344124917 :=
  certified_prime (a:=2) (f:=[(2, 2), (1229, 1), (70001, 1)]) (.cons p2 (.cons p1229 (.cons p70001 .nil))) (by decide +kernel)
private theorem p4817748839 : Nat.Prime 4817748839 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (344124917, 1)]) (.cons p2 (.cons p7 (.cons p344124917 .nil))) (by decide +kernel)
private theorem row17351 : Covered 17351 17352 :=
  one (certified_pair (j:=17351) (d:=741) p4817747357 p4817748839 (by decide +kernel))
private theorem p69151 : Nat.Prime 69151 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (461, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p461 .nil)))) (by decide +kernel)
private theorem p4818303379 : Nat.Prime 4818303379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (79, 1), (69151, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 (.cons p69151 .nil))))) (by decide +kernel)
private theorem p100381321 : Nat.Prime 100381321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (89, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p89 (.cons p241 .nil)))))) (by decide +kernel)
private theorem p4818303409 : Nat.Prime 4818303409 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 4), (3, 1), (100381321, 1)]) (.cons p2 (.cons p3 (.cons p100381321 .nil))) (by decide +kernel)
private theorem row17352 : Covered 17352 17353 :=
  one (certified_pair (j:=17352) (d:=15) p4818303379 p4818303409 (by decide +kernel))
private theorem p226663 : Nat.Prime 226663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p2266631 : Nat.Prime 2266631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (226663, 1)]) (.cons p2 (.cons p5 (.cons p226663 .nil))) (by decide +kernel)
private theorem p4818857507 : Nat.Prime 4818857507 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1063, 1), (2266631, 1)]) (.cons p2 (.cons p1063 (.cons p2266631 .nil))) (by decide +kernel)
private theorem p4817 : Nat.Prime 4817 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p43 .nil))) (by decide +kernel)
private theorem p472067 : Nat.Prime 472067 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (4817, 1)]) (.cons p2 (.cons p7 (.cons p4817 .nil))) (by decide +kernel)
private theorem p4818859937 : Nat.Prime 4818859937 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (11, 1), (29, 1), (472067, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p472067 .nil)))) (by decide +kernel)
private theorem row17353 : Covered 17353 17354 :=
  one (certified_pair (j:=17353) (d:=1215) p4818857507 p4818859937 (by decide +kernel))
private theorem p3691 : Nat.Prime 3691 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p15546493 : Nat.Prime 15546493 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (13, 1), (3691, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3691 .nil)))) (by decide +kernel)
private theorem p4819412831 : Nat.Prime 4819412831 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (31, 1), (15546493, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p15546493 .nil)))) (by decide +kernel)
private theorem p6731027 : Nat.Prime 6731027 :=
  certified_prime (a:=2) (f:=[(2, 1), (659, 1), (5107, 1)]) (.cons p2 (.cons p659 (.cons p5107 .nil))) (by decide +kernel)
private theorem p4819415333 : Nat.Prime 4819415333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (179, 1), (6731027, 1)]) (.cons p2 (.cons p179 (.cons p6731027 .nil))) (by decide +kernel)
private theorem row17354 : Covered 17354 17355 :=
  one (certified_pair (j:=17354) (d:=1251) p4819412831 p4819415333 (by decide +kernel))
private theorem p430739 : Nat.Prime 430739 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 1), (11, 1), (2797, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p2797 .nil)))) (by decide +kernel)
private theorem p4819969411 : Nat.Prime 4819969411 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (373, 1), (430739, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p373 (.cons p430739 .nil))))) (by decide +kernel)
private theorem p28789 : Nat.Prime 28789 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (2399, 1)]) (.cons p2 (.cons p3 (.cons p2399 .nil))) (by decide +kernel)
private theorem p4819969537 : Nat.Prime 4819969537 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 9), (3, 1), (109, 1), (28789, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p28789 .nil)))) (by decide +kernel)
private theorem row17355 : Covered 17355 17356 :=
  one (certified_pair (j:=17355) (d:=63) p4819969411 p4819969537 (by decide +kernel))
private theorem p202339 : Nat.Prime 202339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (1249, 1)]) (.cons p2 (.cons p3 (.cons p1249 .nil))) (by decide +kernel)
private theorem p4820524337 : Nat.Prime 4820524337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (1489, 1), (202339, 1)]) (.cons p2 (.cons p1489 (.cons p202339 .nil))) (by decide +kernel)
private theorem p62627 : Nat.Prime 62627 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1), (181, 1)]) (.cons p2 (.cons p173 (.cons p181 .nil))) (by decide +kernel)
private theorem p344323247 : Nat.Prime 344323247 :=
  certified_prime (a:=5) (f:=[(2, 1), (2749, 1), (62627, 1)]) (.cons p2 (.cons p2749 (.cons p62627 .nil))) (by decide +kernel)
private theorem p4820525459 : Nat.Prime 4820525459 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (344323247, 1)]) (.cons p2 (.cons p7 (.cons p344323247 .nil))) (by decide +kernel)
private theorem row17356 : Covered 17356 17357 :=
  one (certified_pair (j:=17356) (d:=561) p4820524337 p4820525459 (by decide +kernel))
private theorem p8233 : Nat.Prime 8233 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 3)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p4821080141 : Nat.Prime 4821080141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1), (67, 1), (8233, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p67 (.cons p8233 .nil)))))) (by decide +kernel)
private theorem p4783 : Nat.Prime 4783 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p797 .nil))) (by decide +kernel)
private theorem p105227 : Nat.Prime 105227 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (4783, 1)]) (.cons p2 (.cons p11 (.cons p4783 .nil))) (by decide +kernel)
private theorem p14521327 : Nat.Prime 14521327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (105227, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p105227 .nil)))) (by decide +kernel)
private theorem p2410540283 : Nat.Prime 2410540283 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (14521327, 1)]) (.cons p2 (.cons p83 (.cons p14521327 .nil))) (by decide +kernel)
private theorem p4821080567 : Nat.Prime 4821080567 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2410540283, 1)]) (.cons p2 (.cons p2410540283 .nil)) (by decide +kernel)
private theorem row17357 : Covered 17357 17358 :=
  one (certified_pair (j:=17357) (d:=213) p4821080141 p4821080567 (by decide +kernel))
private theorem p116803 : Nat.Prime 116803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p1168031 : Nat.Prime 1168031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (116803, 1)]) (.cons p2 (.cons p5 (.cons p116803 .nil))) (by decide +kernel)
private theorem p2336063 : Nat.Prime 2336063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1168031, 1)]) (.cons p2 (.cons p1168031 .nil)) (by decide +kernel)
private theorem p200901419 : Nat.Prime 200901419 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (2336063, 1)]) (.cons p2 (.cons p43 (.cons p2336063 .nil))) (by decide +kernel)
private theorem p4821634057 : Nat.Prime 4821634057 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (200901419, 1)]) (.cons p2 (.cons p3 (.cons p200901419 .nil))) (by decide +kernel)
private theorem p20605289 : Nat.Prime 20605289 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (41, 1), (5711, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p5711 .nil)))) (by decide +kernel)
private theorem p4821637627 : Nat.Prime 4821637627 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (13, 1), (20605289, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p20605289 .nil)))) (by decide +kernel)
private theorem row17358 : Covered 17358 17359 :=
  one (certified_pair (j:=17358) (d:=1785) p4821634057 p4821637627 (by decide +kernel))
private theorem p2183963 : Nat.Prime 2183963 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (2683, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p2683 .nil)))) (by decide +kernel)
private theorem p200924597 : Nat.Prime 200924597 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (2183963, 1)]) (.cons p2 (.cons p23 (.cons p2183963 .nil))) (by decide +kernel)
private theorem p1205547583 : Nat.Prime 1205547583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (200924597, 1)]) (.cons p2 (.cons p3 (.cons p200924597 .nil))) (by decide +kernel)
private theorem p4822190333 : Nat.Prime 4822190333 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1205547583, 1)]) (.cons p2 (.cons p1205547583 .nil)) (by decide +kernel)
private theorem p83617 : Nat.Prime 83617 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p4822192391 : Nat.Prime 4822192391 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (73, 1), (79, 1), (83617, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p79 (.cons p83617 .nil))))) (by decide +kernel)
private theorem row17359 : Covered 17359 17360 :=
  one (certified_pair (j:=17359) (d:=1029) p4822190333 p4822192391 (by decide +kernel))
private theorem p1233439 : Nat.Prime 1233439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p241 (.cons p853 .nil)))) (by decide +kernel)
private theorem p4822746491 : Nat.Prime 4822746491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (23, 1), (1233439, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 (.cons p1233439 .nil))))) (by decide +kernel)
private theorem p4822747337 : Nat.Prime 4822747337 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (11, 2), (73, 1), (139, 1), (491, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p139 (.cons p491 .nil))))) (by decide +kernel)
private theorem row17360 : Covered 17360 17361 :=
  one (certified_pair (j:=17360) (d:=423) p4822746491 p4822747337 (by decide +kernel))
private theorem p15991 : Nat.Prime 15991 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p41 .nil))))) (by decide +kernel)
private theorem p4823301367 : Nat.Prime 4823301367 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 2), (13, 1), (1289, 1), (15991, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1289 (.cons p15991 .nil))))) (by decide +kernel)
private theorem p4823303629 : Nat.Prime 4823303629 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (107, 1), (109, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p107 (.cons p109 (.cons p241 .nil))))))) (by decide +kernel)
private theorem row17361 : Covered 17361 17362 :=
  one (certified_pair (j:=17361) (d:=1131) p4823301367 p4823303629 (by decide +kernel))
private theorem p97847 : Nat.Prime 97847 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p241 .nil)))) (by decide +kernel)
private theorem p4892351 : Nat.Prime 4892351 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (97847, 1)]) (.cons p2 (.cons p5 (.cons p97847 .nil))) (by decide +kernel)
private theorem p4823858087 : Nat.Prime 4823858087 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (17, 1), (29, 1), (4892351, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p4892351 .nil)))) (by decide +kernel)
private theorem p9151 : Nat.Prime 9151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p26357 : Nat.Prime 26357 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (599, 1)]) (.cons p2 (.cons p11 (.cons p599 .nil))) (by decide +kernel)
private theorem p4823858141 : Nat.Prime 4823858141 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (9151, 1), (26357, 1)]) (.cons p2 (.cons p5 (.cons p9151 (.cons p26357 .nil)))) (by decide +kernel)
private theorem row17362 : Covered 17362 17363 :=
  one (certified_pair (j:=17362) (d:=27) p4823858087 p4823858141 (by decide +kernel))
private theorem p105613 : Nat.Prime 105613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p677 .nil)))) (by decide +kernel)
private theorem p422453 : Nat.Prime 422453 :=
  certified_prime (a:=2) (f:=[(2, 2), (105613, 1)]) (.cons p2 (.cons p105613 .nil)) (by decide +kernel)
private theorem p4824413261 : Nat.Prime 4824413261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (571, 1), (422453, 1)]) (.cons p2 (.cons p5 (.cons p571 (.cons p422453 .nil)))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p1249201 : Nat.Prime 1249201 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (5, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p347 .nil)))) (by decide +kernel)
private theorem p4824414263 : Nat.Prime 4824414263 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (1931, 1), (1249201, 1)]) (.cons p2 (.cons p1931 (.cons p1249201 .nil))) (by decide +kernel)
private theorem row17363 : Covered 17363 17364 :=
  one (certified_pair (j:=17363) (d:=501) p4824413261 p4824414263 (by decide +kernel))
private theorem p471649 : Nat.Prime 471649 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (17, 3)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4824969271 : Nat.Prime 4824969271 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (31, 1), (471649, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p31 (.cons p471649 .nil)))))) (by decide +kernel)
private theorem p4844347 : Nat.Prime 4844347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (173, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p173 (.cons p359 .nil))))) (by decide +kernel)
private theorem p4824969613 : Nat.Prime 4824969613 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (83, 1), (4844347, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p4844347 .nil)))) (by decide +kernel)
private theorem row17364 : Covered 17364 17365 :=
  one (certified_pair (j:=17364) (d:=171) p4824969271 p4824969613 (by decide +kernel))
private theorem p925849 : Nat.Prime 925849 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (7, 1), (11, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p167 .nil))))) (by decide +kernel)
private theorem p4825524989 : Nat.Prime 4825524989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (1303, 1), (925849, 1)]) (.cons p2 (.cons p1303 (.cons p925849 .nil))) (by decide +kernel)
private theorem p4825525319 : Nat.Prime 4825525319 :=
  certified_prime_with_fuel (fuel:=33) (a:=31) (f:=[(2, 1), (179, 1), (3329, 1), (4049, 1)]) (.cons p2 (.cons p179 (.cons p3329 (.cons p4049 .nil)))) (by decide +kernel)
private theorem row17365 : Covered 17365 17366 :=
  one (certified_pair (j:=17365) (d:=165) p4825524989 p4825525319 (by decide +kernel))
private theorem p40898989 : Nat.Prime 40898989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (281, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p281 (.cons p311 .nil))))) (by decide +kernel)
private theorem p4826080703 : Nat.Prime 4826080703 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (59, 1), (40898989, 1)]) (.cons p2 (.cons p59 (.cons p40898989 .nil))) (by decide +kernel)
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p210967 : Nat.Prime 210967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (5023, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5023 .nil)))) (by decide +kernel)
private theorem p4826081093 : Nat.Prime 4826081093 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (43, 1), (210967, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p43 (.cons p210967 .nil))))) (by decide +kernel)
private theorem row17366 : Covered 17366 17367 :=
  one (certified_pair (j:=17366) (d:=195) p4826080703 p4826081093 (by decide +kernel))
private theorem p120371 : Nat.Prime 120371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12037, 1)]) (.cons p2 (.cons p5 (.cons p12037 .nil))) (by decide +kernel)
private theorem p4826636359 : Nat.Prime 4826636359 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (41, 1), (163, 1), (120371, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p163 (.cons p120371 .nil))))) (by decide +kernel)
private theorem p8557867 : Nat.Prime 8557867 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (19, 2), (439, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p439 .nil)))) (by decide +kernel)
private theorem p4826636989 : Nat.Prime 4826636989 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (8557867, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p8557867 .nil)))) (by decide +kernel)
private theorem row17367 : Covered 17367 17368 :=
  one (certified_pair (j:=17367) (d:=315) p4826636359 p4826636989 (by decide +kernel))
private theorem p108301 : Nat.Prime 108301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (19, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p4827192173 : Nat.Prime 4827192173 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (1013, 1), (108301, 1)]) (.cons p2 (.cons p11 (.cons p1013 (.cons p108301 .nil)))) (by decide +kernel)
private theorem p4827192791 : Nat.Prime 4827192791 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1), (677, 1), (2753, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 (.cons p677 (.cons p2753 .nil)))))) (by decide +kernel)
private theorem row17368 : Covered 17368 17369 :=
  one (certified_pair (j:=17368) (d:=309) p4827192173 p4827192791 (by decide +kernel))
private theorem p204427 : Nat.Prime 204427 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (41, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p277 .nil)))) (by decide +kernel)
private theorem p150867127 : Nat.Prime 150867127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1), (204427, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p204427 .nil)))) (by decide +kernel)
private theorem p2413874033 : Nat.Prime 2413874033 :=
  certified_prime (a:=3) (f:=[(2, 4), (150867127, 1)]) (.cons p2 (.cons p150867127 .nil)) (by decide +kernel)
private theorem p4827748067 : Nat.Prime 4827748067 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (2413874033, 1)]) (.cons p2 (.cons p2413874033 .nil)) (by decide +kernel)
private theorem p2087 : Nat.Prime 2087 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p7 (.cons p149 .nil))) (by decide +kernel)
private theorem p4827748577 : Nat.Prime 4827748577 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (7, 1), (23, 1), (449, 1), (2087, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p449 (.cons p2087 .nil))))) (by decide +kernel)
private theorem row17369 : Covered 17369 17370 :=
  one (certified_pair (j:=17369) (d:=255) p4827748067 p4827748577 (by decide +kernel))
private theorem p28603 : Nat.Prime 28603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p227 .nil)))) (by decide +kernel)
private theorem p1544563 : Nat.Prime 1544563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (28603, 1)]) (.cons p2 (.cons p3 (.cons p28603 .nil))) (by decide +kernel)
private theorem p4828303939 : Nat.Prime 4828303939 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (521, 1), (1544563, 1)]) (.cons p2 (.cons p3 (.cons p521 (.cons p1544563 .nil)))) (by decide +kernel)
private theorem p4828304449 : Nat.Prime 4828304449 :=
  certified_prime_with_fuel (fuel:=33) (a:=14) (f:=[(2, 6), (3, 2), (11, 1), (71, 1), (10733, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 (.cons p10733 .nil))))) (by decide +kernel)
private theorem row17370 : Covered 17370 17371 :=
  one (certified_pair (j:=17370) (d:=255) p4828303939 p4828304449 (by decide +kernel))
private theorem p427787 : Nat.Prime 427787 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (1999, 1)]) (.cons p2 (.cons p107 (.cons p1999 .nil))) (by decide +kernel)
private theorem p4828859657 : Nat.Prime 4828859657 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (17, 1), (83, 1), (427787, 1)]) (.cons p2 (.cons p17 (.cons p83 (.cons p427787 .nil)))) (by decide +kernel)
private theorem p5939 : Nat.Prime 5939 :=
  certified_prime (a:=2) (f:=[(2, 1), (2969, 1)]) (.cons p2 (.cons p2969 .nil)) (by decide +kernel)
private theorem p2221187 : Nat.Prime 2221187 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (5939, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p5939 .nil)))) (by decide +kernel)
private theorem p4828860539 : Nat.Prime 4828860539 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (1087, 1), (2221187, 1)]) (.cons p2 (.cons p1087 (.cons p2221187 .nil))) (by decide +kernel)
private theorem row17371 : Covered 17371 17372 :=
  one (certified_pair (j:=17371) (d:=441) p4828859657 p4828860539 (by decide +kernel))
private theorem p45497 : Nat.Prime 45497 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4829415557 : Nat.Prime 4829415557 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 2), (7, 1), (17, 1), (223, 1), (45497, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p223 (.cons p45497 .nil))))) (by decide +kernel)
private theorem p482941651 : Nat.Prime 482941651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (1601, 1), (2011, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1601 (.cons p2011 .nil))))) (by decide +kernel)
private theorem p4829416511 : Nat.Prime 4829416511 :=
  certified_prime_with_fuel (fuel:=33) (a:=19) (f:=[(2, 1), (5, 1), (482941651, 1)]) (.cons p2 (.cons p5 (.cons p482941651 .nil))) (by decide +kernel)
private theorem row17372 : Covered 17372 17373 :=
  one (certified_pair (j:=17372) (d:=477) p4829415557 p4829416511 (by decide +kernel))
private theorem p13411 : Nat.Prime 13411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 .nil)))) (by decide +kernel)
private theorem p4829971651 : Nat.Prime 4829971651 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 4), (13411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13411 .nil))))) (by decide +kernel)
private theorem p9161 : Nat.Prime 9161 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (229, 1)]) (.cons p2 (.cons p5 (.cons p229 .nil))) (by decide +kernel)
private theorem p4829972353 : Nat.Prime 4829972353 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 7), (3, 1), (1373, 1), (9161, 1)]) (.cons p2 (.cons p3 (.cons p1373 (.cons p9161 .nil)))) (by decide +kernel)
private theorem row17373 : Covered 17373 17374 :=
  one (certified_pair (j:=17373) (d:=351) p4829971651 p4829972353 (by decide +kernel))
private theorem p148723 : Nat.Prime 148723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3541 .nil)))) (by decide +kernel)
private theorem p1487231 : Nat.Prime 1487231 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (148723, 1)]) (.cons p2 (.cons p5 (.cons p148723 .nil))) (by decide +kernel)
private theorem p2974463 : Nat.Prime 2974463 :=
  certified_prime (a:=5) (f:=[(2, 1), (1487231, 1)]) (.cons p2 (.cons p1487231 .nil)) (by decide +kernel)
private theorem p345037709 : Nat.Prime 345037709 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (2974463, 1)]) (.cons p2 (.cons p29 (.cons p2974463 .nil))) (by decide +kernel)
private theorem p4830527927 : Nat.Prime 4830527927 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (345037709, 1)]) (.cons p2 (.cons p7 (.cons p345037709 .nil))) (by decide +kernel)
private theorem p13723091 : Nat.Prime 13723091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (79, 1), (599, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p79 (.cons p599 .nil))))) (by decide +kernel)
private theorem p109784729 : Nat.Prime 109784729 :=
  certified_prime (a:=3) (f:=[(2, 3), (13723091, 1)]) (.cons p2 (.cons p13723091 .nil)) (by decide +kernel)
private theorem p4830528077 : Nat.Prime 4830528077 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (11, 1), (109784729, 1)]) (.cons p2 (.cons p11 (.cons p109784729 .nil))) (by decide +kernel)
private theorem row17374 : Covered 17374 17375 :=
  one (certified_pair (j:=17374) (d:=75) p4830527927 p4830528077 (by decide +kernel))
private theorem p4831084007 : Nat.Prime 4831084007 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (2351, 1), (3967, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p2351 (.cons p3967 .nil))))) (by decide +kernel)
private theorem p21959473 : Nat.Prime 21959473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1), (5791, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p5791 .nil)))) (by decide +kernel)
private theorem p4831084061 : Nat.Prime 4831084061 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (21959473, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p21959473 .nil)))) (by decide +kernel)
private theorem row17375 : Covered 17375 17376 :=
  one (certified_pair (j:=17375) (d:=27) p4831084007 p4831084061 (by decide +kernel))
private theorem p58921 : Nat.Prime 58921 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (491, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p491 .nil)))) (by decide +kernel)
private theorem p4831639843 : Nat.Prime 4831639843 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (173, 1), (58921, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p173 (.cons p58921 .nil))))) (by decide +kernel)
private theorem p4831640353 : Nat.Prime 4831640353 :=
  certified_prime_with_fuel (fuel:=33) (a:=13) (f:=[(2, 5), (3, 2), (7, 1), (11, 2), (29, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p683 .nil)))))) (by decide +kernel)
private theorem row17376 : Covered 17376 17377 :=
  one (certified_pair (j:=17376) (d:=255) p4831639843 p4831640353 (by decide +kernel))
private theorem p4832196179 : Nat.Prime 4832196179 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (17, 2), (23, 1), (103, 1), (3529, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p103 (.cons p3529 .nil))))) (by decide +kernel)
private theorem p1003363 : Nat.Prime 1003363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (43, 1), (3889, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p3889 .nil)))) (by decide +kernel)
private theorem p4832196209 : Nat.Prime 4832196209 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (43, 1), (1003363, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p1003363 .nil)))) (by decide +kernel)
private theorem row17377 : Covered 17377 17378 :=
  one (certified_pair (j:=17377) (d:=15) p4832196179 p4832196209 (by decide +kernel))
private theorem p3613 : Nat.Prime 3613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1987151 : Nat.Prime 1987151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (11, 1), (3613, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3613 .nil)))) (by decide +kernel)
private theorem p4832751233 : Nat.Prime 4832751233 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (19, 1), (1987151, 1)]) (.cons p2 (.cons p19 (.cons p1987151 .nil))) (by decide +kernel)
private theorem p483275341 : Nat.Prime 483275341 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (89, 1), (97, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 (.cons p97 (.cons p311 .nil)))))) (by decide +kernel)
private theorem p4832753411 : Nat.Prime 4832753411 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (483275341, 1)]) (.cons p2 (.cons p5 (.cons p483275341 .nil))) (by decide +kernel)
private theorem row17378 : Covered 17378 17379 :=
  one (certified_pair (j:=17378) (d:=1089) p4832751233 p4832753411 (by decide +kernel))
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p4833308203 : Nat.Prime 4833308203 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (2803, 1), (4871, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p2803 (.cons p4871 .nil))))) (by decide +kernel)
private theorem p3803 : Nat.Prime 3803 :=
  certified_prime (a:=2) (f:=[(2, 1), (1901, 1)]) (.cons p2 (.cons p1901 .nil)) (by decide +kernel)
private theorem p4833308761 : Nat.Prime 4833308761 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1), (89, 1), (3803, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p89 (.cons p3803 .nil))))))) (by decide +kernel)
private theorem row17379 : Covered 17379 17380 :=
  one (certified_pair (j:=17379) (d:=279) p4833308203 p4833308761 (by decide +kernel))
private theorem p4833864491 : Nat.Prime 4833864491 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (13, 1), (17, 1), (193, 1), (1619, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 (.cons p17 (.cons p193 (.cons p1619 .nil))))))) (by decide +kernel)
private theorem p43649 : Nat.Prime 43649 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p4833864857 : Nat.Prime 4833864857 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (109, 1), (127, 1), (43649, 1)]) (.cons p2 (.cons p109 (.cons p127 (.cons p43649 .nil)))) (by decide +kernel)
private theorem row17380 : Covered 17380 17381 :=
  one (certified_pair (j:=17380) (d:=183) p4833864491 p4833864857 (by decide +kernel))
private theorem p271841 : Nat.Prime 271841 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (1699, 1)]) (.cons p2 (.cons p5 (.cons p1699 .nil))) (by decide +kernel)
private theorem p92969623 : Nat.Prime 92969623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (271841, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p271841 .nil)))) (by decide +kernel)
private theorem p4834420397 : Nat.Prime 4834420397 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (13, 1), (92969623, 1)]) (.cons p2 (.cons p13 (.cons p92969623 .nil))) (by decide +kernel)
private theorem p256169 : Nat.Prime 256169 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (41, 1), (71, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p71 .nil)))) (by decide +kernel)
private theorem p172657907 : Nat.Prime 172657907 :=
  certified_prime (a:=2) (f:=[(2, 1), (337, 1), (256169, 1)]) (.cons p2 (.cons p337 (.cons p256169 .nil))) (by decide +kernel)
private theorem p2417210699 : Nat.Prime 2417210699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (172657907, 1)]) (.cons p2 (.cons p7 (.cons p172657907 .nil))) (by decide +kernel)
private theorem p4834421399 : Nat.Prime 4834421399 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (2417210699, 1)]) (.cons p2 (.cons p2417210699 .nil)) (by decide +kernel)
private theorem row17381 : Covered 17381 17382 :=
  one (certified_pair (j:=17381) (d:=501) p4834420397 p4834421399 (by decide +kernel))
private theorem p5857 : Nat.Prime 5857 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p8599 : Nat.Prime 8599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1433, 1)]) (.cons p2 (.cons p3 (.cons p1433 .nil))) (by decide +kernel)
private theorem p4834976929 : Nat.Prime 4834976929 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 5), (3, 1), (5857, 1), (8599, 1)]) (.cons p2 (.cons p3 (.cons p5857 (.cons p8599 .nil)))) (by decide +kernel)
private theorem p615607 : Nat.Prime 615607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (47, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p47 (.cons p59 .nil))))) (by decide +kernel)
private theorem p4834977379 : Nat.Prime 4834977379 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (17, 1), (615607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p17 (.cons p615607 .nil)))))) (by decide +kernel)
private theorem row17382 : Covered 17382 17383 :=
  one (certified_pair (j:=17382) (d:=225) p4834976929 p4834977379 (by decide +kernel))
private theorem p476783 : Nat.Prime 476783 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (37, 1), (379, 1)]) (.cons p2 (.cons p17 (.cons p37 (.cons p379 .nil)))) (by decide +kernel)
private theorem p4835533187 : Nat.Prime 4835533187 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (11, 1), (461, 1), (476783, 1)]) (.cons p2 (.cons p11 (.cons p461 (.cons p476783 .nil)))) (by decide +kernel)
private theorem p62753 : Nat.Prime 62753 :=
  certified_prime (a:=3) (f:=[(2, 5), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p125507 : Nat.Prime 125507 :=
  certified_prime (a:=2) (f:=[(2, 1), (62753, 1)]) (.cons p2 (.cons p62753 .nil)) (by decide +kernel)
private theorem p4835533697 : Nat.Prime 4835533697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (7, 1), (43, 1), (125507, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p125507 .nil)))) (by decide +kernel)
private theorem row17383 : Covered 17383 17384 :=
  one (certified_pair (j:=17383) (d:=255) p4835533187 p4835533697 (by decide +kernel))
private theorem p2347 : Nat.Prime 2347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p14083 : Nat.Prime 14083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2347, 1)]) (.cons p2 (.cons p3 (.cons p2347 .nil))) (by decide +kernel)
private theorem p56333 : Nat.Prime 56333 :=
  certified_prime (a:=2) (f:=[(2, 2), (14083, 1)]) (.cons p2 (.cons p14083 .nil)) (by decide +kernel)
private theorem p337999 : Nat.Prime 337999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (56333, 1)]) (.cons p2 (.cons p3 (.cons p56333 .nil))) (by decide +kernel)
private theorem p4836089693 : Nat.Prime 4836089693 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 2), (73, 1), (337999, 1)]) (.cons p2 (.cons p7 (.cons p73 (.cons p337999 .nil)))) (by decide +kernel)
private theorem p3381881 : Nat.Prime 3381881 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (59, 1), (1433, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p1433 .nil)))) (by decide +kernel)
private theorem p4836089831 : Nat.Prime 4836089831 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (3381881, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p3381881 .nil))))) (by decide +kernel)
private theorem row17384 : Covered 17384 17385 :=
  one (certified_pair (j:=17384) (d:=69) p4836089693 p4836089831 (by decide +kernel))
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p16451177 : Nat.Prime 16451177 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (263, 1), (1117, 1)]) (.cons p2 (.cons p7 (.cons p263 (.cons p1117 .nil)))) (by decide +kernel)
private theorem p4836646039 : Nat.Prime 4836646039 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (16451177, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p16451177 .nil)))) (by decide +kernel)
private theorem p24977 : Nat.Prime 24977 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (223, 1)]) (.cons p2 (.cons p7 (.cons p223 .nil))) (by decide +kernel)
private theorem p4836646189 : Nat.Prime 4836646189 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 3), (11, 1), (163, 1), (24977, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p163 (.cons p24977 .nil))))) (by decide +kernel)
private theorem row17385 : Covered 17385 17386 :=
  one (certified_pair (j:=17385) (d:=75) p4836646039 p4836646189 (by decide +kernel))
private theorem p190471 : Nat.Prime 190471 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p907 .nil))))) (by decide +kernel)
private theorem p4837201517 : Nat.Prime 4837201517 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (907, 1), (190471, 1)]) (.cons p2 (.cons p7 (.cons p907 (.cons p190471 .nil)))) (by decide +kernel)
private theorem p6851563 : Nat.Prime 6851563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (131, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p131 (.cons p379 .nil))))) (by decide +kernel)
private theorem p4837203479 : Nat.Prime 4837203479 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (353, 1), (6851563, 1)]) (.cons p2 (.cons p353 (.cons p6851563 .nil))) (by decide +kernel)
private theorem row17386 : Covered 17386 17387 :=
  one (certified_pair (j:=17386) (d:=981) p4837201517 p4837203479 (by decide +kernel))
private theorem p4837758719 : Nat.Prime 4837758719 :=
  certified_prime_with_fuel (fuel:=33) (a:=17) (f:=[(2, 1), (13, 1), (67, 1), (691, 1), (4019, 1)]) (.cons p2 (.cons p13 (.cons p67 (.cons p691 (.cons p4019 .nil))))) (by decide +kernel)
private theorem p221509 : Nat.Prime 221509 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 3), (7, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p293 .nil)))) (by decide +kernel)
private theorem p2215091 : Nat.Prime 2215091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (221509, 1)]) (.cons p2 (.cons p5 (.cons p221509 .nil))) (by decide +kernel)
private theorem p13290547 : Nat.Prime 13290547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2215091, 1)]) (.cons p2 (.cons p3 (.cons p2215091 .nil))) (by decide +kernel)
private theorem p4837759109 : Nat.Prime 4837759109 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (13290547, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p13290547 .nil)))) (by decide +kernel)
private theorem row17387 : Covered 17387 17388 :=
  one (certified_pair (j:=17387) (d:=195) p4837758719 p4837759109 (by decide +kernel))
private theorem p55213 : Nat.Prime 55213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p107 .nil)))) (by decide +kernel)
private theorem p4838315191 : Nat.Prime 4838315191 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (127, 1), (55213, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p127 (.cons p55213 .nil)))))) (by decide +kernel)
private theorem p15461 : Nat.Prime 15461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (773, 1)]) (.cons p2 (.cons p5 (.cons p773 .nil))) (by decide +kernel)
private theorem p401987 : Nat.Prime 401987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (15461, 1)]) (.cons p2 (.cons p13 (.cons p15461 .nil))) (by decide +kernel)
private theorem p4838315533 : Nat.Prime 4838315533 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (59, 1), (401987, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 (.cons p401987 .nil))))) (by decide +kernel)
private theorem row17388 : Covered 17388 17389 :=
  one (certified_pair (j:=17388) (d:=171) p4838315191 p4838315533 (by decide +kernel))
private theorem p13463 : Nat.Prime 13463 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (127, 1)]) (.cons p2 (.cons p53 (.cons p127 .nil))) (by decide +kernel)
private theorem p17971 : Nat.Prime 17971 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p599 .nil)))) (by decide +kernel)
private theorem p4838871461 : Nat.Prime 4838871461 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (13463, 1), (17971, 1)]) (.cons p2 (.cons p5 (.cons p13463 (.cons p17971 .nil)))) (by decide +kernel)
private theorem p1203101 : Nat.Prime 1203101 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 2), (53, 1), (227, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p227 .nil)))) (by decide +kernel)
private theorem p4838872223 : Nat.Prime 4838872223 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2011, 1), (1203101, 1)]) (.cons p2 (.cons p2011 (.cons p1203101 .nil))) (by decide +kernel)
private theorem row17389 : Covered 17389 17390 :=
  one (certified_pair (j:=17389) (d:=381) p4838871461 p4838872223 (by decide +kernel))
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p8009 : Nat.Prime 8009 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p816919 : Nat.Prime 816919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (8009, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p8009 .nil)))) (by decide +kernel)
private theorem p2419714079 : Nat.Prime 2419714079 :=
  certified_prime (a:=17) (f:=[(2, 1), (1481, 1), (816919, 1)]) (.cons p2 (.cons p1481 (.cons p816919 .nil))) (by decide +kernel)
private theorem p4839428159 : Nat.Prime 4839428159 :=
  certified_prime_with_fuel (fuel:=33) (a:=11) (f:=[(2, 1), (2419714079, 1)]) (.cons p2 (.cons p2419714079 .nil)) (by decide +kernel)
private theorem p339943 : Nat.Prime 339943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p4839428549 : Nat.Prime 4839428549 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3559, 1), (339943, 1)]) (.cons p2 (.cons p3559 (.cons p339943 .nil))) (by decide +kernel)
private theorem row17390 : Covered 17390 17391 :=
  one (certified_pair (j:=17390) (d:=195) p4839428159 p4839428549 (by decide +kernel))
private theorem p4733 : Nat.Prime 4733 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (13, 2)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p9467 : Nat.Prime 9467 :=
  certified_prime (a:=2) (f:=[(2, 1), (4733, 1)]) (.cons p2 (.cons p4733 .nil)) (by decide +kernel)
private theorem p10651 : Nat.Prime 10651 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p806664137 : Nat.Prime 806664137 :=
  certified_prime (a:=3) (f:=[(2, 3), (9467, 1), (10651, 1)]) (.cons p2 (.cons p9467 (.cons p10651 .nil))) (by decide +kernel)
private theorem p4839984823 : Nat.Prime 4839984823 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (3, 1), (806664137, 1)]) (.cons p2 (.cons p3 (.cons p806664137 .nil))) (by decide +kernel)
private theorem p920849 : Nat.Prime 920849 :=
  certified_prime (a:=3) (f:=[(2, 4), (67, 1), (859, 1)]) (.cons p2 (.cons p67 (.cons p859 .nil))) (by decide +kernel)
private theorem p1841699 : Nat.Prime 1841699 :=
  certified_prime (a:=2) (f:=[(2, 1), (920849, 1)]) (.cons p2 (.cons p920849 .nil)) (by decide +kernel)
private theorem p4839984973 : Nat.Prime 4839984973 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 2), (3, 2), (73, 1), (1841699, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p1841699 .nil)))) (by decide +kernel)
private theorem row17391 : Covered 17391 17392 :=
  one (certified_pair (j:=17391) (d:=75) p4839984823 p4839984973 (by decide +kernel))
private theorem p10501 : Nat.Prime 10501 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p4840540961 : Nat.Prime 4840540961 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 5), (5, 1), (43, 1), (67, 1), (10501, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p67 (.cons p10501 .nil))))) (by decide +kernel)
private theorem p4840541987 : Nat.Prime 4840541987 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (179, 1), (823, 1), (2347, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p823 (.cons p2347 .nil))))) (by decide +kernel)
private theorem row17392 : Covered 17392 17393 :=
  one (certified_pair (j:=17392) (d:=513) p4840540961 p4840541987 (by decide +kernel))
private theorem p4841097617 : Nat.Prime 4841097617 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (17, 1), (61, 1), (283, 1), (1031, 1)]) (.cons p2 (.cons p17 (.cons p61 (.cons p283 (.cons p1031 .nil))))) (by decide +kernel)
private theorem p8681 : Nat.Prime 8681 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p4841098547 : Nat.Prime 4841098547 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 1), (5261, 1), (8681, 1)]) (.cons p2 (.cons p53 (.cons p5261 (.cons p8681 .nil)))) (by decide +kernel)
private theorem row17393 : Covered 17393 17394 :=
  one (certified_pair (j:=17393) (d:=465) p4841097617 p4841098547 (by decide +kernel))
private theorem p6653 : Nat.Prime 6653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1)]) (.cons p2 (.cons p1663 .nil)) (by decide +kernel)
private theorem p4841654221 : Nat.Prime 4841654221 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (311, 1), (6653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p311 (.cons p6653 .nil)))))) (by decide +kernel)
private theorem p5933401 : Nat.Prime 5933401 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2), (11, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p29 (.cons p31 .nil)))))) (by decide +kernel)
private theorem p806942537 : Nat.Prime 806942537 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (5933401, 1)]) (.cons p2 (.cons p17 (.cons p5933401 .nil))) (by decide +kernel)
private theorem p4841655223 : Nat.Prime 4841655223 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 1), (806942537, 1)]) (.cons p2 (.cons p3 (.cons p806942537 .nil))) (by decide +kernel)
private theorem row17394 : Covered 17394 17395 :=
  one (certified_pair (j:=17394) (d:=501) p4841654221 p4841655223 (by decide +kernel))
private theorem p17393 : Nat.Prime 17393 :=
  certified_prime (a:=3) (f:=[(2, 4), (1087, 1)]) (.cons p2 (.cons p1087 .nil)) (by decide +kernel)
private theorem p48422113 : Nat.Prime 48422113 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 1), (29, 1), (17393, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p17393 .nil)))) (by decide +kernel)
private theorem p4842211301 : Nat.Prime 4842211301 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 2), (48422113, 1)]) (.cons p2 (.cons p5 (.cons p48422113 .nil))) (by decide +kernel)
private theorem p4842211487 : Nat.Prime 4842211487 :=
  certified_prime_with_fuel (fuel:=33) (a:=7) (f:=[(2, 1), (7, 1), (103, 1), (1609, 1), (2087, 1)]) (.cons p2 (.cons p7 (.cons p103 (.cons p1609 (.cons p2087 .nil))))) (by decide +kernel)
private theorem row17395 : Covered 17395 17396 :=
  one (certified_pair (j:=17395) (d:=93) p4842211301 p4842211487 (by decide +kernel))
private theorem p529033 : Nat.Prime 529033 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (47, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p47 (.cons p67 .nil))))) (by decide +kernel)
private theorem p4842768083 : Nat.Prime 4842768083 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (23, 1), (199, 1), (529033, 1)]) (.cons p2 (.cons p23 (.cons p199 (.cons p529033 .nil)))) (by decide +kernel)
private theorem p3671 : Nat.Prime 3671 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (367, 1)]) (.cons p2 (.cons p5 (.cons p367 .nil))) (by decide +kernel)
private theorem p22027 : Nat.Prime 22027 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3671, 1)]) (.cons p2 (.cons p3 (.cons p3671 .nil))) (by decide +kernel)
private theorem p4842768113 : Nat.Prime 4842768113 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (7, 1), (13, 1), (151, 1), (22027, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p151 (.cons p22027 .nil))))) (by decide +kernel)
private theorem row17396 : Covered 17396 17397 :=
  one (certified_pair (j:=17396) (d:=15) p4842768083 p4842768113 (by decide +kernel))
private theorem p11593 : Nat.Prime 11593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3825691 : Nat.Prime 3825691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (11593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p11593 .nil))))) (by decide +kernel)
private theorem p4843324807 : Nat.Prime 4843324807 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 1), (211, 1), (3825691, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p3825691 .nil)))) (by decide +kernel)
private theorem p7338371 : Nat.Prime 7338371 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (19, 1), (2971, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p19 (.cons p2971 .nil))))) (by decide +kernel)
private theorem p4843324861 : Nat.Prime 4843324861 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (7338371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p7338371 .nil))))) (by decide +kernel)
private theorem row17397 : Covered 17397 17398 :=
  one (certified_pair (j:=17397) (d:=27) p4843324807 p4843324861 (by decide +kernel))
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p555491 : Nat.Prime 555491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (4273, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p4273 .nil)))) (by decide +kernel)
private theorem p4843881521 : Nat.Prime 4843881521 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (5, 1), (109, 1), (555491, 1)]) (.cons p2 (.cons p5 (.cons p109 (.cons p555491 .nil)))) (by decide +kernel)
private theorem p4843881683 : Nat.Prime 4843881683 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (53, 1), (79, 1), (389, 1), (1487, 1)]) (.cons p2 (.cons p53 (.cons p79 (.cons p389 (.cons p1487 .nil))))) (by decide +kernel)
private theorem row17398 : Covered 17398 17399 :=
  one (certified_pair (j:=17398) (d:=81) p4843881521 p4843881683 (by decide +kernel))
private theorem p12473 : Nat.Prime 12473 :=
  certified_prime (a:=3) (f:=[(2, 3), (1559, 1)]) (.cons p2 (.cons p1559 .nil)) (by decide +kernel)
private theorem p16183 : Nat.Prime 16183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p194197 : Nat.Prime 194197 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (16183, 1)]) (.cons p2 (.cons p3 (.cons p16183 .nil))) (by decide +kernel)
private theorem p4844438363 : Nat.Prime 4844438363 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (12473, 1), (194197, 1)]) (.cons p2 (.cons p12473 (.cons p194197 .nil))) (by decide +kernel)
private theorem p17401 : Nat.Prime 17401 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p121110961 : Nat.Prime 121110961 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (29, 1), (17401, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p17401 .nil))))) (by decide +kernel)
private theorem p4844438441 : Nat.Prime 4844438441 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 3), (5, 1), (121110961, 1)]) (.cons p2 (.cons p5 (.cons p121110961 .nil))) (by decide +kernel)
private theorem row17399 : Covered 17399 17400 :=
  one (certified_pair (j:=17399) (d:=39) p4844438363 p4844438441 (by decide +kernel))
private theorem p652261 : Nat.Prime 652261 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1553 .nil))))) (by decide +kernel)
private theorem p4844994709 : Nat.Prime 4844994709 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (619, 1), (652261, 1)]) (.cons p2 (.cons p3 (.cons p619 (.cons p652261 .nil)))) (by decide +kernel)
private theorem p275503 : Nat.Prime 275503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1), (37, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p37 (.cons p73 .nil))))) (by decide +kernel)
private theorem p4844995759 : Nat.Prime 4844995759 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (3, 2), (977, 1), (275503, 1)]) (.cons p2 (.cons p3 (.cons p977 (.cons p275503 .nil)))) (by decide +kernel)
private theorem row17400 : Covered 17400 17401 :=
  one (certified_pair (j:=17400) (d:=525) p4844994709 p4844995759 (by decide +kernel))
private theorem p2621 : Nat.Prime 2621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p15727 : Nat.Prime 15727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2621, 1)]) (.cons p2 (.cons p3 (.cons p2621 .nil))) (by decide +kernel)
private theorem p4845551609 : Nat.Prime 4845551609 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 3), (19, 1), (2027, 1), (15727, 1)]) (.cons p2 (.cons p19 (.cons p2027 (.cons p15727 .nil)))) (by decide +kernel)
private theorem p75389 : Nat.Prime 75389 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (401, 1)]) (.cons p2 (.cons p47 (.cons p401 .nil))) (by decide +kernel)
private theorem p4845552587 : Nat.Prime 4845552587 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (7, 1), (4591, 1), (75389, 1)]) (.cons p2 (.cons p7 (.cons p4591 (.cons p75389 .nil)))) (by decide +kernel)
private theorem row17401 : Covered 17401 17402 :=
  one (certified_pair (j:=17401) (d:=489) p4845551609 p4845552587 (by decide +kernel))
private theorem p37277761 : Nat.Prime 37277761 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (5, 1), (13, 1), (29, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p103 .nil)))))) (by decide +kernel)
private theorem p4846108931 : Nat.Prime 4846108931 :=
  certified_prime_with_fuel (fuel:=33) (a:=6) (f:=[(2, 1), (5, 1), (13, 1), (37277761, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37277761 .nil)))) (by decide +kernel)
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p37860227 : Nat.Prime 37860227 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 2), (4217, 1)]) (.cons p2 (.cons p67 (.cons p4217 .nil))) (by decide +kernel)
private theorem p4846109057 : Nat.Prime 4846109057 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 7), (37860227, 1)]) (.cons p2 (.cons p37860227 .nil)) (by decide +kernel)
private theorem row17402 : Covered 17402 17403 :=
  one (certified_pair (j:=17402) (d:=63) p4846108931 p4846109057 (by decide +kernel))
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p6353 : Nat.Prime 6353 :=
  certified_prime (a:=3) (f:=[(2, 4), (397, 1)]) (.cons p2 (.cons p397 .nil)) (by decide +kernel)
private theorem p4846665583 : Nat.Prime 4846665583 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (3853, 1), (6353, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3853 (.cons p6353 .nil))))) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p4846666261 : Nat.Prime 4846666261 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 2), (37, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p37 (.cons p4127 .nil)))))) (by decide +kernel)
private theorem row17403 : Covered 17403 17404 :=
  one (certified_pair (j:=17403) (d:=339) p4846665583 p4846666261 (by decide +kernel))
private theorem p4847222717 : Nat.Prime 4847222717 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (127, 1), (181, 1), (443, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p127 (.cons p181 (.cons p443 .nil)))))) (by decide +kernel)
private theorem p6823 : Nat.Prime 6823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p52687207 : Nat.Prime 52687207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (11, 1), (13, 1), (6823, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p6823 .nil))))) (by decide +kernel)
private theorem p2423611523 : Nat.Prime 2423611523 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (52687207, 1)]) (.cons p2 (.cons p23 (.cons p52687207 .nil))) (by decide +kernel)
private theorem p4847223047 : Nat.Prime 4847223047 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2423611523, 1)]) (.cons p2 (.cons p2423611523 .nil)) (by decide +kernel)
private theorem row17404 : Covered 17404 17405 :=
  one (certified_pair (j:=17404) (d:=165) p4847222717 p4847223047 (by decide +kernel))
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p302986231 : Nat.Prime 302986231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1741, 1), (5801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1741 (.cons p5801 .nil))))) (by decide +kernel)
private theorem p4847779697 : Nat.Prime 4847779697 :=
  certified_prime_with_fuel (fuel:=33) (a:=3) (f:=[(2, 4), (302986231, 1)]) (.cons p2 (.cons p302986231 .nil)) (by decide +kernel)
private theorem p46703 : Nat.Prime 46703 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (1229, 1)]) (.cons p2 (.cons p19 (.cons p1229 .nil))) (by decide +kernel)
private theorem p560437 : Nat.Prime 560437 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (46703, 1)]) (.cons p2 (.cons p3 (.cons p46703 .nil))) (by decide +kernel)
private theorem p4847780051 : Nat.Prime 4847780051 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (5, 2), (173, 1), (560437, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p560437 .nil)))) (by decide +kernel)
private theorem row17405 : Covered 17405 17406 :=
  one (certified_pair (j:=17405) (d:=177) p4847779697 p4847780051 (by decide +kernel))
private theorem p4271 : Nat.Prime 4271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p4848336697 : Nat.Prime 4848336697 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (29, 1), (233, 1), (4271, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p233 (.cons p4271 .nil)))))) (by decide +kernel)
private theorem p4848337099 : Nat.Prime 4848337099 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 1), (3, 2), (11, 1), (71, 1), (353, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p71 (.cons p353 (.cons p977 .nil)))))) (by decide +kernel)
private theorem row17406 : Covered 17406 17407 :=
  one (certified_pair (j:=17406) (d:=201) p4848336697 p4848337099 (by decide +kernel))
private theorem p7871581 : Nat.Prime 7871581 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (5, 1), (43, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 (.cons p113 .nil))))) (by decide +kernel)
private theorem p173174783 : Nat.Prime 173174783 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (7871581, 1)]) (.cons p2 (.cons p11 (.cons p7871581 .nil))) (by decide +kernel)
private theorem p2424446963 : Nat.Prime 2424446963 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (173174783, 1)]) (.cons p2 (.cons p7 (.cons p173174783 .nil))) (by decide +kernel)
private theorem p4848893927 : Nat.Prime 4848893927 :=
  certified_prime_with_fuel (fuel:=33) (a:=5) (f:=[(2, 1), (2424446963, 1)]) (.cons p2 (.cons p2424446963 .nil)) (by decide +kernel)
private theorem p4848893981 : Nat.Prime 4848893981 :=
  certified_prime_with_fuel (fuel:=33) (a:=2) (f:=[(2, 2), (5, 1), (7, 2), (2141, 1), (2311, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2141 (.cons p2311 .nil))))) (by decide +kernel)
private theorem row17407 : Covered 17407 17408 :=
  one (certified_pair (j:=17407) (d:=27) p4848893927 p4848893981 (by decide +kernel))

theorem block16896 : Covered 16896 17408 :=
  (join (join (join (join (join (join (join (join (join row16896 row16897) (join row16898 row16899)) (join (join row16900 row16901) (join row16902 row16903))) (join (join (join row16904 row16905) (join row16906 row16907)) (join (join row16908 row16909) (join row16910 row16911)))) (join (join (join (join row16912 row16913) (join row16914 row16915)) (join (join row16916 row16917) (join row16918 row16919))) (join (join (join row16920 row16921) (join row16922 row16923)) (join (join row16924 row16925) (join row16926 row16927))))) (join (join (join (join (join row16928 row16929) (join row16930 row16931)) (join (join row16932 row16933) (join row16934 row16935))) (join (join (join row16936 row16937) (join row16938 row16939)) (join (join row16940 row16941) (join row16942 row16943)))) (join (join (join (join row16944 row16945) (join row16946 row16947)) (join (join row16948 row16949) (join row16950 row16951))) (join (join (join row16952 row16953) (join row16954 row16955)) (join (join row16956 row16957) (join row16958 row16959)))))) (join (join (join (join (join (join row16960 row16961) (join row16962 row16963)) (join (join row16964 row16965) (join row16966 row16967))) (join (join (join row16968 row16969) (join row16970 row16971)) (join (join row16972 row16973) (join row16974 row16975)))) (join (join (join (join row16976 row16977) (join row16978 row16979)) (join (join row16980 row16981) (join row16982 row16983))) (join (join (join row16984 row16985) (join row16986 row16987)) (join (join row16988 row16989) (join row16990 row16991))))) (join (join (join (join (join row16992 row16993) (join row16994 row16995)) (join (join row16996 row16997) (join row16998 row16999))) (join (join (join row17000 row17001) (join row17002 row17003)) (join (join row17004 row17005) (join row17006 row17007)))) (join (join (join (join row17008 row17009) (join row17010 row17011)) (join (join row17012 row17013) (join row17014 row17015))) (join (join (join row17016 row17017) (join row17018 row17019)) (join (join row17020 row17021) (join row17022 row17023))))))) (join (join (join (join (join (join (join row17024 row17025) (join row17026 row17027)) (join (join row17028 row17029) (join row17030 row17031))) (join (join (join row17032 row17033) (join row17034 row17035)) (join (join row17036 row17037) (join row17038 row17039)))) (join (join (join (join row17040 row17041) (join row17042 row17043)) (join (join row17044 row17045) (join row17046 row17047))) (join (join (join row17048 row17049) (join row17050 row17051)) (join (join row17052 row17053) (join row17054 row17055))))) (join (join (join (join (join row17056 row17057) (join row17058 row17059)) (join (join row17060 row17061) (join row17062 row17063))) (join (join (join row17064 row17065) (join row17066 row17067)) (join (join row17068 row17069) (join row17070 row17071)))) (join (join (join (join row17072 row17073) (join row17074 row17075)) (join (join row17076 row17077) (join row17078 row17079))) (join (join (join row17080 row17081) (join row17082 row17083)) (join (join row17084 row17085) (join row17086 row17087)))))) (join (join (join (join (join (join row17088 row17089) (join row17090 row17091)) (join (join row17092 row17093) (join row17094 row17095))) (join (join (join row17096 row17097) (join row17098 row17099)) (join (join row17100 row17101) (join row17102 row17103)))) (join (join (join (join row17104 row17105) (join row17106 row17107)) (join (join row17108 row17109) (join row17110 row17111))) (join (join (join row17112 row17113) (join row17114 row17115)) (join (join row17116 row17117) (join row17118 row17119))))) (join (join (join (join (join row17120 row17121) (join row17122 row17123)) (join (join row17124 row17125) (join row17126 row17127))) (join (join (join row17128 row17129) (join row17130 row17131)) (join (join row17132 row17133) (join row17134 row17135)))) (join (join (join (join row17136 row17137) (join row17138 row17139)) (join (join row17140 row17141) (join row17142 row17143))) (join (join (join row17144 row17145) (join row17146 row17147)) (join (join row17148 row17149) (join row17150 row17151)))))))) (join (join (join (join (join (join (join (join row17152 row17153) (join row17154 row17155)) (join (join row17156 row17157) (join row17158 row17159))) (join (join (join row17160 row17161) (join row17162 row17163)) (join (join row17164 row17165) (join row17166 row17167)))) (join (join (join (join row17168 row17169) (join row17170 row17171)) (join (join row17172 row17173) (join row17174 row17175))) (join (join (join row17176 row17177) (join row17178 row17179)) (join (join row17180 row17181) (join row17182 row17183))))) (join (join (join (join (join row17184 row17185) (join row17186 row17187)) (join (join row17188 row17189) (join row17190 row17191))) (join (join (join row17192 row17193) (join row17194 row17195)) (join (join row17196 row17197) (join row17198 row17199)))) (join (join (join (join row17200 row17201) (join row17202 row17203)) (join (join row17204 row17205) (join row17206 row17207))) (join (join (join row17208 row17209) (join row17210 row17211)) (join (join row17212 row17213) (join row17214 row17215)))))) (join (join (join (join (join (join row17216 row17217) (join row17218 row17219)) (join (join row17220 row17221) (join row17222 row17223))) (join (join (join row17224 row17225) (join row17226 row17227)) (join (join row17228 row17229) (join row17230 row17231)))) (join (join (join (join row17232 row17233) (join row17234 row17235)) (join (join row17236 row17237) (join row17238 row17239))) (join (join (join row17240 row17241) (join row17242 row17243)) (join (join row17244 row17245) (join row17246 row17247))))) (join (join (join (join (join row17248 row17249) (join row17250 row17251)) (join (join row17252 row17253) (join row17254 row17255))) (join (join (join row17256 row17257) (join row17258 row17259)) (join (join row17260 row17261) (join row17262 row17263)))) (join (join (join (join row17264 row17265) (join row17266 row17267)) (join (join row17268 row17269) (join row17270 row17271))) (join (join (join row17272 row17273) (join row17274 row17275)) (join (join row17276 row17277) (join row17278 row17279))))))) (join (join (join (join (join (join (join row17280 row17281) (join row17282 row17283)) (join (join row17284 row17285) (join row17286 row17287))) (join (join (join row17288 row17289) (join row17290 row17291)) (join (join row17292 row17293) (join row17294 row17295)))) (join (join (join (join row17296 row17297) (join row17298 row17299)) (join (join row17300 row17301) (join row17302 row17303))) (join (join (join row17304 row17305) (join row17306 row17307)) (join (join row17308 row17309) (join row17310 row17311))))) (join (join (join (join (join row17312 row17313) (join row17314 row17315)) (join (join row17316 row17317) (join row17318 row17319))) (join (join (join row17320 row17321) (join row17322 row17323)) (join (join row17324 row17325) (join row17326 row17327)))) (join (join (join (join row17328 row17329) (join row17330 row17331)) (join (join row17332 row17333) (join row17334 row17335))) (join (join (join row17336 row17337) (join row17338 row17339)) (join (join row17340 row17341) (join row17342 row17343)))))) (join (join (join (join (join (join row17344 row17345) (join row17346 row17347)) (join (join row17348 row17349) (join row17350 row17351))) (join (join (join row17352 row17353) (join row17354 row17355)) (join (join row17356 row17357) (join row17358 row17359)))) (join (join (join (join row17360 row17361) (join row17362 row17363)) (join (join row17364 row17365) (join row17366 row17367))) (join (join (join row17368 row17369) (join row17370 row17371)) (join (join row17372 row17373) (join row17374 row17375))))) (join (join (join (join (join row17376 row17377) (join row17378 row17379)) (join (join row17380 row17381) (join row17382 row17383))) (join (join (join row17384 row17385) (join row17386 row17387)) (join (join row17388 row17389) (join row17390 row17391)))) (join (join (join (join row17392 row17393) (join row17394 row17395)) (join (join row17396 row17397) (join row17398 row17399))) (join (join (join row17400 row17401) (join row17402 row17403)) (join (join row17404 row17405) (join row17406 row17407)))))))))

end Erdos470PrimePairs.Finite
