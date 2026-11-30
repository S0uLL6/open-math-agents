module
public import PairLucas

public section
namespace Erdos470PrimePairs.Finite

set_option maxRecDepth 8192
set_option maxHeartbeats 8000000

private theorem p2 : Nat.Prime 2 := by norm_num
private theorem p5 : Nat.Prime 5 := by norm_num
private theorem p7 : Nat.Prime 7 := by norm_num
private theorem p197 : Nat.Prime 197 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p83 : Nat.Prime 83 := by norm_num
private theorem p3 : Nat.Prime 3 := by norm_num
private theorem p271 : Nat.Prime 271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p44987 : Nat.Prime 44987 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (271, 1)]) (.cons p2 (.cons p83 (.cons p271 .nil))) (by decide +kernel)
private theorem p359897 : Nat.Prime 359897 :=
  certified_prime (a:=3) (f:=[(2, 3), (44987, 1)]) (.cons p2 (.cons p44987 .nil)) (by decide +kernel)
private theorem p2835988361 : Nat.Prime 2835988361 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (197, 1), (359897, 1)]) (.cons p2 (.cons p5 (.cons p197 (.cons p359897 .nil)))) (by decide +kernel)
private theorem p43 : Nat.Prime 43 := by norm_num
private theorem p173 : Nat.Prime 173 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p347 : Nat.Prime 347 :=
  certified_prime (a:=2) (f:=[(2, 1), (173, 1)]) (.cons p2 (.cons p173 .nil)) (by decide +kernel)
private theorem p11 : Nat.Prime 11 := by norm_num
private theorem p23 : Nat.Prime 23 := by norm_num
private theorem p1013 : Nat.Prime 1013 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (23, 1)]) (.cons p2 (.cons p11 (.cons p23 .nil))) (by decide +kernel)
private theorem p2027 : Nat.Prime 2027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1013, 1)]) (.cons p2 (.cons p1013 .nil)) (by decide +kernel)
private theorem p583777 : Nat.Prime 583777 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (2027, 1)]) (.cons p2 (.cons p3 (.cons p2027 .nil))) (by decide +kernel)
private theorem p2835988667 : Nat.Prime 2835988667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (347, 1), (583777, 1)]) (.cons p2 (.cons p7 (.cons p347 (.cons p583777 .nil)))) (by decide +kernel)
private theorem row13312 : Covered 13312 13313 :=
  one (certified_pair (j:=13312) (d:=153) p2835988361 p2835988667 (by decide +kernel))
private theorem p139 : Nat.Prime 139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p13 : Nat.Prime 13 := by norm_num
private theorem p29 : Nat.Prime 29 := by norm_num
private theorem p233 : Nat.Prime 233 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p467 : Nat.Prime 467 :=
  certified_prime (a:=2) (f:=[(2, 1), (233, 1)]) (.cons p2 (.cons p233 .nil)) (by decide +kernel)
private theorem p2803 : Nat.Prime 2803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p467 .nil))) (by decide +kernel)
private theorem p1020293 : Nat.Prime 1020293 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (13, 1), (2803, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p2803 .nil)))) (by decide +kernel)
private theorem p2836414541 : Nat.Prime 2836414541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (139, 1), (1020293, 1)]) (.cons p2 (.cons p5 (.cons p139 (.cons p1020293 .nil)))) (by decide +kernel)
private theorem p19 : Nat.Prime 19 := by norm_num
private theorem p67 : Nat.Prime 67 := by norm_num
private theorem p113 : Nat.Prime 113 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p31 : Nat.Prime 31 := by norm_num
private theorem p53 : Nat.Prime 53 := by norm_num
private theorem p9859 : Nat.Prime 9859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (31, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2836414583 : Nat.Prime 2836414583 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (67, 1), (113, 1), (9859, 1)]) (.cons p2 (.cons p19 (.cons p67 (.cons p113 (.cons p9859 .nil))))) (by decide +kernel)
private theorem row13313 : Covered 13313 13314 :=
  one (certified_pair (j:=13313) (d:=21) p2836414541 p2836414583 (by decide +kernel))
private theorem p17 : Nat.Prime 17 := by norm_num
private theorem p37 : Nat.Prime 37 := by norm_num
private theorem p472806721 : Nat.Prime 472806721 :=
  certified_prime (a:=22) (f:=[(2, 6), (3, 4), (5, 1), (17, 1), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p29 (.cons p37 .nil)))))) (by decide +kernel)
private theorem p2836840327 : Nat.Prime 2836840327 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (472806721, 1)]) (.cons p2 (.cons p3 (.cons p472806721 .nil))) (by decide +kernel)
private theorem p193 : Nat.Prime 193 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p79 : Nat.Prime 79 := by norm_num
private theorem p317 : Nat.Prime 317 :=
  certified_prime (a:=2) (f:=[(2, 2), (79, 1)]) (.cons p2 (.cons p79 .nil)) (by decide +kernel)
private theorem p8442979 : Nat.Prime 8442979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (193, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p193 (.cons p317 .nil))))) (by decide +kernel)
private theorem p236403413 : Nat.Prime 236403413 :=
  certified_prime (a:=5) (f:=[(2, 2), (7, 1), (8442979, 1)]) (.cons p2 (.cons p7 (.cons p8442979 .nil))) (by decide +kernel)
private theorem p2836840957 : Nat.Prime 2836840957 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (236403413, 1)]) (.cons p2 (.cons p3 (.cons p236403413 .nil))) (by decide +kernel)
private theorem row13314 : Covered 13314 13315 :=
  one (certified_pair (j:=13314) (d:=315) p2836840327 p2836840957 (by decide +kernel))
private theorem p443 : Nat.Prime 443 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p13 (.cons p17 .nil))) (by decide +kernel)
private theorem p887 : Nat.Prime 887 :=
  certified_prime (a:=5) (f:=[(2, 1), (443, 1)]) (.cons p2 (.cons p443 .nil)) (by decide +kernel)
private theorem p1703041 : Nat.Prime 1703041 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (887, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p887 .nil)))) (by decide +kernel)
private theorem p2837266307 : Nat.Prime 2837266307 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1), (1703041, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p1703041 .nil)))) (by decide +kernel)
private theorem p191 : Nat.Prime 191 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p3821 : Nat.Prime 3821 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (191, 1)]) (.cons p2 (.cons p5 (.cons p191 .nil))) (by decide +kernel)
private theorem p7643 : Nat.Prime 7643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3821, 1)]) (.cons p2 (.cons p3821 .nil)) (by decide +kernel)
private theorem p15287 : Nat.Prime 15287 :=
  certified_prime (a:=5) (f:=[(2, 1), (7643, 1)]) (.cons p2 (.cons p7643 .nil)) (by decide +kernel)
private theorem p2837267201 : Nat.Prime 2837267201 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 2), (29, 1), (15287, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p15287 .nil)))) (by decide +kernel)
private theorem row13315 : Covered 13315 13316 :=
  one (certified_pair (j:=13315) (d:=447) p2837266307 p2837267201 (by decide +kernel))
private theorem p211 : Nat.Prime 211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2281 : Nat.Prime 2281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2837691737 : Nat.Prime 2837691737 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1), (211, 1), (2281, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p211 (.cons p2281 .nil))))) (by decide +kernel)
private theorem p163 : Nat.Prime 163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p7589 : Nat.Prime 7589 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p271 .nil))) (by decide +kernel)
private theorem p2837694059 : Nat.Prime 2837694059 :=
  certified_prime (a:=6) (f:=[(2, 1), (31, 1), (37, 1), (163, 1), (7589, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p163 (.cons p7589 .nil))))) (by decide +kernel)
private theorem row13316 : Covered 13316 13317 :=
  one (certified_pair (j:=13316) (d:=1161) p2837691737 p2837694059 (by decide +kernel))
private theorem p71 : Nat.Prime 71 := by norm_num
private theorem p853 : Nat.Prime 853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p13649 : Nat.Prime 13649 :=
  certified_prime (a:=3) (f:=[(2, 4), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p8298593 : Nat.Prime 8298593 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (13649, 1)]) (.cons p2 (.cons p19 (.cons p13649 .nil))) (by decide +kernel)
private theorem p2838118807 : Nat.Prime 2838118807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (8298593, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p8298593 .nil)))) (by decide +kernel)
private theorem p61 : Nat.Prime 61 := by norm_num
private theorem p977 : Nat.Prime 977 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1)]) (.cons p2 (.cons p61 .nil)) (by decide +kernel)
private theorem p13679 : Nat.Prime 13679 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (977, 1)]) (.cons p2 (.cons p7 (.cons p977 .nil))) (by decide +kernel)
private theorem p6757427 : Nat.Prime 6757427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (13679, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p13679 .nil)))) (by decide +kernel)
private theorem p2838119341 : Nat.Prime 2838119341 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (6757427, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p6757427 .nil))))) (by decide +kernel)
private theorem row13317 : Covered 13317 13318 :=
  one (certified_pair (j:=13317) (d:=267) p2838118807 p2838119341 (by decide +kernel))
private theorem p569 : Nat.Prime 569 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p547 : Nat.Prime 547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p311791 : Nat.Prime 311791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p547 .nil))))) (by decide +kernel)
private theorem p354818159 : Nat.Prime 354818159 :=
  certified_prime (a:=11) (f:=[(2, 1), (569, 1), (311791, 1)]) (.cons p2 (.cons p569 (.cons p311791 .nil))) (by decide +kernel)
private theorem p2838545273 : Nat.Prime 2838545273 :=
  certified_prime (a:=3) (f:=[(2, 3), (354818159, 1)]) (.cons p2 (.cons p354818159 .nil)) (by decide +kernel)
private theorem p653 : Nat.Prime 653 :=
  certified_prime (a:=2) (f:=[(2, 2), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p127 : Nat.Prime 127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p509 : Nat.Prime 509 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1)]) (.cons p2 (.cons p127 .nil)) (by decide +kernel)
private theorem p62099 : Nat.Prime 62099 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (509, 1)]) (.cons p2 (.cons p61 (.cons p509 .nil))) (by decide +kernel)
private theorem p2838545291 : Nat.Prime 2838545291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (653, 1), (62099, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p653 (.cons p62099 .nil))))) (by decide +kernel)
private theorem row13318 : Covered 13318 13319 :=
  one (certified_pair (j:=13318) (d:=9) p2838545273 p2838545291 (by decide +kernel))
private theorem p89 : Nat.Prime 89 := by norm_num
private theorem p2671 : Nat.Prime 2671 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p48079 : Nat.Prime 48079 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (2671, 1)]) (.cons p2 (.cons p3 (.cons p2671 .nil))) (by decide +kernel)
private theorem p1057739 : Nat.Prime 1057739 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (48079, 1)]) (.cons p2 (.cons p11 (.cons p48079 .nil))) (by decide +kernel)
private theorem p2838971477 : Nat.Prime 2838971477 :=
  certified_prime (a:=3) (f:=[(2, 2), (11, 1), (61, 1), (1057739, 1)]) (.cons p2 (.cons p11 (.cons p61 (.cons p1057739 .nil)))) (by decide +kernel)
private theorem p261223 : Nat.Prime 261223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p197 .nil))))) (by decide +kernel)
private theorem p1419485783 : Nat.Prime 1419485783 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (261223, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p261223 .nil))))) (by decide +kernel)
private theorem p2838971567 : Nat.Prime 2838971567 :=
  certified_prime (a:=5) (f:=[(2, 1), (1419485783, 1)]) (.cons p2 (.cons p1419485783 .nil)) (by decide +kernel)
private theorem row13319 : Covered 13319 13320 :=
  one (certified_pair (j:=13319) (d:=45) p2838971477 p2838971567 (by decide +kernel))
private theorem p41 : Nat.Prime 41 := by norm_num
private theorem p239 : Nat.Prime 239 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p149 : Nat.Prime 149 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2683 : Nat.Prime 2683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (149, 1)]) (.cons p2 (.cons p3 (.cons p149 .nil))) (by decide +kernel)
private theorem p2839397437 : Nat.Prime 2839397437 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (41, 1), (239, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p239 (.cons p2683 .nil))))) (by decide +kernel)
private theorem p59 : Nat.Prime 59 := by norm_num
private theorem p4013 : Nat.Prime 4013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (59, 1)]) (.cons p2 (.cons p17 (.cons p59 .nil))) (by decide +kernel)
private theorem p2839398151 : Nat.Prime 2839398151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (53, 1), (89, 1), (4013, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p89 (.cons p4013 .nil)))))) (by decide +kernel)
private theorem row13320 : Covered 13320 13321 :=
  one (certified_pair (j:=13320) (d:=357) p2839397437 p2839398151 (by decide +kernel))
private theorem p647 : Nat.Prime 647 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p17 (.cons p19 .nil))) (by decide +kernel)
private theorem p431 : Nat.Prime 431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p43 .nil))) (by decide +kernel)
private theorem p863 : Nat.Prime 863 :=
  certified_prime (a:=5) (f:=[(2, 1), (431, 1)]) (.cons p2 (.cons p431 .nil)) (by decide +kernel)
private theorem p2543 : Nat.Prime 2543 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p31 (.cons p41 .nil))) (by decide +kernel)
private theorem p2839824047 : Nat.Prime 2839824047 :=
  certified_prime (a:=5) (f:=[(2, 1), (647, 1), (863, 1), (2543, 1)]) (.cons p2 (.cons p647 (.cons p863 (.cons p2543 .nil)))) (by decide +kernel)
private theorem p5783 : Nat.Prime 5783 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 2), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p2741143 : Nat.Prime 2741143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (5783, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p5783 .nil)))) (by decide +kernel)
private theorem p2839824149 : Nat.Prime 2839824149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (2741143, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p2741143 .nil)))) (by decide +kernel)
private theorem row13321 : Covered 13321 13322 :=
  one (certified_pair (j:=13321) (d:=51) p2839824047 p2839824149 (by decide +kernel))
private theorem p1453 : Nat.Prime 1453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p97 : Nat.Prime 97 := by norm_num
private theorem p229 : Nat.Prime 229 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p488687 : Nat.Prime 488687 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (97, 1), (229, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p229 .nil)))) (by decide +kernel)
private theorem p1420124423 : Nat.Prime 1420124423 :=
  certified_prime (a:=5) (f:=[(2, 1), (1453, 1), (488687, 1)]) (.cons p2 (.cons p1453 (.cons p488687 .nil))) (by decide +kernel)
private theorem p2840248847 : Nat.Prime 2840248847 :=
  certified_prime (a:=5) (f:=[(2, 1), (1420124423, 1)]) (.cons p2 (.cons p1420124423 .nil)) (by decide +kernel)
private theorem p181 : Nat.Prime 181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3923 : Nat.Prime 3923 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p37 (.cons p53 .nil))) (by decide +kernel)
private theorem p142012601 : Nat.Prime 142012601 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (181, 1), (3923, 1)]) (.cons p2 (.cons p5 (.cons p181 (.cons p3923 .nil)))) (by decide +kernel)
private theorem p2840252021 : Nat.Prime 2840252021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (142012601, 1)]) (.cons p2 (.cons p5 (.cons p142012601 .nil))) (by decide +kernel)
private theorem row13322 : Covered 13322 13323 :=
  one (certified_pair (j:=13322) (d:=1587) p2840248847 p2840252021 (by decide +kernel))
private theorem p419 : Nat.Prime 419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p19 .nil))) (by decide +kernel)
private theorem p15269 : Nat.Prime 15269 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (347, 1)]) (.cons p2 (.cons p11 (.cons p347 .nil))) (by decide +kernel)
private theorem p30539 : Nat.Prime 30539 :=
  certified_prime (a:=2) (f:=[(2, 1), (15269, 1)]) (.cons p2 (.cons p15269 .nil)) (by decide +kernel)
private theorem p2840676703 : Nat.Prime 2840676703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1), (419, 1), (30539, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p419 (.cons p30539 .nil))))) (by decide +kernel)
private theorem p47 : Nat.Prime 47 := by norm_num
private theorem p1129 : Nat.Prime 1129 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p599 : Nat.Prime 599 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p13 (.cons p23 .nil))) (by decide +kernel)
private theorem p8387 : Nat.Prime 8387 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (599, 1)]) (.cons p2 (.cons p7 (.cons p599 .nil))) (by decide +kernel)
private theorem p2840676901 : Nat.Prime 2840676901 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (1129, 1), (8387, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1129 (.cons p8387 .nil))))) (by decide +kernel)
private theorem row13323 : Covered 13323 13324 :=
  one (certified_pair (j:=13323) (d:=99) p2840676703 p2840676901 (by decide +kernel))
private theorem p827 : Nat.Prime 827 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (59, 1)]) (.cons p2 (.cons p7 (.cons p59 .nil))) (by decide +kernel)
private theorem p101467939 : Nat.Prime 101467939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (13, 2), (827, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p827 .nil))))) (by decide +kernel)
private theorem p2841102293 : Nat.Prime 2841102293 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (101467939, 1)]) (.cons p2 (.cons p7 (.cons p101467939 .nil))) (by decide +kernel)
private theorem p179 : Nat.Prime 179 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1)]) (.cons p2 (.cons p89 .nil)) (by decide +kernel)
private theorem p1471 : Nat.Prime 1471 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p2841104111 : Nat.Prime 2841104111 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (13, 1), (83, 1), (179, 1), (1471, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p83 (.cons p179 (.cons p1471 .nil)))))) (by decide +kernel)
private theorem row13324 : Covered 13324 13325 :=
  one (certified_pair (j:=13324) (d:=909) p2841102293 p2841104111 (by decide +kernel))
private theorem p199 : Nat.Prime 199 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p4241089 : Nat.Prime 4241089 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (37, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p199 .nil)))) (by decide +kernel)
private theorem p2841529631 : Nat.Prime 2841529631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (67, 1), (4241089, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p4241089 .nil)))) (by decide +kernel)
private theorem p2423 : Nat.Prime 2423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p2841529637 : Nat.Prime 2841529637 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (2423, 2)]) (.cons p2 (.cons p11 (.cons p2423 .nil))) (by decide +kernel)
private theorem row13325 : Covered 13325 13326 :=
  one (certified_pair (j:=13325) (d:=3) p2841529631 p2841529637 (by decide +kernel))
private theorem p2083 : Nat.Prime 2083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p283289 : Nat.Prime 283289 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (2083, 1)]) (.cons p2 (.cons p17 (.cons p2083 .nil))) (by decide +kernel)
private theorem p10764983 : Nat.Prime 10764983 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (283289, 1)]) (.cons p2 (.cons p19 (.cons p283289 .nil))) (by decide +kernel)
private theorem p2841955513 : Nat.Prime 2841955513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (10764983, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10764983 .nil)))) (by decide +kernel)
private theorem p8741 : Nat.Prime 8741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p332159 : Nat.Prime 332159 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (8741, 1)]) (.cons p2 (.cons p19 (.cons p8741 .nil))) (by decide +kernel)
private theorem p664319 : Nat.Prime 664319 :=
  certified_prime (a:=13) (f:=[(2, 1), (332159, 1)]) (.cons p2 (.cons p332159 .nil)) (by decide +kernel)
private theorem p2841956683 : Nat.Prime 2841956683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (31, 1), (664319, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p31 (.cons p664319 .nil))))) (by decide +kernel)
private theorem row13326 : Covered 13326 13327 :=
  one (certified_pair (j:=13326) (d:=585) p2841955513 p2841956683 (by decide +kernel))
private theorem p349 : Nat.Prime 349 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p24503291 : Nat.Prime 24503291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (17, 1), (59, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p59 (.cons p349 .nil)))))) (by decide +kernel)
private theorem p2842381757 : Nat.Prime 2842381757 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (24503291, 1)]) (.cons p2 (.cons p29 (.cons p24503291 .nil))) (by decide +kernel)
private theorem p15217 : Nat.Prime 15217 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (317, 1)]) (.cons p2 (.cons p3 (.cons p317 .nil))) (by decide +kernel)
private theorem p283 : Nat.Prime 283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p18679 : Nat.Prime 18679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p283 .nil)))) (by decide +kernel)
private theorem p2842383431 : Nat.Prime 2842383431 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (15217, 1), (18679, 1)]) (.cons p2 (.cons p5 (.cons p15217 (.cons p18679 .nil)))) (by decide +kernel)
private theorem row13327 : Covered 13327 13328 :=
  one (certified_pair (j:=13327) (d:=837) p2842381757 p2842383431 (by decide +kernel))
private theorem p397 : Nat.Prime 397 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p38917 : Nat.Prime 38917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (23, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2842809017 : Nat.Prime 2842809017 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (397, 1), (38917, 1)]) (.cons p2 (.cons p23 (.cons p397 (.cons p38917 .nil)))) (by decide +kernel)
private theorem p101 : Nat.Prime 101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p2221 : Nat.Prime 2221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p13327 : Nat.Prime 13327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p2221 .nil))) (by decide +kernel)
private theorem p14073313 : Nat.Prime 14073313 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (11, 1), (13327, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13327 .nil)))) (by decide +kernel)
private theorem p2842809227 : Nat.Prime 2842809227 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (14073313, 1)]) (.cons p2 (.cons p101 (.cons p14073313 .nil))) (by decide +kernel)
private theorem row13328 : Covered 13328 13329 :=
  one (certified_pair (j:=13328) (d:=105) p2842809017 p2842809227 (by decide +kernel))
private theorem p131 : Nat.Prime 131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p263 : Nat.Prime 263 :=
  certified_prime (a:=5) (f:=[(2, 1), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p26113 : Nat.Prime 26113 :=
  certified_prime (a:=7) (f:=[(2, 9), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2843235667 : Nat.Prime 2843235667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (23, 1), (263, 1), (26113, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p263 (.cons p26113 .nil))))) (by decide +kernel)
private theorem p12037 : Nat.Prime 12037 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (17, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2843235697 : Nat.Prime 2843235697 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (19, 1), (37, 1), (12037, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p37 (.cons p12037 .nil)))))) (by decide +kernel)
private theorem row13329 : Covered 13329 13330 :=
  one (certified_pair (j:=13329) (d:=15) p2843235667 p2843235697 (by decide +kernel))
private theorem p241 : Nat.Prime 241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2411 : Nat.Prime 2411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (241, 1)]) (.cons p2 (.cons p5 (.cons p241 .nil))) (by decide +kernel)
private theorem p19289 : Nat.Prime 19289 :=
  certified_prime (a:=3) (f:=[(2, 3), (2411, 1)]) (.cons p2 (.cons p2411 .nil)) (by decide +kernel)
private theorem p5246609 : Nat.Prime 5246609 :=
  certified_prime (a:=3) (f:=[(2, 4), (17, 1), (19289, 1)]) (.cons p2 (.cons p17 (.cons p19289 .nil))) (by decide +kernel)
private theorem p2843662079 : Nat.Prime 2843662079 :=
  certified_prime (a:=11) (f:=[(2, 1), (271, 1), (5246609, 1)]) (.cons p2 (.cons p271 (.cons p5246609 .nil))) (by decide +kernel)
private theorem p1931 : Nat.Prime 1931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p3863 : Nat.Prime 3863 :=
  certified_prime (a:=5) (f:=[(2, 1), (1931, 1)]) (.cons p2 (.cons p1931 .nil)) (by decide +kernel)
private theorem p710915617 : Nat.Prime 710915617 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 4), (71, 1), (3863, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p3863 .nil)))) (by decide +kernel)
private theorem p2843662469 : Nat.Prime 2843662469 :=
  certified_prime (a:=2) (f:=[(2, 2), (710915617, 1)]) (.cons p2 (.cons p710915617 .nil)) (by decide +kernel)
private theorem row13330 : Covered 13330 13331 :=
  one (certified_pair (j:=13330) (d:=195) p2843662079 p2843662469 (by decide +kernel))
private theorem p152629 : Nat.Prime 152629 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (23, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p79 .nil))))) (by decide +kernel)
private theorem p2844088787 : Nat.Prime 2844088787 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (11, 3), (152629, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p152629 .nil)))) (by decide +kernel)
private theorem p1278817 : Nat.Prime 1278817 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p173 .nil))))) (by decide +kernel)
private theorem p2844089009 : Nat.Prime 2844089009 :=
  certified_prime (a:=3) (f:=[(2, 4), (139, 1), (1278817, 1)]) (.cons p2 (.cons p139 (.cons p1278817 .nil))) (by decide +kernel)
private theorem row13331 : Covered 13331 13332 :=
  one (certified_pair (j:=13331) (d:=111) p2844088787 p2844089009 (by decide +kernel))
private theorem p2844515521 : Nat.Prime 2844515521 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 2), (5, 1), (7, 1), (11, 1), (101, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p101 (.cons p127 .nil))))))) (by decide +kernel)
private theorem p433 : Nat.Prime 433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5197 : Nat.Prime 5197 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p691 : Nat.Prime 691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p8293 : Nat.Prime 8293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p691 .nil))) (by decide +kernel)
private theorem p2844515587 : Nat.Prime 2844515587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (5197, 1), (8293, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p5197 (.cons p8293 .nil))))) (by decide +kernel)
private theorem row13332 : Covered 13332 13333 :=
  one (certified_pair (j:=13332) (d:=33) p2844515521 p2844515587 (by decide +kernel))
private theorem p7487 : Nat.Prime 7487 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (197, 1)]) (.cons p2 (.cons p19 (.cons p197 .nil))) (by decide +kernel)
private theorem p2800139 : Nat.Prime 2800139 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (17, 1), (7487, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p7487 .nil)))) (by decide +kernel)
private theorem p5600279 : Nat.Prime 5600279 :=
  certified_prime (a:=11) (f:=[(2, 1), (2800139, 1)]) (.cons p2 (.cons p2800139 .nil)) (by decide +kernel)
private theorem p11200559 : Nat.Prime 11200559 :=
  certified_prime (a:=13) (f:=[(2, 1), (5600279, 1)]) (.cons p2 (.cons p5600279 .nil)) (by decide +kernel)
private theorem p2844941987 : Nat.Prime 2844941987 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (11200559, 1)]) (.cons p2 (.cons p127 (.cons p11200559 .nil))) (by decide +kernel)
private theorem p251 : Nat.Prime 251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p351401 : Nat.Prime 351401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (251, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p251 .nil)))) (by decide +kernel)
private theorem p2844942497 : Nat.Prime 2844942497 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (23, 1), (351401, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p351401 .nil)))) (by decide +kernel)
private theorem row13333 : Covered 13333 13334 :=
  one (certified_pair (j:=13333) (d:=255) p2844941987 p2844942497 (by decide +kernel))
private theorem p961273 : Nat.Prime 961273 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p1422684041 : Nat.Prime 1422684041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (961273, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p961273 .nil)))) (by decide +kernel)
private theorem p2845368083 : Nat.Prime 2845368083 :=
  certified_prime (a:=2) (f:=[(2, 1), (1422684041, 1)]) (.cons p2 (.cons p1422684041 .nil)) (by decide +kernel)
private theorem p421 : Nat.Prime 421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p37049 : Nat.Prime 37049 :=
  certified_prime (a:=6) (f:=[(2, 3), (11, 1), (421, 1)]) (.cons p2 (.cons p11 (.cons p421 .nil))) (by decide +kernel)
private theorem p444589 : Nat.Prime 444589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37049, 1)]) (.cons p2 (.cons p3 (.cons p37049 .nil))) (by decide +kernel)
private theorem p17783561 : Nat.Prime 17783561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (444589, 1)]) (.cons p2 (.cons p5 (.cons p444589 .nil))) (by decide +kernel)
private theorem p35567123 : Nat.Prime 35567123 :=
  certified_prime (a:=2) (f:=[(2, 1), (17783561, 1)]) (.cons p2 (.cons p17783561 .nil)) (by decide +kernel)
private theorem p2845369841 : Nat.Prime 2845369841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (35567123, 1)]) (.cons p2 (.cons p5 (.cons p35567123 .nil))) (by decide +kernel)
private theorem row13334 : Covered 13334 13335 :=
  one (certified_pair (j:=13334) (d:=879) p2845368083 p2845369841 (by decide +kernel))
private theorem p457 : Nat.Prime 457 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p19 .nil))) (by decide +kernel)
private theorem p2845795669 : Nat.Prime 2845795669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (61, 1), (181, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p61 (.cons p181 (.cons p457 .nil)))))) (by decide +kernel)
private theorem p1259 : Nat.Prime 1259 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p1811 : Nat.Prime 1811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p181 .nil))) (by decide +kernel)
private theorem p14489 : Nat.Prime 14489 :=
  certified_prime (a:=3) (f:=[(2, 3), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p28979 : Nat.Prime 28979 :=
  certified_prime (a:=2) (f:=[(2, 1), (14489, 1)]) (.cons p2 (.cons p14489 .nil)) (by decide +kernel)
private theorem p2845795759 : Nat.Prime 2845795759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (1259, 1), (28979, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1259 (.cons p28979 .nil))))) (by decide +kernel)
private theorem row13335 : Covered 13335 13336 :=
  one (certified_pair (j:=13335) (d:=45) p2845795669 p2845795759 (by decide +kernel))
private theorem p109 : Nat.Prime 109 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p151 : Nat.Prime 151 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p7373633 : Nat.Prime 7373633 :=
  certified_prime (a:=6) (f:=[(2, 6), (7, 1), (109, 1), (151, 1)]) (.cons p2 (.cons p7 (.cons p109 (.cons p151 .nil)))) (by decide +kernel)
private theorem p2846222339 : Nat.Prime 2846222339 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (7373633, 1)]) (.cons p2 (.cons p193 (.cons p7373633 .nil))) (by decide +kernel)
private theorem p119549 : Nat.Prime 119549 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (13, 1), (19, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p44472229 : Nat.Prime 44472229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1), (119549, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p119549 .nil)))) (by decide +kernel)
private theorem p2846222657 : Nat.Prime 2846222657 :=
  certified_prime (a:=3) (f:=[(2, 6), (44472229, 1)]) (.cons p2 (.cons p44472229 .nil)) (by decide +kernel)
private theorem row13336 : Covered 13336 13337 :=
  one (certified_pair (j:=13336) (d:=159) p2846222339 p2846222657 (by decide +kernel))
private theorem p124853 : Nat.Prime 124853 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 4), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p3745591 : Nat.Prime 3745591 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (124853, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p124853 .nil)))) (by decide +kernel)
private theorem p2846649161 : Nat.Prime 2846649161 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1), (3745591, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p3745591 .nil)))) (by decide +kernel)
private theorem p373 : Nat.Prime 373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p1423324733 : Nat.Prime 1423324733 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (23, 1), (37, 1), (59, 1), (373, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p37 (.cons p59 (.cons p373 .nil)))))) (by decide +kernel)
private theorem p2846649467 : Nat.Prime 2846649467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1423324733, 1)]) (.cons p2 (.cons p1423324733 .nil)) (by decide +kernel)
private theorem row13337 : Covered 13337 13338 :=
  one (certified_pair (j:=13337) (d:=153) p2846649161 p2846649467 (by decide +kernel))
private theorem p2537501 : Nat.Prime 2537501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 5), (7, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2847076123 : Nat.Prime 2847076123 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (2537501, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p2537501 .nil))))) (by decide +kernel)
private theorem p1481 : Nat.Prime 1481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p1581709 : Nat.Prime 1581709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (89, 1), (1481, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p1481 .nil)))) (by decide +kernel)
private theorem p2847076201 : Nat.Prime 2847076201 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 2), (1581709, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1581709 .nil)))) (by decide +kernel)
private theorem row13338 : Covered 13338 13339 :=
  one (certified_pair (j:=13338) (d:=39) p2847076123 p2847076201 (by decide +kernel))
private theorem p953 : Nat.Prime 953 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p1907 : Nat.Prime 1907 :=
  certified_prime (a:=2) (f:=[(2, 1), (953, 1)]) (.cons p2 (.cons p953 .nil)) (by decide +kernel)
private theorem p3081713 : Nat.Prime 3081713 :=
  certified_prime (a:=3) (f:=[(2, 4), (101, 1), (1907, 1)]) (.cons p2 (.cons p101 (.cons p1907 .nil))) (by decide +kernel)
private theorem p18490279 : Nat.Prime 18490279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3081713, 1)]) (.cons p2 (.cons p3 (.cons p3081713 .nil))) (by decide +kernel)
private theorem p2847502967 : Nat.Prime 2847502967 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (11, 1), (18490279, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p18490279 .nil)))) (by decide +kernel)
private theorem p73 : Nat.Prime 73 := by norm_num
private theorem p281 : Nat.Prime 281 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p563 : Nat.Prime 563 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1)]) (.cons p2 (.cons p281 .nil)) (by decide +kernel)
private theorem p17321 : Nat.Prime 17321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (433, 1)]) (.cons p2 (.cons p5 (.cons p433 .nil))) (by decide +kernel)
private theorem p2847503117 : Nat.Prime 2847503117 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (563, 1), (17321, 1)]) (.cons p2 (.cons p73 (.cons p563 (.cons p17321 .nil)))) (by decide +kernel)
private theorem row13339 : Covered 13339 13340 :=
  one (certified_pair (j:=13339) (d:=75) p2847502967 p2847503117 (by decide +kernel))
private theorem p6211 : Nat.Prime 6211 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p45853 : Nat.Prime 45853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p3821 .nil))) (by decide +kernel)
private theorem p2847929831 : Nat.Prime 2847929831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (6211, 1), (45853, 1)]) (.cons p2 (.cons p5 (.cons p6211 (.cons p45853 .nil)))) (by decide +kernel)
private theorem p1831 : Nat.Prime 1831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p137 : Nat.Prime 137 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1)]) (.cons p2 (.cons p17 .nil)) (by decide +kernel)
private theorem p9043 : Nat.Prime 9043 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p2847930077 : Nat.Prime 2847930077 :=
  certified_prime (a:=5) (f:=[(2, 2), (43, 1), (1831, 1), (9043, 1)]) (.cons p2 (.cons p43 (.cons p1831 (.cons p9043 .nil)))) (by decide +kernel)
private theorem row13340 : Covered 13340 13341 :=
  one (certified_pair (j:=13340) (d:=123) p2847929831 p2847930077 (by decide +kernel))
private theorem p503 : Nat.Prime 503 :=
  certified_prime (a:=5) (f:=[(2, 1), (251, 1)]) (.cons p2 (.cons p251 .nil)) (by decide +kernel)
private theorem p87523 : Nat.Prime 87523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p503 .nil)))) (by decide +kernel)
private theorem p350093 : Nat.Prime 350093 :=
  certified_prime (a:=2) (f:=[(2, 2), (87523, 1)]) (.cons p2 (.cons p87523 .nil)) (by decide +kernel)
private theorem p2848356649 : Nat.Prime 2848356649 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (113, 1), (350093, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p350093 .nil)))) (by decide +kernel)
private theorem p223 : Nat.Prime 223 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p5897 : Nat.Prime 5897 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (67, 1)]) (.cons p2 (.cons p11 (.cons p67 .nil))) (by decide +kernel)
private theorem p2848357147 : Nat.Prime 2848357147 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 2), (223, 1), (5897, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p223 (.cons p5897 .nil))))) (by decide +kernel)
private theorem row13341 : Covered 13341 13342 :=
  one (certified_pair (j:=13341) (d:=249) p2848356649 p2848357147 (by decide +kernel))
private theorem p1123 : Nat.Prime 1123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p55147 : Nat.Prime 55147 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p101 .nil))))) (by decide +kernel)
private theorem p2848783727 : Nat.Prime 2848783727 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (1123, 1), (55147, 1)]) (.cons p2 (.cons p23 (.cons p1123 (.cons p55147 .nil)))) (by decide +kernel)
private theorem p337 : Nat.Prime 337 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p8089 : Nat.Prime 8089 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p337 .nil))) (by decide +kernel)
private theorem p17609 : Nat.Prime 17609 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (71, 1)]) (.cons p2 (.cons p31 (.cons p71 .nil))) (by decide +kernel)
private theorem p2848784021 : Nat.Prime 2848784021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (8089, 1), (17609, 1)]) (.cons p2 (.cons p5 (.cons p8089 (.cons p17609 .nil)))) (by decide +kernel)
private theorem row13342 : Covered 13342 13343 :=
  one (certified_pair (j:=13342) (d:=147) p2848783727 p2848784021 (by decide +kernel))
private theorem p313 : Nat.Prime 313 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p1879 : Nat.Prime 1879 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (313, 1)]) (.cons p2 (.cons p3 (.cons p313 .nil))) (by decide +kernel)
private theorem p61939357 : Nat.Prime 61939357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (67, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p67 (.cons p1879 .nil))))) (by decide +kernel)
private theorem p2849210423 : Nat.Prime 2849210423 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (61939357, 1)]) (.cons p2 (.cons p23 (.cons p61939357 .nil))) (by decide +kernel)
private theorem p1493 : Nat.Prime 1493 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1)]) (.cons p2 (.cons p373 .nil)) (by decide +kernel)
private theorem p95419 : Nat.Prime 95419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (19, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2849211341 : Nat.Prime 2849211341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1493, 1), (95419, 1)]) (.cons p2 (.cons p5 (.cons p1493 (.cons p95419 .nil)))) (by decide +kernel)
private theorem row13343 : Covered 13343 13344 :=
  one (certified_pair (j:=13343) (d:=459) p2849210423 p2849211341 (by decide +kernel))
private theorem p668929 : Nat.Prime 668929 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1), (13, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2849637541 : Nat.Prime 2849637541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (71, 1), (668929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p668929 .nil))))) (by decide +kernel)
private theorem p499 : Nat.Prime 499 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p743 : Nat.Prime 743 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p53 .nil))) (by decide +kernel)
private theorem p2849638303 : Nat.Prime 2849638303 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (61, 1), (499, 1), (743, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p499 (.cons p743 .nil)))))) (by decide +kernel)
private theorem row13344 : Covered 13344 13345 :=
  one (certified_pair (j:=13344) (d:=381) p2849637541 p2849638303 (by decide +kernel))
private theorem p25447003 : Nat.Prime 25447003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (9043, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p9043 .nil))))) (by decide +kernel)
private theorem p2850064337 : Nat.Prime 2850064337 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (25447003, 1)]) (.cons p2 (.cons p7 (.cons p25447003 .nil))) (by decide +kernel)
private theorem p1553 : Nat.Prime 1553 :=
  certified_prime (a:=3) (f:=[(2, 4), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p57001313 : Nat.Prime 57001313 :=
  certified_prime (a:=3) (f:=[(2, 5), (31, 1), (37, 1), (1553, 1)]) (.cons p2 (.cons p31 (.cons p37 (.cons p1553 .nil)))) (by decide +kernel)
private theorem p2850065651 : Nat.Prime 2850065651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (57001313, 1)]) (.cons p2 (.cons p5 (.cons p57001313 .nil))) (by decide +kernel)
private theorem row13345 : Covered 13345 13346 :=
  one (certified_pair (j:=13345) (d:=657) p2850064337 p2850065651 (by decide +kernel))
private theorem p6263 : Nat.Prime 6263 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (101, 1)]) (.cons p2 (.cons p31 (.cons p101 .nil))) (by decide +kernel)
private theorem p5689 : Nat.Prime 5689 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p56891 : Nat.Prime 56891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (5689, 1)]) (.cons p2 (.cons p5 (.cons p5689 .nil))) (by decide +kernel)
private theorem p113783 : Nat.Prime 113783 :=
  certified_prime (a:=5) (f:=[(2, 1), (56891, 1)]) (.cons p2 (.cons p56891 .nil)) (by decide +kernel)
private theorem p2850491717 : Nat.Prime 2850491717 :=
  certified_prime (a:=2) (f:=[(2, 2), (6263, 1), (113783, 1)]) (.cons p2 (.cons p6263 (.cons p113783 .nil))) (by decide +kernel)
private theorem p1873 : Nat.Prime 1873 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p5107 : Nat.Prime 5107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2850492479 : Nat.Prime 2850492479 :=
  certified_prime (a:=7) (f:=[(2, 1), (149, 1), (1873, 1), (5107, 1)]) (.cons p2 (.cons p149 (.cons p1873 (.cons p5107 .nil)))) (by decide +kernel)
private theorem row13346 : Covered 13346 13347 :=
  one (certified_pair (j:=13346) (d:=381) p2850491717 p2850492479 (by decide +kernel))
private theorem p307 : Nat.Prime 307 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p593 : Nat.Prime 593 :=
  certified_prime (a:=3) (f:=[(2, 4), (37, 1)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p2850918661 : Nat.Prime 2850918661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (29, 1), (307, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p307 (.cons p593 .nil)))))) (by decide +kernel)
private theorem p1489 : Nat.Prime 1489 :=
  certified_prime (a:=14) (f:=[(2, 4), (3, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p991 : Nat.Prime 991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p45587 : Nat.Prime 45587 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (991, 1)]) (.cons p2 (.cons p23 (.cons p991 .nil))) (by decide +kernel)
private theorem p2850919807 : Nat.Prime 2850919807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (1489, 1), (45587, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1489 (.cons p45587 .nil))))) (by decide +kernel)
private theorem row13347 : Covered 13347 13348 :=
  one (certified_pair (j:=13347) (d:=573) p2850918661 p2850919807 (by decide +kernel))
private theorem p523 : Nat.Prime 523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p2851345793 : Nat.Prime 2851345793 :=
  certified_prime (a:=3) (f:=[(2, 7), (191, 1), (223, 1), (523, 1)]) (.cons p2 (.cons p191 (.cons p223 (.cons p523 .nil)))) (by decide +kernel)
private theorem p487 : Nat.Prime 487 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2939533 : Nat.Prime 2939533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (487, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p487 (.cons p503 .nil)))) (by decide +kernel)
private theorem p2851347011 : Nat.Prime 2851347011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (97, 1), (2939533, 1)]) (.cons p2 (.cons p5 (.cons p97 (.cons p2939533 .nil)))) (by decide +kernel)
private theorem row13348 : Covered 13348 13349 :=
  one (certified_pair (j:=13348) (d:=609) p2851345793 p2851347011 (by decide +kernel))
private theorem p607 : Nat.Prime 607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p32779 : Nat.Prime 32779 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (607, 1)]) (.cons p2 (.cons p3 (.cons p607 .nil))) (by decide +kernel)
private theorem p285177301 : Nat.Prime 285177301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (29, 1), (32779, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p32779 .nil))))) (by decide +kernel)
private theorem p2851773011 : Nat.Prime 2851773011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (285177301, 1)]) (.cons p2 (.cons p5 (.cons p285177301 .nil))) (by decide +kernel)
private theorem p331 : Nat.Prime 331 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p1987 : Nat.Prime 1987 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p331 .nil))) (by decide +kernel)
private theorem p2851774193 : Nat.Prime 2851774193 :=
  certified_prime (a:=3) (f:=[(2, 4), (271, 1), (331, 1), (1987, 1)]) (.cons p2 (.cons p271 (.cons p331 (.cons p1987 .nil)))) (by decide +kernel)
private theorem row13349 : Covered 13349 13350 :=
  one (certified_pair (j:=13349) (d:=591) p2851773011 p2851774193 (by decide +kernel))
private theorem p310697 : Nat.Prime 310697 :=
  certified_prime (a:=3) (f:=[(2, 3), (71, 1), (547, 1)]) (.cons p2 (.cons p71 (.cons p547 .nil))) (by decide +kernel)
private theorem p5592547 : Nat.Prime 5592547 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (310697, 1)]) (.cons p2 (.cons p3 (.cons p310697 .nil))) (by decide +kernel)
private theorem p2852198971 : Nat.Prime 2852198971 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (17, 1), (5592547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p5592547 .nil))))) (by decide +kernel)
private theorem p269 : Nat.Prime 269 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1)]) (.cons p2 (.cons p67 .nil)) (by decide +kernel)
private theorem p63113 : Nat.Prime 63113 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 3), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2852202697 : Nat.Prime 2852202697 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (269, 1), (63113, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p269 (.cons p63113 .nil))))) (by decide +kernel)
private theorem row13350 : Covered 13350 13351 :=
  one (certified_pair (j:=13350) (d:=1863) p2852198971 p2852202697 (by decide +kernel))
private theorem p809 : Nat.Prime 809 :=
  certified_prime (a:=3) (f:=[(2, 3), (101, 1)]) (.cons p2 (.cons p101 .nil)) (by decide +kernel)
private theorem p26713 : Nat.Prime 26713 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p129664903 : Nat.Prime 129664903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (809, 1), (26713, 1)]) (.cons p2 (.cons p3 (.cons p809 (.cons p26713 .nil)))) (by decide +kernel)
private theorem p2852627867 : Nat.Prime 2852627867 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (129664903, 1)]) (.cons p2 (.cons p11 (.cons p129664903 .nil))) (by decide +kernel)
private theorem p7369 : Nat.Prime 7369 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p307 .nil))) (by decide +kernel)
private theorem p2852628329 : Nat.Prime 2852628329 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (53, 1), (83, 1), (7369, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p83 (.cons p7369 .nil))))) (by decide +kernel)
private theorem row13351 : Covered 13351 13352 :=
  one (certified_pair (j:=13351) (d:=231) p2852627867 p2852628329 (by decide +kernel))
private theorem p911 : Nat.Prime 911 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p713263807 : Nat.Prime 713263807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 7), (179, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p179 (.cons p911 .nil)))) (by decide +kernel)
private theorem p2853055229 : Nat.Prime 2853055229 :=
  certified_prime (a:=2) (f:=[(2, 2), (713263807, 1)]) (.cons p2 (.cons p713263807 .nil)) (by decide +kernel)
private theorem p10321 : Nat.Prime 10321 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p3220153 : Nat.Prime 3220153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 1), (10321, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p10321 .nil)))) (by decide +kernel)
private theorem p2853055559 : Nat.Prime 2853055559 :=
  certified_prime (a:=7) (f:=[(2, 1), (443, 1), (3220153, 1)]) (.cons p2 (.cons p443 (.cons p3220153 .nil))) (by decide +kernel)
private theorem row13352 : Covered 13352 13353 :=
  one (certified_pair (j:=13352) (d:=165) p2853055229 p2853055559 (by decide +kernel))
private theorem p103 : Nat.Prime 103 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2853482131 : Nat.Prime 2853482131 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (19, 1), (103, 1), (953, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19 (.cons p103 (.cons p953 .nil))))))) (by decide +kernel)
private theorem p1238491 : Nat.Prime 1238491 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (11, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p139 .nil))))) (by decide +kernel)
private theorem p59447569 : Nat.Prime 59447569 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1238491, 1)]) (.cons p2 (.cons p3 (.cons p1238491 .nil))) (by decide +kernel)
private theorem p2853483313 : Nat.Prime 2853483313 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (59447569, 1)]) (.cons p2 (.cons p3 (.cons p59447569 .nil))) (by decide +kernel)
private theorem row13353 : Covered 13353 13354 :=
  one (certified_pair (j:=13353) (d:=591) p2853482131 p2853483313 (by decide +kernel))
private theorem p1171 : Nat.Prime 1171 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p479 : Nat.Prime 479 :=
  certified_prime (a:=13) (f:=[(2, 1), (239, 1)]) (.cons p2 (.cons p239 .nil)) (by decide +kernel)
private theorem p609289 : Nat.Prime 609289 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (53, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p479 .nil)))) (by decide +kernel)
private theorem p2853909677 : Nat.Prime 2853909677 :=
  certified_prime (a:=2) (f:=[(2, 2), (1171, 1), (609289, 1)]) (.cons p2 (.cons p1171 (.cons p609289 .nil))) (by decide +kernel)
private theorem p1138831 : Nat.Prime 1138831 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1), (17, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p29 .nil))))))) (by decide +kernel)
private theorem p2853910487 : Nat.Prime 2853910487 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (179, 1), (1138831, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p1138831 .nil)))) (by decide +kernel)
private theorem row13354 : Covered 13354 13355 :=
  one (certified_pair (j:=13354) (d:=405) p2853909677 p2853910487 (by decide +kernel))
private theorem p10194061 : Nat.Prime 10194061 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (83, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p83 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p2854337081 : Nat.Prime 2854337081 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (7, 1), (10194061, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p10194061 .nil)))) (by decide +kernel)
private theorem p4651 : Nat.Prime 4651 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p5078893 : Nat.Prime 5078893 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (4651, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p4651 .nil))))) (by decide +kernel)
private theorem p2854337867 : Nat.Prime 2854337867 :=
  certified_prime (a:=2) (f:=[(2, 1), (281, 1), (5078893, 1)]) (.cons p2 (.cons p281 (.cons p5078893 .nil))) (by decide +kernel)
private theorem row13355 : Covered 13355 13356 :=
  one (certified_pair (j:=13355) (d:=393) p2854337081 p2854337867 (by decide +kernel))
private theorem p508327 : Nat.Prime 508327 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7, 3), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p19 .nil))))) (by decide +kernel)
private theorem p2854764433 : Nat.Prime 2854764433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (13, 1), (508327, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p508327 .nil)))) (by decide +kernel)
private theorem p353 : Nat.Prime 353 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p107 : Nat.Prime 107 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p643 : Nat.Prime 643 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p10289 : Nat.Prime 10289 :=
  certified_prime (a:=3) (f:=[(2, 4), (643, 1)]) (.cons p2 (.cons p643 .nil)) (by decide +kernel)
private theorem p2854765363 : Nat.Prime 2854765363 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (131, 1), (353, 1), (10289, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p353 (.cons p10289 .nil))))) (by decide +kernel)
private theorem row13356 : Covered 13356 13357 :=
  one (certified_pair (j:=13356) (d:=465) p2854764433 p2854765363 (by decide +kernel))
private theorem p157 : Nat.Prime 157 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p14479 : Nat.Prime 14479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p127 .nil)))) (by decide +kernel)
private theorem p57917 : Nat.Prime 57917 :=
  certified_prime (a:=2) (f:=[(2, 2), (14479, 1)]) (.cons p2 (.cons p14479 .nil)) (by decide +kernel)
private theorem p2855192267 : Nat.Prime 2855192267 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 2), (57917, 1)]) (.cons p2 (.cons p157 (.cons p57917 .nil))) (by decide +kernel)
private theorem p1740971 : Nat.Prime 1740971 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 2), (11, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p17 (.cons p19 .nil)))))) (by decide +kernel)
private theorem p2855192441 : Nat.Prime 2855192441 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (41, 1), (1740971, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p1740971 .nil)))) (by decide +kernel)
private theorem row13357 : Covered 13357 13358 :=
  one (certified_pair (j:=13357) (d:=87) p2855192267 p2855192441 (by decide +kernel))
private theorem p829 : Nat.Prime 829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p1427809913 : Nat.Prime 1427809913 :=
  certified_prime (a:=3) (f:=[(2, 3), (41, 1), (59, 1), (89, 1), (829, 1)]) (.cons p2 (.cons p41 (.cons p59 (.cons p89 (.cons p829 .nil))))) (by decide +kernel)
private theorem p2855619827 : Nat.Prime 2855619827 :=
  certified_prime (a:=2) (f:=[(2, 1), (1427809913, 1)]) (.cons p2 (.cons p1427809913 .nil)) (by decide +kernel)
private theorem p167 : Nat.Prime 167 :=
  certified_prime (a:=5) (f:=[(2, 1), (83, 1)]) (.cons p2 (.cons p83 .nil)) (by decide +kernel)
private theorem p178476241 : Nat.Prime 178476241 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (61, 1), (73, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p73 (.cons p167 .nil)))))) (by decide +kernel)
private theorem p2855619857 : Nat.Prime 2855619857 :=
  certified_prime (a:=3) (f:=[(2, 4), (178476241, 1)]) (.cons p2 (.cons p178476241 .nil)) (by decide +kernel)
private theorem row13358 : Covered 13358 13359 :=
  one (certified_pair (j:=13358) (d:=15) p2855619827 p2855619857 (by decide +kernel))
private theorem p2856047221 : Nat.Prime 2856047221 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (13, 1), (59, 1), (137, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p59 (.cons p137 (.cons p151 .nil))))))) (by decide +kernel)
private theorem p6181921 : Nat.Prime 6181921 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 6), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2856047503 : Nat.Prime 2856047503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (6181921, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p6181921 .nil))))) (by decide +kernel)
private theorem row13359 : Covered 13359 13360 :=
  one (certified_pair (j:=13359) (d:=141) p2856047221 p2856047503 (by decide +kernel))
private theorem p4241 : Nat.Prime 4241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p877 : Nat.Prime 877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p336769 : Nat.Prime 336769 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (877, 1)]) (.cons p2 (.cons p3 (.cons p877 .nil))) (by decide +kernel)
private theorem p2856474659 : Nat.Prime 2856474659 :=
  certified_prime (a:=2) (f:=[(2, 1), (4241, 1), (336769, 1)]) (.cons p2 (.cons p4241 (.cons p336769 .nil))) (by decide +kernel)
private theorem p1733 : Nat.Prime 1733 :=
  certified_prime (a:=2) (f:=[(2, 2), (433, 1)]) (.cons p2 (.cons p433 .nil)) (by decide +kernel)
private theorem p3467 : Nat.Prime 3467 :=
  certified_prime (a:=2) (f:=[(2, 1), (1733, 1)]) (.cons p2 (.cons p1733 .nil)) (by decide +kernel)
private theorem p613 : Nat.Prime 613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p25747 : Nat.Prime 25747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (613, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p613 .nil)))) (by decide +kernel)
private theorem p2856475169 : Nat.Prime 2856475169 :=
  certified_prime (a:=3) (f:=[(2, 5), (3467, 1), (25747, 1)]) (.cons p2 (.cons p3467 (.cons p25747 .nil))) (by decide +kernel)
private theorem row13360 : Covered 13360 13361 :=
  one (certified_pair (j:=13360) (d:=255) p2856474659 p2856475169 (by decide +kernel))
private theorem p3877 : Nat.Prime 3877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 .nil)))) (by decide +kernel)
private theorem p155081 : Nat.Prime 155081 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (3877, 1)]) (.cons p2 (.cons p5 (.cons p3877 .nil))) (by decide +kernel)
private theorem p2856902183 : Nat.Prime 2856902183 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (151, 1), (155081, 1)]) (.cons p2 (.cons p61 (.cons p151 (.cons p155081 .nil)))) (by decide +kernel)
private theorem p661 : Nat.Prime 661 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p60029 : Nat.Prime 60029 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (349, 1)]) (.cons p2 (.cons p43 (.cons p349 .nil))) (by decide +kernel)
private theorem p1080523 : Nat.Prime 1080523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (60029, 1)]) (.cons p2 (.cons p3 (.cons p60029 .nil))) (by decide +kernel)
private theorem p2856902813 : Nat.Prime 2856902813 :=
  certified_prime (a:=2) (f:=[(2, 2), (661, 1), (1080523, 1)]) (.cons p2 (.cons p661 (.cons p1080523 .nil))) (by decide +kernel)
private theorem row13361 : Covered 13361 13362 :=
  one (certified_pair (j:=13361) (d:=315) p2856902183 p2856902813 (by decide +kernel))
private theorem p4243 : Nat.Prime 4243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 .nil)))) (by decide +kernel)
private theorem p112237 : Nat.Prime 112237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p199 .nil)))) (by decide +kernel)
private theorem p2857329547 : Nat.Prime 2857329547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4243, 1), (112237, 1)]) (.cons p2 (.cons p3 (.cons p4243 (.cons p112237 .nil)))) (by decide +kernel)
private theorem p1117 : Nat.Prime 1117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p21317 : Nat.Prime 21317 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 2)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p2857330681 : Nat.Prime 2857330681 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (1117, 1), (21317, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1117 (.cons p21317 .nil))))) (by decide +kernel)
private theorem row13362 : Covered 13362 13363 :=
  one (certified_pair (j:=13362) (d:=567) p2857329547 p2857330681 (by decide +kernel))
private theorem p11519 : Nat.Prime 11519 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (443, 1)]) (.cons p2 (.cons p13 (.cons p443 .nil))) (by decide +kernel)
private theorem p23039 : Nat.Prime 23039 :=
  certified_prime (a:=7) (f:=[(2, 1), (11519, 1)]) (.cons p2 (.cons p11519 .nil)) (by decide +kernel)
private theorem p2857757561 : Nat.Prime 2857757561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (443, 1), (23039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p443 (.cons p23039 .nil))))) (by decide +kernel)
private theorem p757 : Nat.Prime 757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p684329 : Nat.Prime 684329 :=
  certified_prime (a:=3) (f:=[(2, 3), (113, 1), (757, 1)]) (.cons p2 (.cons p113 (.cons p757 .nil))) (by decide +kernel)
private theorem p49271689 : Nat.Prime 49271689 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (684329, 1)]) (.cons p2 (.cons p3 (.cons p684329 .nil))) (by decide +kernel)
private theorem p2857757963 : Nat.Prime 2857757963 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (49271689, 1)]) (.cons p2 (.cons p29 (.cons p49271689 .nil))) (by decide +kernel)
private theorem row13363 : Covered 13363 13364 :=
  one (certified_pair (j:=13363) (d:=201) p2857757561 p2857757963 (by decide +kernel))
private theorem p35869 : Nat.Prime 35869 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (7, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2858185397 : Nat.Prime 2858185397 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (1811, 1), (35869, 1)]) (.cons p2 (.cons p11 (.cons p1811 (.cons p35869 .nil)))) (by decide +kernel)
private theorem p20399 : Nat.Prime 20399 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2858185487 : Nat.Prime 2858185487 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (17, 1), (317, 1), (20399, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p317 (.cons p20399 .nil))))) (by decide +kernel)
private theorem row13364 : Covered 13364 13365 :=
  one (certified_pair (j:=13364) (d:=45) p2858185397 p2858185487 (by decide +kernel))
private theorem p2939 : Nat.Prime 2939 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (113, 1)]) (.cons p2 (.cons p13 (.cons p113 .nil))) (by decide +kernel)
private theorem p25075549 : Nat.Prime 25075549 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 3), (79, 1), (2939, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p2939 .nil)))) (by decide +kernel)
private theorem p2858612587 : Nat.Prime 2858612587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (25075549, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p25075549 .nil)))) (by decide +kernel)
private theorem p1103 : Nat.Prime 1103 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (29, 1)]) (.cons p2 (.cons p19 (.cons p29 .nil))) (by decide +kernel)
private theorem p6619 : Nat.Prime 6619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1103, 1)]) (.cons p2 (.cons p3 (.cons p1103 .nil))) (by decide +kernel)
private theorem p2858613721 : Nat.Prime 2858613721 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (59, 1), (61, 1), (6619, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 (.cons p61 (.cons p6619 .nil)))))) (by decide +kernel)
private theorem row13365 : Covered 13365 13366 :=
  one (certified_pair (j:=13365) (d:=567) p2858612587 p2858613721 (by decide +kernel))
private theorem p521 : Nat.Prime 521 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p641 : Nat.Prime 641 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p12821 : Nat.Prime 12821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p641 .nil))) (by decide +kernel)
private theorem p25643 : Nat.Prime 25643 :=
  certified_prime (a:=2) (f:=[(2, 1), (12821, 1)]) (.cons p2 (.cons p12821 .nil)) (by decide +kernel)
private theorem p2859040643 : Nat.Prime 2859040643 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (521, 1), (25643, 1)]) (.cons p2 (.cons p107 (.cons p521 (.cons p25643 .nil)))) (by decide +kernel)
private theorem p5051 : Nat.Prime 5051 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (101, 1)]) (.cons p2 (.cons p5 (.cons p101 .nil))) (by decide +kernel)
private theorem p30307 : Nat.Prime 30307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5051, 1)]) (.cons p2 (.cons p3 (.cons p5051 .nil))) (by decide +kernel)
private theorem p2859041153 : Nat.Prime 2859041153 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (67, 1), (30307, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p30307 .nil)))) (by decide +kernel)
private theorem row13366 : Covered 13366 13367 :=
  one (certified_pair (j:=13366) (d:=255) p2859040643 p2859041153 (by decide +kernel))
private theorem p557 : Nat.Prime 557 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1)]) (.cons p2 (.cons p139 .nil)) (by decide +kernel)
private theorem p3343 : Nat.Prime 3343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p557 .nil))) (by decide +kernel)
private theorem p178716781 : Nat.Prime 178716781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 5), (5, 1), (11, 1), (3343, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p3343 .nil))))) (by decide +kernel)
private theorem p2859468497 : Nat.Prime 2859468497 :=
  certified_prime (a:=3) (f:=[(2, 4), (178716781, 1)]) (.cons p2 (.cons p178716781 .nil)) (by decide +kernel)
private theorem p26699 : Nat.Prime 26699 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1907, 1)]) (.cons p2 (.cons p7 (.cons p1907 .nil))) (by decide +kernel)
private theorem p480583 : Nat.Prime 480583 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (26699, 1)]) (.cons p2 (.cons p3 (.cons p26699 .nil))) (by decide +kernel)
private theorem p2859468851 : Nat.Prime 2859468851 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (7, 1), (17, 1), (480583, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p480583 .nil))))) (by decide +kernel)
private theorem row13367 : Covered 13367 13368 :=
  one (certified_pair (j:=13367) (d:=177) p2859468497 p2859468851 (by decide +kernel))
private theorem p318403 : Nat.Prime 318403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2), (19, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2859895747 : Nat.Prime 2859895747 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (499, 1), (318403, 1)]) (.cons p2 (.cons p3 (.cons p499 (.cons p318403 .nil)))) (by decide +kernel)
private theorem p19913 : Nat.Prime 19913 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (131, 1)]) (.cons p2 (.cons p19 (.cons p131 .nil))) (by decide +kernel)
private theorem p39827 : Nat.Prime 39827 :=
  certified_prime (a:=2) (f:=[(2, 1), (19913, 1)]) (.cons p2 (.cons p19913 .nil)) (by decide +kernel)
private theorem p2859897217 : Nat.Prime 2859897217 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (11, 1), (17, 1), (39827, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p39827 .nil))))) (by decide +kernel)
private theorem row13368 : Covered 13368 13369 :=
  one (certified_pair (j:=13368) (d:=735) p2859895747 p2859897217 (by decide +kernel))
private theorem p138581 : Nat.Prime 138581 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 2), (41, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p41 .nil)))) (by decide +kernel)
private theorem p277163 : Nat.Prime 277163 :=
  certified_prime (a:=2) (f:=[(2, 1), (138581, 1)]) (.cons p2 (.cons p138581 .nil)) (by decide +kernel)
private theorem p3325957 : Nat.Prime 3325957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (277163, 1)]) (.cons p2 (.cons p3 (.cons p277163 .nil))) (by decide +kernel)
private theorem p33259571 : Nat.Prime 33259571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (3325957, 1)]) (.cons p2 (.cons p5 (.cons p3325957 .nil))) (by decide +kernel)
private theorem p2860323107 : Nat.Prime 2860323107 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (33259571, 1)]) (.cons p2 (.cons p43 (.cons p33259571 .nil))) (by decide +kernel)
private theorem p491 : Nat.Prime 491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p983 : Nat.Prime 983 :=
  certified_prime (a:=5) (f:=[(2, 1), (491, 1)]) (.cons p2 (.cons p491 .nil)) (by decide +kernel)
private theorem p90931 : Nat.Prime 90931 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p433 .nil))))) (by decide +kernel)
private theorem p2860325537 : Nat.Prime 2860325537 :=
  certified_prime (a:=3) (f:=[(2, 5), (983, 1), (90931, 1)]) (.cons p2 (.cons p983 (.cons p90931 .nil))) (by decide +kernel)
private theorem row13369 : Covered 13369 13370 :=
  one (certified_pair (j:=13369) (d:=1215) p2860323107 p2860325537 (by decide +kernel))
private theorem p2131 : Nat.Prime 2131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p230149 : Nat.Prime 230149 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 3), (2131, 1)]) (.cons p2 (.cons p3 (.cons p2131 .nil))) (by decide +kernel)
private theorem p2860752071 : Nat.Prime 2860752071 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (113, 1), (230149, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p113 (.cons p230149 .nil))))) (by decide +kernel)
private theorem p1321 : Nat.Prime 1321 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p15923 : Nat.Prime 15923 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (419, 1)]) (.cons p2 (.cons p19 (.cons p419 .nil))) (by decide +kernel)
private theorem p31847 : Nat.Prime 31847 :=
  certified_prime (a:=5) (f:=[(2, 1), (15923, 1)]) (.cons p2 (.cons p15923 .nil)) (by decide +kernel)
private theorem p2860752317 : Nat.Prime 2860752317 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (1321, 1), (31847, 1)]) (.cons p2 (.cons p17 (.cons p1321 (.cons p31847 .nil)))) (by decide +kernel)
private theorem row13370 : Covered 13370 13371 :=
  one (certified_pair (j:=13370) (d:=123) p2860752071 p2860752317 (by decide +kernel))
private theorem p4889 : Nat.Prime 4889 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p6967 : Nat.Prime 6967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p2861179693 : Nat.Prime 2861179693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (4889, 1), (6967, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4889 (.cons p6967 .nil))))) (by decide +kernel)
private theorem p821 : Nat.Prime 821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p41 .nil))) (by decide +kernel)
private theorem p6569 : Nat.Prime 6569 :=
  certified_prime (a:=3) (f:=[(2, 3), (821, 1)]) (.cons p2 (.cons p821 .nil)) (by decide +kernel)
private theorem p2861180503 : Nat.Prime 2861180503 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (229, 1), (317, 1), (6569, 1)]) (.cons p2 (.cons p3 (.cons p229 (.cons p317 (.cons p6569 .nil))))) (by decide +kernel)
private theorem row13371 : Covered 13371 13372 :=
  one (certified_pair (j:=13371) (d:=405) p2861179693 p2861180503 (by decide +kernel))
private theorem p8861 : Nat.Prime 8861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p443 .nil))) (by decide +kernel)
private theorem p6167257 : Nat.Prime 6167257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (29, 1), (8861, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p8861 .nil)))) (by decide +kernel)
private theorem p357700907 : Nat.Prime 357700907 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (6167257, 1)]) (.cons p2 (.cons p29 (.cons p6167257 .nil))) (by decide +kernel)
private theorem p2861607257 : Nat.Prime 2861607257 :=
  certified_prime (a:=3) (f:=[(2, 3), (357700907, 1)]) (.cons p2 (.cons p357700907 .nil)) (by decide +kernel)
private theorem p1877 : Nat.Prime 1877 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (67, 1)]) (.cons p2 (.cons p7 (.cons p67 .nil))) (by decide +kernel)
private theorem p442973 : Nat.Prime 442973 :=
  certified_prime (a:=2) (f:=[(2, 2), (59, 1), (1877, 1)]) (.cons p2 (.cons p59 (.cons p1877 .nil))) (by decide +kernel)
private theorem p885947 : Nat.Prime 885947 :=
  certified_prime (a:=2) (f:=[(2, 1), (442973, 1)]) (.cons p2 (.cons p442973 .nil)) (by decide +kernel)
private theorem p2861608811 : Nat.Prime 2861608811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (19, 1), (885947, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p885947 .nil))))) (by decide +kernel)
private theorem row13372 : Covered 13372 13373 :=
  one (certified_pair (j:=13372) (d:=777) p2861607257 p2861608811 (by decide +kernel))
private theorem p14797 : Nat.Prime 14797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p2862035741 : Nat.Prime 2862035741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (509, 1), (14797, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p509 (.cons p14797 .nil))))) (by decide +kernel)
private theorem p367 : Nat.Prime 367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p2203 : Nat.Prime 2203 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p383 : Nat.Prime 383 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p81197 : Nat.Prime 81197 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (383, 1)]) (.cons p2 (.cons p53 (.cons p383 .nil))) (by decide +kernel)
private theorem p649577 : Nat.Prime 649577 :=
  certified_prime (a:=3) (f:=[(2, 3), (81197, 1)]) (.cons p2 (.cons p81197 .nil)) (by decide +kernel)
private theorem p2862036263 : Nat.Prime 2862036263 :=
  certified_prime (a:=5) (f:=[(2, 1), (2203, 1), (649577, 1)]) (.cons p2 (.cons p2203 (.cons p649577 .nil))) (by decide +kernel)
private theorem row13373 : Covered 13373 13374 :=
  one (certified_pair (j:=13373) (d:=261) p2862035741 p2862036263 (by decide +kernel))
private theorem p3373 : Nat.Prime 3373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p281 .nil))) (by decide +kernel)
private theorem p14908661 : Nat.Prime 14908661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (17, 1), (3373, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p3373 .nil))))) (by decide +kernel)
private theorem p2862462913 : Nat.Prime 2862462913 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (14908661, 1)]) (.cons p2 (.cons p3 (.cons p14908661 .nil))) (by decide +kernel)
private theorem p463 : Nat.Prime 463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p206081 : Nat.Prime 206081 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p2862465091 : Nat.Prime 2862465091 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (463, 1), (206081, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p463 (.cons p206081 .nil))))) (by decide +kernel)
private theorem row13374 : Covered 13374 13375 :=
  one (certified_pair (j:=13374) (d:=1089) p2862462913 p2862465091 (by decide +kernel))
private theorem p2137 : Nat.Prime 2137 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p25763 : Nat.Prime 25763 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (1171, 1)]) (.cons p2 (.cons p11 (.cons p1171 .nil))) (by decide +kernel)
private theorem p669839 : Nat.Prime 669839 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (25763, 1)]) (.cons p2 (.cons p13 (.cons p25763 .nil))) (by decide +kernel)
private theorem p2862891887 : Nat.Prime 2862891887 :=
  certified_prime (a:=5) (f:=[(2, 1), (2137, 1), (669839, 1)]) (.cons p2 (.cons p2137 (.cons p669839 .nil))) (by decide +kernel)
private theorem p389 : Nat.Prime 389 :=
  certified_prime (a:=2) (f:=[(2, 2), (97, 1)]) (.cons p2 (.cons p97 .nil)) (by decide +kernel)
private theorem p12689 : Nat.Prime 12689 :=
  certified_prime (a:=3) (f:=[(2, 4), (13, 1), (61, 1)]) (.cons p2 (.cons p13 (.cons p61 .nil))) (by decide +kernel)
private theorem p2862892181 : Nat.Prime 2862892181 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (389, 1), (12689, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p389 (.cons p12689 .nil))))) (by decide +kernel)
private theorem row13375 : Covered 13375 13376 :=
  one (certified_pair (j:=13375) (d:=147) p2862891887 p2862892181 (by decide +kernel))
private theorem p359 : Nat.Prime 359 :=
  certified_prime (a:=7) (f:=[(2, 1), (179, 1)]) (.cons p2 (.cons p179 .nil)) (by decide +kernel)
private theorem p719 : Nat.Prime 719 :=
  certified_prime (a:=11) (f:=[(2, 1), (359, 1)]) (.cons p2 (.cons p359 .nil)) (by decide +kernel)
private theorem p5531 : Nat.Prime 5531 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p99559 : Nat.Prime 99559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5531, 1)]) (.cons p2 (.cons p3 (.cons p5531 .nil))) (by decide +kernel)
private theorem p995591 : Nat.Prime 995591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (99559, 1)]) (.cons p2 (.cons p5 (.cons p99559 .nil))) (by decide +kernel)
private theorem p2863319717 : Nat.Prime 2863319717 :=
  certified_prime (a:=2) (f:=[(2, 2), (719, 1), (995591, 1)]) (.cons p2 (.cons p719 (.cons p995591 .nil))) (by decide +kernel)
private theorem p28393 : Nat.Prime 28393 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (7, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1483 : Nat.Prime 1483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p50423 : Nat.Prime 50423 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1483, 1)]) (.cons p2 (.cons p17 (.cons p1483 .nil))) (by decide +kernel)
private theorem p2863320479 : Nat.Prime 2863320479 :=
  certified_prime (a:=13) (f:=[(2, 1), (28393, 1), (50423, 1)]) (.cons p2 (.cons p28393 (.cons p50423 .nil))) (by decide +kernel)
private theorem row13376 : Covered 13376 13377 :=
  one (certified_pair (j:=13376) (d:=381) p2863319717 p2863320479 (by decide +kernel))
private theorem p2863748161 : Nat.Prime 2863748161 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 2), (5, 1), (7, 3), (13, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p223 .nil)))))) (by decide +kernel)
private theorem p203449 : Nat.Prime 203449 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (7, 2), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p28075963 : Nat.Prime 28075963 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (203449, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p203449 .nil)))) (by decide +kernel)
private theorem p2863748227 : Nat.Prime 2863748227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (28075963, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p28075963 .nil)))) (by decide +kernel)
private theorem row13377 : Covered 13377 13378 :=
  one (certified_pair (j:=13377) (d:=33) p2863748161 p2863748227 (by decide +kernel))
private theorem p2551 : Nat.Prime 2551 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p9203 : Nat.Prime 9203 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p43 (.cons p107 .nil))) (by decide +kernel)
private theorem p2864176067 : Nat.Prime 2864176067 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (2551, 1), (9203, 1)]) (.cons p2 (.cons p61 (.cons p2551 (.cons p9203 .nil)))) (by decide +kernel)
private theorem p201589 : Nat.Prime 201589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (107, 1), (157, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p157 .nil)))) (by decide +kernel)
private theorem p44752759 : Nat.Prime 44752759 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (37, 1), (201589, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p201589 .nil)))) (by decide +kernel)
private theorem p2864176577 : Nat.Prime 2864176577 :=
  certified_prime (a:=3) (f:=[(2, 6), (44752759, 1)]) (.cons p2 (.cons p44752759 .nil)) (by decide +kernel)
private theorem row13378 : Covered 13378 13379 :=
  one (certified_pair (j:=13378) (d:=255) p2864176067 p2864176577 (by decide +kernel))
private theorem p5846131 : Nat.Prime 5846131 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1), (3821, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p3821 .nil))))) (by decide +kernel)
private theorem p2864604191 : Nat.Prime 2864604191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (5846131, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p5846131 .nil)))) (by decide +kernel)
private theorem p857 : Nat.Prime 857 :=
  certified_prime (a:=3) (f:=[(2, 3), (107, 1)]) (.cons p2 (.cons p107 .nil)) (by decide +kernel)
private theorem p1063 : Nat.Prime 1063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p6379 : Nat.Prime 6379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1063, 1)]) (.cons p2 (.cons p3 (.cons p1063 .nil))) (by decide +kernel)
private theorem p2864604773 : Nat.Prime 2864604773 :=
  certified_prime (a:=2) (f:=[(2, 2), (131, 1), (857, 1), (6379, 1)]) (.cons p2 (.cons p131 (.cons p857 (.cons p6379 .nil)))) (by decide +kernel)
private theorem row13379 : Covered 13379 13380 :=
  one (certified_pair (j:=13379) (d:=291) p2864604191 p2864604773 (by decide +kernel))
private theorem p9745009 : Nat.Prime 9745009 :=
  certified_prime (a:=22) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (23, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 (.cons p97 .nil)))))) (by decide +kernel)
private theorem p2865032647 : Nat.Prime 2865032647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (9745009, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p9745009 .nil)))) (by decide +kernel)
private theorem p1571 : Nat.Prime 1571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (157, 1)]) (.cons p2 (.cons p5 (.cons p157 .nil))) (by decide +kernel)
private theorem p6079 : Nat.Prime 6079 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p2865032701 : Nat.Prime 2865032701 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (1571, 1), (6079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1571 (.cons p6079 .nil))))) (by decide +kernel)
private theorem row13380 : Covered 13380 13381 :=
  one (certified_pair (j:=13380) (d:=27) p2865032647 p2865032701 (by decide +kernel))
private theorem p1187 : Nat.Prime 1187 :=
  certified_prime (a:=2) (f:=[(2, 1), (593, 1)]) (.cons p2 (.cons p593 .nil)) (by decide +kernel)
private theorem p6781 : Nat.Prime 6781 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p113 .nil)))) (by decide +kernel)
private theorem p2865460733 : Nat.Prime 2865460733 :=
  certified_prime (a:=2) (f:=[(2, 2), (89, 1), (1187, 1), (6781, 1)]) (.cons p2 (.cons p89 (.cons p1187 (.cons p6781 .nil)))) (by decide +kernel)
private theorem p5347 : Nat.Prime 5347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p32083 : Nat.Prime 32083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5347, 1)]) (.cons p2 (.cons p3 (.cons p5347 .nil))) (by decide +kernel)
private theorem p2791 : Nat.Prime 2791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p44657 : Nat.Prime 44657 :=
  certified_prime (a:=3) (f:=[(2, 4), (2791, 1)]) (.cons p2 (.cons p2791 .nil)) (by decide +kernel)
private theorem p2865461063 : Nat.Prime 2865461063 :=
  certified_prime (a:=5) (f:=[(2, 1), (32083, 1), (44657, 1)]) (.cons p2 (.cons p32083 (.cons p44657 .nil))) (by decide +kernel)
private theorem row13381 : Covered 13381 13382 :=
  one (certified_pair (j:=13381) (d:=165) p2865460733 p2865461063 (by decide +kernel))
private theorem p619 : Nat.Prime 619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p2477 : Nat.Prime 2477 :=
  certified_prime (a:=2) (f:=[(2, 2), (619, 1)]) (.cons p2 (.cons p619 .nil)) (by decide +kernel)
private theorem p28658891 : Nat.Prime 28658891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (89, 1), (2477, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p89 (.cons p2477 .nil))))) (by decide +kernel)
private theorem p57317783 : Nat.Prime 57317783 :=
  certified_prime (a:=5) (f:=[(2, 1), (28658891, 1)]) (.cons p2 (.cons p28658891 .nil)) (by decide +kernel)
private theorem p2865889151 : Nat.Prime 2865889151 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (57317783, 1)]) (.cons p2 (.cons p5 (.cons p57317783 .nil))) (by decide +kernel)
private theorem p2865889157 : Nat.Prime 2865889157 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (29, 2), (71, 2)]) (.cons p2 (.cons p13 (.cons p29 (.cons p71 .nil)))) (by decide +kernel)
private theorem row13382 : Covered 13382 13383 :=
  one (certified_pair (j:=13382) (d:=3) p2865889151 p2865889157 (by decide +kernel))
private theorem p44983 : Nat.Prime 44983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p15923983 : Nat.Prime 15923983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (44983, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p44983 .nil)))) (by decide +kernel)
private theorem p2866316941 : Nat.Prime 2866316941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (15923983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p15923983 .nil)))) (by decide +kernel)
private theorem p1511 : Nat.Prime 1511 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (151, 1)]) (.cons p2 (.cons p5 (.cons p151 .nil))) (by decide +kernel)
private theorem p3023 : Nat.Prime 3023 :=
  certified_prime (a:=5) (f:=[(2, 1), (1511, 1)]) (.cons p2 (.cons p1511 .nil)) (by decide +kernel)
private theorem p471589 : Nat.Prime 471589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p3023 .nil)))) (by decide +kernel)
private theorem p2866317943 : Nat.Prime 2866317943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1013, 1), (471589, 1)]) (.cons p2 (.cons p3 (.cons p1013 (.cons p471589 .nil)))) (by decide +kernel)
private theorem row13383 : Covered 13383 13384 :=
  one (certified_pair (j:=13383) (d:=501) p2866316941 p2866317943 (by decide +kernel))
private theorem p2866745561 : Nat.Prime 2866745561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (2027, 1), (5051, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2027 (.cons p5051 .nil))))) (by decide +kernel)
private theorem p601 : Nat.Prime 601 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2293 : Nat.Prime 2293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p191 .nil))) (by decide +kernel)
private theorem p9173 : Nat.Prime 9173 :=
  certified_prime (a:=2) (f:=[(2, 2), (2293, 1)]) (.cons p2 (.cons p2293 .nil)) (by decide +kernel)
private theorem p1433372981 : Nat.Prime 1433372981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (601, 1), (9173, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p601 (.cons p9173 .nil))))) (by decide +kernel)
private theorem p2866745963 : Nat.Prime 2866745963 :=
  certified_prime (a:=2) (f:=[(2, 1), (1433372981, 1)]) (.cons p2 (.cons p1433372981 .nil)) (by decide +kernel)
private theorem row13384 : Covered 13384 13385 :=
  one (certified_pair (j:=13384) (d:=201) p2866745561 p2866745963 (by decide +kernel))
private theorem p26489 : Nat.Prime 26489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p635737 : Nat.Prime 635737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (26489, 1)]) (.cons p2 (.cons p3 (.cons p26489 .nil))) (by decide +kernel)
private theorem p2867173871 : Nat.Prime 2867173871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (11, 1), (41, 1), (635737, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p635737 .nil))))) (by decide +kernel)
private theorem p13487 : Nat.Prime 13487 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (613, 1)]) (.cons p2 (.cons p11 (.cons p613 .nil))) (by decide +kernel)
private theorem p26573 : Nat.Prime 26573 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (73, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p73 .nil)))) (by decide +kernel)
private theorem p53147 : Nat.Prime 53147 :=
  certified_prime (a:=2) (f:=[(2, 1), (26573, 1)]) (.cons p2 (.cons p26573 .nil)) (by decide +kernel)
private theorem p2867174357 : Nat.Prime 2867174357 :=
  certified_prime (a:=2) (f:=[(2, 2), (13487, 1), (53147, 1)]) (.cons p2 (.cons p13487 (.cons p53147 .nil))) (by decide +kernel)
private theorem row13385 : Covered 13385 13386 :=
  one (certified_pair (j:=13385) (d:=243) p2867173871 p2867174357 (by decide +kernel))
private theorem p1019 : Nat.Prime 1019 :=
  certified_prime (a:=2) (f:=[(2, 1), (509, 1)]) (.cons p2 (.cons p509 .nil)) (by decide +kernel)
private theorem p2039 : Nat.Prime 2039 :=
  certified_prime (a:=7) (f:=[(2, 1), (1019, 1)]) (.cons p2 (.cons p1019 .nil)) (by decide +kernel)
private theorem p4685623 : Nat.Prime 4685623 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (383, 1), (2039, 1)]) (.cons p2 (.cons p3 (.cons p383 (.cons p2039 .nil)))) (by decide +kernel)
private theorem p28113739 : Nat.Prime 28113739 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4685623, 1)]) (.cons p2 (.cons p3 (.cons p4685623 .nil))) (by decide +kernel)
private theorem p2867601379 : Nat.Prime 2867601379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (28113739, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p28113739 .nil)))) (by decide +kernel)
private theorem p2663 : Nat.Prime 2663 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 3)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p3739 : Nat.Prime 3739 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2867603617 : Nat.Prime 2867603617 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (2663, 1), (3739, 1)]) (.cons p2 (.cons p3 (.cons p2663 (.cons p3739 .nil)))) (by decide +kernel)
private theorem row13386 : Covered 13386 13387 :=
  one (certified_pair (j:=13386) (d:=1119) p2867601379 p2867603617 (by decide +kernel))
private theorem p1381 : Nat.Prime 1381 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 .nil)))) (by decide +kernel)
private theorem p15733 : Nat.Prime 15733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p94399 : Nat.Prime 94399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (15733, 1)]) (.cons p2 (.cons p3 (.cons p15733 .nil))) (by decide +kernel)
private theorem p2868030419 : Nat.Prime 2868030419 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (1381, 1), (94399, 1)]) (.cons p2 (.cons p11 (.cons p1381 (.cons p94399 .nil)))) (by decide +kernel)
private theorem p277 : Nat.Prime 277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2868031409 : Nat.Prime 2868031409 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (89, 1), (277, 1), (661, 1)]) (.cons p2 (.cons p11 (.cons p89 (.cons p277 (.cons p661 .nil))))) (by decide +kernel)
private theorem row13387 : Covered 13387 13388 :=
  one (certified_pair (j:=13387) (d:=495) p2868030419 p2868031409 (by decide +kernel))
private theorem p1229 : Nat.Prime 1229 :=
  certified_prime (a:=2) (f:=[(2, 2), (307, 1)]) (.cons p2 (.cons p307 .nil)) (by decide +kernel)
private theorem p40241 : Nat.Prime 40241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p503 .nil))) (by decide +kernel)
private theorem p2868458963 : Nat.Prime 2868458963 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1229, 1), (40241, 1)]) (.cons p2 (.cons p29 (.cons p1229 (.cons p40241 .nil)))) (by decide +kernel)
private theorem p1156637 : Nat.Prime 1156637 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (29, 1), (59, 1)]) (.cons p2 (.cons p13 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p2868459761 : Nat.Prime 2868459761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (31, 1), (1156637, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1156637 .nil)))) (by decide +kernel)
private theorem row13388 : Covered 13388 13389 :=
  one (certified_pair (j:=13388) (d:=399) p2868458963 p2868459761 (by decide +kernel))
private theorem p170767 : Nat.Prime 170767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (53, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p179 .nil)))) (by decide +kernel)
private theorem p2732273 : Nat.Prime 2732273 :=
  certified_prime (a:=3) (f:=[(2, 4), (170767, 1)]) (.cons p2 (.cons p170767 .nil)) (by decide +kernel)
private theorem p2868886651 : Nat.Prime 2868886651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (2732273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2732273 .nil))))) (by decide +kernel)
private theorem p1487 : Nat.Prime 1487 :=
  certified_prime (a:=5) (f:=[(2, 1), (743, 1)]) (.cons p2 (.cons p743 .nil)) (by decide +kernel)
private theorem p1373989 : Nat.Prime 1373989 :=
  certified_prime (a:=40) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p1487 .nil))))) (by decide +kernel)
private theorem p2868889033 : Nat.Prime 2868889033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (29, 1), (1373989, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1373989 .nil)))) (by decide +kernel)
private theorem row13389 : Covered 13389 13390 :=
  one (certified_pair (j:=13389) (d:=1191) p2868886651 p2868889033 (by decide +kernel))
private theorem p1291 : Nat.Prime 1291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p1895189 : Nat.Prime 1895189 :=
  certified_prime (a:=2) (f:=[(2, 2), (367, 1), (1291, 1)]) (.cons p2 (.cons p367 (.cons p1291 .nil))) (by decide +kernel)
private theorem p2869316147 : Nat.Prime 2869316147 :=
  certified_prime (a:=2) (f:=[(2, 1), (757, 1), (1895189, 1)]) (.cons p2 (.cons p757 (.cons p1895189 .nil))) (by decide +kernel)
private theorem p26947 : Nat.Prime 26947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (499, 1)]) (.cons p2 (.cons p3 (.cons p499 .nil))) (by decide +kernel)
private theorem p2869316561 : Nat.Prime 2869316561 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 3), (26947, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p26947 .nil)))) (by decide +kernel)
private theorem row13390 : Covered 13390 13391 :=
  one (certified_pair (j:=13390) (d:=207) p2869316147 p2869316561 (by decide +kernel))
private theorem p1753 : Nat.Prime 1753 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p210361 : Nat.Prime 210361 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1753 .nil)))) (by decide +kernel)
private theorem p2869744763 : Nat.Prime 2869744763 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (359, 1), (210361, 1)]) (.cons p2 (.cons p19 (.cons p359 (.cons p210361 .nil)))) (by decide +kernel)
private theorem p1217 : Nat.Prime 1217 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1)]) (.cons p2 (.cons p19 .nil)) (by decide +kernel)
private theorem p4658677 : Nat.Prime 4658677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (1217, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p1217 .nil))))) (by decide +kernel)
private theorem p2869745033 : Nat.Prime 2869745033 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (11, 1), (4658677, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p4658677 .nil)))) (by decide +kernel)
private theorem row13391 : Covered 13391 13392 :=
  one (certified_pair (j:=13391) (d:=135) p2869744763 p2869745033 (by decide +kernel))
private theorem p823 : Nat.Prime 823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p137 .nil))) (by decide +kernel)
private theorem p290621 : Nat.Prime 290621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (1321, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1321 .nil)))) (by decide +kernel)
private theorem p2870172997 : Nat.Prime 2870172997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (823, 1), (290621, 1)]) (.cons p2 (.cons p3 (.cons p823 (.cons p290621 .nil)))) (by decide +kernel)
private theorem p8933 : Nat.Prime 8933 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2733499 : Nat.Prime 2733499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (8933, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p8933 .nil)))) (by decide +kernel)
private theorem p2870173951 : Nat.Prime 2870173951 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (2733499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2733499 .nil))))) (by decide +kernel)
private theorem row13392 : Covered 13392 13393 :=
  one (certified_pair (j:=13392) (d:=477) p2870172997 p2870173951 (by decide +kernel))
private theorem p13397 : Nat.Prime 13397 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (197, 1)]) (.cons p2 (.cons p17 (.cons p197 .nil))) (by decide +kernel)
private theorem p119608417 : Nat.Prime 119608417 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (31, 1), (13397, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p13397 .nil)))) (by decide +kernel)
private theorem p717650503 : Nat.Prime 717650503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (119608417, 1)]) (.cons p2 (.cons p3 (.cons p119608417 .nil))) (by decide +kernel)
private theorem p2870602013 : Nat.Prime 2870602013 :=
  certified_prime (a:=2) (f:=[(2, 2), (717650503, 1)]) (.cons p2 (.cons p717650503 .nil)) (by decide +kernel)
private theorem p259783 : Nat.Prime 259783 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (29, 1), (1493, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p1493 .nil)))) (by decide +kernel)
private theorem p2870602151 : Nat.Prime 2870602151 :=
  certified_prime (a:=21) (f:=[(2, 1), (5, 2), (13, 1), (17, 1), (259783, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p259783 .nil))))) (by decide +kernel)
private theorem row13393 : Covered 13393 13394 :=
  one (certified_pair (j:=13393) (d:=69) p2870602013 p2870602151 (by decide +kernel))
private theorem p227 : Nat.Prime 227 :=
  certified_prime (a:=2) (f:=[(2, 1), (113, 1)]) (.cons p2 (.cons p113 .nil)) (by decide +kernel)
private theorem p32625349 : Nat.Prime 32625349 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (29, 1), (59, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p59 (.cons p227 .nil)))))) (by decide +kernel)
private theorem p2871030713 : Nat.Prime 2871030713 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (32625349, 1)]) (.cons p2 (.cons p11 (.cons p32625349 .nil))) (by decide +kernel)
private theorem p287103073 : Nat.Prime 287103073 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (17, 1), (19, 1), (47, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p19 (.cons p47 (.cons p197 .nil)))))) (by decide +kernel)
private theorem p2871030731 : Nat.Prime 2871030731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (287103073, 1)]) (.cons p2 (.cons p5 (.cons p287103073 .nil))) (by decide +kernel)
private theorem row13394 : Covered 13394 13395 :=
  one (certified_pair (j:=13394) (d:=9) p2871030713 p2871030731 (by decide +kernel))
private theorem p631 : Nat.Prime 631 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p758441 : Nat.Prime 758441 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (67, 1), (283, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p283 .nil)))) (by decide +kernel)
private theorem p2871457627 : Nat.Prime 2871457627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (631, 1), (758441, 1)]) (.cons p2 (.cons p3 (.cons p631 (.cons p758441 .nil)))) (by decide +kernel)
private theorem p469193 : Nat.Prime 469193 :=
  certified_prime (a:=3) (f:=[(2, 3), (223, 1), (263, 1)]) (.cons p2 (.cons p223 (.cons p263 .nil))) (by decide +kernel)
private theorem p2871461161 : Nat.Prime 2871461161 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (17, 1), (469193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p469193 .nil))))) (by decide +kernel)
private theorem row13395 : Covered 13395 13396 :=
  one (certified_pair (j:=13395) (d:=1767) p2871457627 p2871461161 (by decide +kernel))
private theorem p7591 : Nat.Prime 7591 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p23 .nil))))) (by decide +kernel)
private theorem p2871887849 : Nat.Prime 2871887849 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 2), (131, 1), (7591, 1)]) (.cons p2 (.cons p19 (.cons p131 (.cons p7591 .nil)))) (by decide +kernel)
private theorem p1693 : Nat.Prime 1693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p10159 : Nat.Prime 10159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1693, 1)]) (.cons p2 (.cons p3 (.cons p1693 .nil))) (by decide +kernel)
private theorem p2871888347 : Nat.Prime 2871888347 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (1321, 1), (10159, 1)]) (.cons p2 (.cons p107 (.cons p1321 (.cons p10159 .nil)))) (by decide +kernel)
private theorem row13396 : Covered 13396 13397 :=
  one (certified_pair (j:=13396) (d:=249) p2871887849 p2871888347 (by decide +kernel))
private theorem p65707 : Nat.Prime 65707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (47, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p233 .nil)))) (by decide +kernel)
private theorem p2872315799 : Nat.Prime 2872315799 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (1987, 1), (65707, 1)]) (.cons p2 (.cons p11 (.cons p1987 (.cons p65707 .nil)))) (by decide +kernel)
private theorem p2531 : Nat.Prime 2531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p75931 : Nat.Prime 75931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2531, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2531 .nil)))) (by decide +kernel)
private theorem p2872317869 : Nat.Prime 2872317869 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (193, 1), (75931, 1)]) (.cons p2 (.cons p7 (.cons p193 (.cons p75931 .nil)))) (by decide +kernel)
private theorem row13397 : Covered 13397 13398 :=
  one (certified_pair (j:=13397) (d:=1035) p2872315799 p2872317869 (by decide +kernel))
private theorem p1277 : Nat.Prime 1277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p11 (.cons p29 .nil))) (by decide +kernel)
private theorem p61297 : Nat.Prime 61297 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1277, 1)]) (.cons p2 (.cons p3 (.cons p1277 .nil))) (by decide +kernel)
private theorem p2872745203 : Nat.Prime 2872745203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (73, 1), (107, 1), (61297, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p107 (.cons p61297 .nil))))) (by decide +kernel)
private theorem p257 : Nat.Prime 257 :=
  certified_prime (a:=3) (f:=[(2, 8)]) (.cons p2 .nil) (by decide +kernel)
private theorem p2872746001 : Nat.Prime 2872746001 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 5), (5, 3), (23, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p257 .nil))))) (by decide +kernel)
private theorem row13398 : Covered 13398 13399 :=
  one (certified_pair (j:=13398) (d:=399) p2872745203 p2872746001 (by decide +kernel))
private theorem p1031 : Nat.Prime 1031 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p103 .nil))) (by decide +kernel)
private theorem p32649709 : Nat.Prime 32649709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (29, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p29 (.cons p1031 .nil)))))) (by decide +kernel)
private theorem p2873174393 : Nat.Prime 2873174393 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (32649709, 1)]) (.cons p2 (.cons p11 (.cons p32649709 .nil))) (by decide +kernel)
private theorem p1144691 : Nat.Prime 1144691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (113, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p2873174411 : Nat.Prime 2873174411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (251, 1), (1144691, 1)]) (.cons p2 (.cons p5 (.cons p251 (.cons p1144691 .nil)))) (by decide +kernel)
private theorem row13399 : Covered 13399 13400 :=
  one (certified_pair (j:=13399) (d:=9) p2873174393 p2873174411 (by decide +kernel))
private theorem p84181 : Nat.Prime 84181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p61 .nil))))) (by decide +kernel)
private theorem p1436801309 : Nat.Prime 1436801309 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (251, 1), (84181, 1)]) (.cons p2 (.cons p17 (.cons p251 (.cons p84181 .nil)))) (by decide +kernel)
private theorem p2873602619 : Nat.Prime 2873602619 :=
  certified_prime (a:=2) (f:=[(2, 1), (1436801309, 1)]) (.cons p2 (.cons p1436801309 .nil)) (by decide +kernel)
private theorem p971 : Nat.Prime 971 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p66029 : Nat.Prime 66029 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (971, 1)]) (.cons p2 (.cons p17 (.cons p971 .nil))) (by decide +kernel)
private theorem p132059 : Nat.Prime 132059 :=
  certified_prime (a:=2) (f:=[(2, 1), (66029, 1)]) (.cons p2 (.cons p66029 .nil)) (by decide +kernel)
private theorem p359200481 : Nat.Prime 359200481 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (17, 1), (132059, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p132059 .nil)))) (by decide +kernel)
private theorem p2873603849 : Nat.Prime 2873603849 :=
  certified_prime (a:=3) (f:=[(2, 3), (359200481, 1)]) (.cons p2 (.cons p359200481 .nil)) (by decide +kernel)
private theorem row13400 : Covered 13400 13401 :=
  one (certified_pair (j:=13400) (d:=615) p2873602619 p2873603849 (by decide +kernel))
private theorem p2593 : Nat.Prime 2593 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 4)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p1270571 : Nat.Prime 1270571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 2), (2593, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2593 .nil)))) (by decide +kernel)
private theorem p2874031603 : Nat.Prime 2874031603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (29, 1), (1270571, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p29 (.cons p1270571 .nil))))) (by decide +kernel)
private theorem p2003 : Nat.Prime 2003 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2874032593 : Nat.Prime 2874032593 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (167, 1), (179, 1), (2003, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p179 (.cons p2003 .nil))))) (by decide +kernel)
private theorem row13401 : Covered 13401 13402 :=
  one (certified_pair (j:=13401) (d:=495) p2874031603 p2874032593 (by decide +kernel))
private theorem p1741 : Nat.Prime 1741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p143723033 : Nat.Prime 143723033 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (607, 1), (1741, 1)]) (.cons p2 (.cons p17 (.cons p607 (.cons p1741 .nil)))) (by decide +kernel)
private theorem p2874460661 : Nat.Prime 2874460661 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (143723033, 1)]) (.cons p2 (.cons p5 (.cons p143723033 .nil))) (by decide +kernel)
private theorem p3761 : Nat.Prime 3761 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p676981 : Nat.Prime 676981 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (3761, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3761 .nil)))) (by decide +kernel)
private theorem p2874461327 : Nat.Prime 2874461327 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (193, 1), (676981, 1)]) (.cons p2 (.cons p11 (.cons p193 (.cons p676981 .nil)))) (by decide +kernel)
private theorem row13402 : Covered 13402 13403 :=
  one (certified_pair (j:=13402) (d:=333) p2874460661 p2874461327 (by decide +kernel))
private theorem p5653 : Nat.Prime 5653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (157, 1)]) (.cons p2 (.cons p3 (.cons p157 .nil))) (by decide +kernel)
private theorem p287488969 : Nat.Prime 287488969 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (13, 1), (163, 1), (5653, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p163 (.cons p5653 .nil))))) (by decide +kernel)
private theorem p2874889691 : Nat.Prime 2874889691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (287488969, 1)]) (.cons p2 (.cons p5 (.cons p287488969 .nil))) (by decide +kernel)
private theorem p2874890153 : Nat.Prime 2874890153 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (23, 1), (31, 1), (41, 1), (647, 1)]) (.cons p2 (.cons p19 (.cons p23 (.cons p31 (.cons p41 (.cons p647 .nil)))))) (by decide +kernel)
private theorem row13403 : Covered 13403 13404 :=
  one (certified_pair (j:=13403) (d:=231) p2874889691 p2874890153 (by decide +kernel))
private theorem p41617 : Nat.Prime 41617 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (17, 2)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p2875318531 : Nat.Prime 2875318531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (47, 1), (41617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p41617 .nil)))))) (by decide +kernel)
private theorem p1069 : Nat.Prime 1069 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p14009 : Nat.Prime 14009 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (103, 1)]) (.cons p2 (.cons p17 (.cons p103 .nil))) (by decide +kernel)
private theorem p2875319233 : Nat.Prime 2875319233 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (1069, 1), (14009, 1)]) (.cons p2 (.cons p3 (.cons p1069 (.cons p14009 .nil)))) (by decide +kernel)
private theorem row13404 : Covered 13404 13405 :=
  one (certified_pair (j:=13404) (d:=351) p2875318531 p2875319233 (by decide +kernel))
private theorem p2539 : Nat.Prime 2539 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p2875747571 : Nat.Prime 2875747571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (191, 1), (593, 1), (2539, 1)]) (.cons p2 (.cons p5 (.cons p191 (.cons p593 (.cons p2539 .nil))))) (by decide +kernel)
private theorem p9613 : Nat.Prime 9613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p2875748177 : Nat.Prime 2875748177 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (2671, 1), (9613, 1)]) (.cons p2 (.cons p7 (.cons p2671 (.cons p9613 .nil)))) (by decide +kernel)
private theorem row13405 : Covered 13405 13406 :=
  one (certified_pair (j:=13405) (d:=303) p2875747571 p2875748177 (by decide +kernel))
private theorem p2339 : Nat.Prime 2339 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p7 (.cons p167 .nil))) (by decide +kernel)
private theorem p4679 : Nat.Prime 4679 :=
  certified_prime (a:=11) (f:=[(2, 1), (2339, 1)]) (.cons p2 (.cons p2339 .nil)) (by decide +kernel)
private theorem p56149 : Nat.Prime 56149 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (4679, 1)]) (.cons p2 (.cons p3 (.cons p4679 .nil))) (by decide +kernel)
private theorem p1438088189 : Nat.Prime 1438088189 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (337, 1), (56149, 1)]) (.cons p2 (.cons p19 (.cons p337 (.cons p56149 .nil)))) (by decide +kernel)
private theorem p2876176379 : Nat.Prime 2876176379 :=
  certified_prime (a:=2) (f:=[(2, 1), (1438088189, 1)]) (.cons p2 (.cons p1438088189 .nil)) (by decide +kernel)
private theorem p3323 : Nat.Prime 3323 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (151, 1)]) (.cons p2 (.cons p11 (.cons p151 .nil))) (by decide +kernel)
private theorem p2233057 : Nat.Prime 2233057 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (3323, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3323 .nil)))) (by decide +kernel)
private theorem p2876177417 : Nat.Prime 2876177417 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (2233057, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p2233057 .nil)))) (by decide +kernel)
private theorem row13406 : Covered 13406 13407 :=
  one (certified_pair (j:=13406) (d:=519) p2876176379 p2876177417 (by decide +kernel))
private theorem p1902517 : Nat.Prime 1902517 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (29, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p34245307 : Nat.Prime 34245307 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1902517, 1)]) (.cons p2 (.cons p3 (.cons p1902517 .nil))) (by decide +kernel)
private theorem p2876605789 : Nat.Prime 2876605789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (34245307, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p34245307 .nil)))) (by decide +kernel)
private theorem p44269 : Nat.Prime 44269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p442691 : Nat.Prime 442691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (44269, 1)]) (.cons p2 (.cons p5 (.cons p44269 .nil))) (by decide +kernel)
private theorem p2876606119 : Nat.Prime 2876606119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 2), (442691, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p442691 .nil)))) (by decide +kernel)
private theorem row13407 : Covered 13407 13408 :=
  one (certified_pair (j:=13407) (d:=165) p2876605789 p2876606119 (by decide +kernel))
private theorem p354839 : Nat.Prime 354839 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (127, 2)]) (.cons p2 (.cons p11 (.cons p127 .nil))) (by decide +kernel)
private theorem p2877034613 : Nat.Prime 2877034613 :=
  certified_prime (a:=2) (f:=[(2, 2), (2027, 1), (354839, 1)]) (.cons p2 (.cons p2027 (.cons p354839 .nil))) (by decide +kernel)
private theorem p709 : Nat.Prime 709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p12763 : Nat.Prime 12763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p287703547 : Nat.Prime 287703547 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (17, 2), (12763, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p12763 .nil))))) (by decide +kernel)
private theorem p2877035471 : Nat.Prime 2877035471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (287703547, 1)]) (.cons p2 (.cons p5 (.cons p287703547 .nil))) (by decide +kernel)
private theorem row13408 : Covered 13408 13409 :=
  one (certified_pair (j:=13408) (d:=429) p2877034613 p2877035471 (by decide +kernel))
private theorem p5171 : Nat.Prime 5171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p47 .nil)))) (by decide +kernel)
private theorem p10343 : Nat.Prime 10343 :=
  certified_prime (a:=5) (f:=[(2, 1), (5171, 1)]) (.cons p2 (.cons p5171 .nil)) (by decide +kernel)
private theorem p2877463973 : Nat.Prime 2877463973 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (443, 1), (10343, 1)]) (.cons p2 (.cons p157 (.cons p443 (.cons p10343 .nil)))) (by decide +kernel)
private theorem p65101 : Nat.Prime 65101 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p28774643 : Nat.Prime 28774643 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (17, 1), (65101, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p65101 .nil)))) (by decide +kernel)
private theorem p57549287 : Nat.Prime 57549287 :=
  certified_prime (a:=5) (f:=[(2, 1), (28774643, 1)]) (.cons p2 (.cons p28774643 .nil)) (by decide +kernel)
private theorem p2877464351 : Nat.Prime 2877464351 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (57549287, 1)]) (.cons p2 (.cons p5 (.cons p57549287 .nil))) (by decide +kernel)
private theorem row13409 : Covered 13409 13410 :=
  one (certified_pair (j:=13409) (d:=189) p2877463973 p2877464351 (by decide +kernel))
private theorem p18448033 : Nat.Prime 18448033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (41, 1), (43, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p43 (.cons p109 .nil))))) (by decide +kernel)
private theorem p2877893149 : Nat.Prime 2877893149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (18448033, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p18448033 .nil)))) (by decide +kernel)
private theorem p2386313 : Nat.Prime 2386313 :=
  certified_prime (a:=3) (f:=[(2, 3), (313, 1), (953, 1)]) (.cons p2 (.cons p313 (.cons p953 .nil))) (by decide +kernel)
private theorem p2877893479 : Nat.Prime 2877893479 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 2), (67, 1), (2386313, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p2386313 .nil)))) (by decide +kernel)
private theorem row13410 : Covered 13410 13411 :=
  one (certified_pair (j:=13410) (d:=165) p2877893149 p2877893479 (by decide +kernel))
private theorem p15013 : Nat.Prime 15013 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p2878322387 : Nat.Prime 2878322387 :=
  certified_prime (a:=2) (f:=[(2, 1), (257, 1), (373, 1), (15013, 1)]) (.cons p2 (.cons p257 (.cons p373 (.cons p15013 .nil)))) (by decide +kernel)
private theorem p25699309 : Nat.Prime 25699309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (263, 1), (479, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p263 (.cons p479 .nil))))) (by decide +kernel)
private theorem p2878322609 : Nat.Prime 2878322609 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (25699309, 1)]) (.cons p2 (.cons p7 (.cons p25699309 .nil))) (by decide +kernel)
private theorem row13411 : Covered 13411 13412 :=
  one (certified_pair (j:=13411) (d:=111) p2878322387 p2878322609 (by decide +kernel))
private theorem p1531 : Nat.Prime 1531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p470077 : Nat.Prime 470077 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (43, 1), (911, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p911 .nil)))) (by decide +kernel)
private theorem p2878751549 : Nat.Prime 2878751549 :=
  certified_prime (a:=2) (f:=[(2, 2), (1531, 1), (470077, 1)]) (.cons p2 (.cons p1531 (.cons p470077 .nil))) (by decide +kernel)
private theorem p461 : Nat.Prime 461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p11987 : Nat.Prime 11987 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (461, 1)]) (.cons p2 (.cons p13 (.cons p461 .nil))) (by decide +kernel)
private theorem p1510363 : Nat.Prime 1510363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (11987, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11987 .nil)))) (by decide +kernel)
private theorem p2878751879 : Nat.Prime 2878751879 :=
  certified_prime (a:=11) (f:=[(2, 1), (953, 1), (1510363, 1)]) (.cons p2 (.cons p953 (.cons p1510363 .nil))) (by decide +kernel)
private theorem row13412 : Covered 13412 13413 :=
  one (certified_pair (j:=13412) (d:=165) p2878751549 p2878751879 (by decide +kernel))
private theorem p159954497 : Nat.Prime 159954497 :=
  certified_prime (a:=3) (f:=[(2, 6), (13, 1), (17, 1), (43, 1), (263, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p43 (.cons p263 .nil))))) (by decide +kernel)
private theorem p2879180947 : Nat.Prime 2879180947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (159954497, 1)]) (.cons p2 (.cons p3 (.cons p159954497 .nil))) (by decide +kernel)
private theorem p1231 : Nat.Prime 1231 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p6961 : Nat.Prime 6961 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2879180977 : Nat.Prime 2879180977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (1231, 1), (6961, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1231 (.cons p6961 .nil))))) (by decide +kernel)
private theorem row13413 : Covered 13413 13414 :=
  one (certified_pair (j:=13413) (d:=15) p2879180947 p2879180977 (by decide +kernel))
private theorem p2879609 : Nat.Prime 2879609 :=
  certified_prime (a:=3) (f:=[(2, 3), (593, 1), (607, 1)]) (.cons p2 (.cons p593 (.cons p607 .nil))) (by decide +kernel)
private theorem p5759219 : Nat.Prime 5759219 :=
  certified_prime (a:=2) (f:=[(2, 1), (2879609, 1)]) (.cons p2 (.cons p2879609 .nil)) (by decide +kernel)
private theorem p2879609501 : Nat.Prime 2879609501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (5759219, 1)]) (.cons p2 (.cons p5 (.cons p5759219 .nil))) (by decide +kernel)
private theorem p705787 : Nat.Prime 705787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p1489 .nil)))) (by decide +kernel)
private theorem p143980549 : Nat.Prime 143980549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (17, 1), (705787, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p705787 .nil)))) (by decide +kernel)
private theorem p1439805491 : Nat.Prime 1439805491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (143980549, 1)]) (.cons p2 (.cons p5 (.cons p143980549 .nil))) (by decide +kernel)
private theorem p2879610983 : Nat.Prime 2879610983 :=
  certified_prime (a:=5) (f:=[(2, 1), (1439805491, 1)]) (.cons p2 (.cons p1439805491 .nil)) (by decide +kernel)
private theorem row13414 : Covered 13414 13415 :=
  one (certified_pair (j:=13414) (d:=741) p2879609501 p2879610983 (by decide +kernel))
private theorem p6709 : Nat.Prime 6709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2880039521 : Nat.Prime 2880039521 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (2683, 1), (6709, 1)]) (.cons p2 (.cons p5 (.cons p2683 (.cons p6709 .nil)))) (by decide +kernel)
private theorem p571 : Nat.Prime 571 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p30638719 : Nat.Prime 30638719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (271, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p271 (.cons p571 .nil))))) (by decide +kernel)
private theorem p2880039587 : Nat.Prime 2880039587 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (30638719, 1)]) (.cons p2 (.cons p47 (.cons p30638719 .nil))) (by decide +kernel)
private theorem row13415 : Covered 13415 13416 :=
  one (certified_pair (j:=13415) (d:=33) p2880039521 p2880039587 (by decide +kernel))
private theorem p103913 : Nat.Prime 103913 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (419, 1)]) (.cons p2 (.cons p31 (.cons p419 .nil))) (by decide +kernel)
private theorem p68582581 : Nat.Prime 68582581 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (11, 1), (103913, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p103913 .nil))))) (by decide +kernel)
private theorem p2880468403 : Nat.Prime 2880468403 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (68582581, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p68582581 .nil)))) (by decide +kernel)
private theorem p2753 : Nat.Prime 2753 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1)]) (.cons p2 (.cons p43 .nil)) (by decide +kernel)
private theorem p5507 : Nat.Prime 5507 :=
  certified_prime (a:=2) (f:=[(2, 1), (2753, 1)]) (.cons p2 (.cons p2753 .nil)) (by decide +kernel)
private theorem p2880469393 : Nat.Prime 2880469393 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (17, 1), (641, 1), (5507, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p641 (.cons p5507 .nil))))) (by decide +kernel)
private theorem row13416 : Covered 13416 13417 :=
  one (certified_pair (j:=13416) (d:=495) p2880468403 p2880469393 (by decide +kernel))
private theorem p147799 : Nat.Prime 147799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p23 .nil))))) (by decide +kernel)
private theorem p2880898109 : Nat.Prime 2880898109 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (443, 1), (147799, 1)]) (.cons p2 (.cons p11 (.cons p443 (.cons p147799 .nil)))) (by decide +kernel)
private theorem p2880898439 : Nat.Prime 2880898439 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 2), (17, 1), (307, 1), (2281, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p307 (.cons p2281 .nil))))) (by decide +kernel)
private theorem row13417 : Covered 13417 13418 :=
  one (certified_pair (j:=13417) (d:=165) p2880898109 p2880898439 (by decide +kernel))
private theorem p7203319 : Nat.Prime 7203319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (179, 1), (353, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p179 (.cons p353 .nil))))) (by decide +kernel)
private theorem p2881327601 : Nat.Prime 2881327601 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7203319, 1)]) (.cons p2 (.cons p5 (.cons p7203319 .nil))) (by decide +kernel)
private theorem p30652423 : Nat.Prime 30652423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (389, 1), (571, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p389 (.cons p571 .nil))))) (by decide +kernel)
private theorem p2881327763 : Nat.Prime 2881327763 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (30652423, 1)]) (.cons p2 (.cons p47 (.cons p30652423 .nil))) (by decide +kernel)
private theorem row13418 : Covered 13418 13419 :=
  one (certified_pair (j:=13418) (d:=81) p2881327601 p2881327763 (by decide +kernel))
private theorem p1667 : Nat.Prime 1667 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (17, 1)]) (.cons p2 (.cons p7 (.cons p17 .nil))) (by decide +kernel)
private theorem p2029 : Nat.Prime 2029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2881756237 : Nat.Prime 2881756237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (1667, 1), (2029, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1667 (.cons p2029 .nil))))) (by decide +kernel)
private theorem p1289 : Nat.Prime 1289 :=
  certified_prime (a:=6) (f:=[(2, 3), (7, 1), (23, 1)]) (.cons p2 (.cons p7 (.cons p23 .nil))) (by decide +kernel)
private theorem p2179 : Nat.Prime 2179 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2881758007 : Nat.Prime 2881758007 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (19, 1), (1289, 1), (2179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1289 (.cons p2179 .nil))))) (by decide +kernel)
private theorem row13419 : Covered 13419 13420 :=
  one (certified_pair (j:=13419) (d:=885) p2881756237 p2881758007 (by decide +kernel))
private theorem p577 : Nat.Prime 577 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2309 : Nat.Prime 2309 :=
  certified_prime (a:=2) (f:=[(2, 2), (577, 1)]) (.cons p2 (.cons p577 .nil)) (by decide +kernel)
private theorem p17155871 : Nat.Prime 17155871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (743, 1), (2309, 1)]) (.cons p2 (.cons p5 (.cons p743 (.cons p2309 .nil)))) (by decide +kernel)
private theorem p102935227 : Nat.Prime 102935227 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17155871, 1)]) (.cons p2 (.cons p3 (.cons p17155871 .nil))) (by decide +kernel)
private theorem p2882186357 : Nat.Prime 2882186357 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (102935227, 1)]) (.cons p2 (.cons p7 (.cons p102935227 .nil))) (by decide +kernel)
private theorem p9689 : Nat.Prime 9689 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (173, 1)]) (.cons p2 (.cons p7 (.cons p173 .nil))) (by decide +kernel)
private theorem p2882186831 : Nat.Prime 2882186831 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (151, 1), (197, 1), (9689, 1)]) (.cons p2 (.cons p5 (.cons p151 (.cons p197 (.cons p9689 .nil))))) (by decide +kernel)
private theorem row13420 : Covered 13420 13421 :=
  one (certified_pair (j:=13420) (d:=237) p2882186357 p2882186831 (by decide +kernel))
private theorem p45233 : Nat.Prime 45233 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (257, 1)]) (.cons p2 (.cons p11 (.cons p257 .nil))) (by decide +kernel)
private theorem p633263 : Nat.Prime 633263 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (45233, 1)]) (.cons p2 (.cons p7 (.cons p45233 .nil))) (by decide +kernel)
private theorem p1266527 : Nat.Prime 1266527 :=
  certified_prime (a:=5) (f:=[(2, 1), (633263, 1)]) (.cons p2 (.cons p633263 .nil)) (by decide +kernel)
private theorem p2882615453 : Nat.Prime 2882615453 :=
  certified_prime (a:=2) (f:=[(2, 2), (569, 1), (1266527, 1)]) (.cons p2 (.cons p569 (.cons p1266527 .nil))) (by decide +kernel)
private theorem p311 : Nat.Prime 311 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p31 .nil))) (by decide +kernel)
private theorem p2248531 : Nat.Prime 2248531 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (241, 1), (311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p241 (.cons p311 .nil))))) (by decide +kernel)
private theorem p2882616743 : Nat.Prime 2882616743 :=
  certified_prime (a:=5) (f:=[(2, 1), (641, 1), (2248531, 1)]) (.cons p2 (.cons p641 (.cons p2248531 .nil))) (by decide +kernel)
private theorem row13421 : Covered 13421 13422 :=
  one (certified_pair (j:=13421) (d:=645) p2882615453 p2882616743 (by decide +kernel))
private theorem p2851 : Nat.Prime 2851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p9066181 : Nat.Prime 9066181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (53, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 (.cons p2851 .nil))))) (by decide +kernel)
private theorem p2883045559 : Nat.Prime 2883045559 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (53, 1), (9066181, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p9066181 .nil)))) (by decide +kernel)
private theorem p2883045709 : Nat.Prime 2883045709 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (41, 1), (89, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p89 (.cons p1291 .nil)))))) (by decide +kernel)
private theorem row13422 : Covered 13422 13423 :=
  one (certified_pair (j:=13422) (d:=75) p2883045559 p2883045709 (by decide +kernel))
private theorem p32766757 : Nat.Prime 32766757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (37, 1), (6709, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p6709 .nil))))) (by decide +kernel)
private theorem p2883474617 : Nat.Prime 2883474617 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (32766757, 1)]) (.cons p2 (.cons p11 (.cons p32766757 .nil))) (by decide +kernel)
private theorem p2927 : Nat.Prime 2927 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 .nil)))) (by decide +kernel)
private theorem p23417 : Nat.Prime 23417 :=
  certified_prime (a:=3) (f:=[(2, 3), (2927, 1)]) (.cons p2 (.cons p2927 .nil)) (by decide +kernel)
private theorem p38965889 : Nat.Prime 38965889 :=
  certified_prime (a:=3) (f:=[(2, 7), (13, 1), (23417, 1)]) (.cons p2 (.cons p13 (.cons p23417 .nil))) (by decide +kernel)
private theorem p2883475787 : Nat.Prime 2883475787 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (38965889, 1)]) (.cons p2 (.cons p37 (.cons p38965889 .nil))) (by decide +kernel)
private theorem row13423 : Covered 13423 13424 :=
  one (certified_pair (j:=13423) (d:=585) p2883474617 p2883475787 (by decide +kernel))
private theorem p54323 : Nat.Prime 54323 :=
  certified_prime (a:=2) (f:=[(2, 1), (157, 1), (173, 1)]) (.cons p2 (.cons p157 (.cons p173 .nil))) (by decide +kernel)
private theorem p651877 : Nat.Prime 651877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (54323, 1)]) (.cons p2 (.cons p3 (.cons p54323 .nil))) (by decide +kernel)
private theorem p18252557 : Nat.Prime 18252557 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (651877, 1)]) (.cons p2 (.cons p7 (.cons p651877 .nil))) (by decide +kernel)
private theorem p2883904007 : Nat.Prime 2883904007 :=
  certified_prime (a:=5) (f:=[(2, 1), (79, 1), (18252557, 1)]) (.cons p2 (.cons p79 (.cons p18252557 .nil))) (by decide +kernel)
private theorem p117251 : Nat.Prime 117251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (7, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 .nil)))) (by decide +kernel)
private theorem p2883905597 : Nat.Prime 2883905597 :=
  certified_prime (a:=5) (f:=[(2, 2), (11, 1), (13, 1), (43, 1), (117251, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p43 (.cons p117251 .nil))))) (by decide +kernel)
private theorem row13424 : Covered 13424 13425 :=
  one (certified_pair (j:=13424) (d:=795) p2883904007 p2883905597 (by decide +kernel))
private theorem p2949217 : Nat.Prime 2949217 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (31, 1), (991, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p991 .nil)))) (by decide +kernel)
private theorem p2884334227 : Nat.Prime 2884334227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (163, 1), (2949217, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p2949217 .nil)))) (by decide +kernel)
private theorem p401 : Nat.Prime 401 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p4813 : Nat.Prime 4813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (401, 1)]) (.cons p2 (.cons p3 (.cons p401 .nil))) (by decide +kernel)
private theorem p2884334641 : Nat.Prime 2884334641 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 1), (11, 1), (227, 1), (4813, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p227 (.cons p4813 .nil)))))) (by decide +kernel)
private theorem row13425 : Covered 13425 13426 :=
  one (certified_pair (j:=13425) (d:=207) p2884334227 p2884334641 (by decide +kernel))
private theorem p189463 : Nat.Prime 189463 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p347 .nil))))) (by decide +kernel)
private theorem p2884763639 : Nat.Prime 2884763639 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (331, 1), (189463, 1)]) (.cons p2 (.cons p23 (.cons p331 (.cons p189463 .nil)))) (by decide +kernel)
private theorem p1787 : Nat.Prime 1787 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p19 (.cons p47 .nil))) (by decide +kernel)
private theorem p872057 : Nat.Prime 872057 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (1787, 1)]) (.cons p2 (.cons p61 (.cons p1787 .nil))) (by decide +kernel)
private theorem p2884764557 : Nat.Prime 2884764557 :=
  certified_prime (a:=2) (f:=[(2, 2), (827, 1), (872057, 1)]) (.cons p2 (.cons p827 (.cons p872057 .nil))) (by decide +kernel)
private theorem row13426 : Covered 13426 13427 :=
  one (certified_pair (j:=13426) (d:=459) p2884763639 p2884764557 (by decide +kernel))
private theorem p3461 : Nat.Prime 3461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1)]) (.cons p2 (.cons p5 (.cons p173 .nil))) (by decide +kernel)
private theorem p11909 : Nat.Prime 11909 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (229, 1)]) (.cons p2 (.cons p13 (.cons p229 .nil))) (by decide +kernel)
private theorem p2885193431 : Nat.Prime 2885193431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (3461, 1), (11909, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p3461 (.cons p11909 .nil))))) (by decide +kernel)
private theorem p22123 : Nat.Prime 22123 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1229, 1)]) (.cons p2 (.cons p3 (.cons p1229 .nil))) (by decide +kernel)
private theorem p2920237 : Nat.Prime 2920237 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (22123, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p22123 .nil)))) (by decide +kernel)
private theorem p2885194157 : Nat.Prime 2885194157 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (2920237, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p2920237 .nil)))) (by decide +kernel)
private theorem row13427 : Covered 13427 13428 :=
  one (certified_pair (j:=13427) (d:=363) p2885193431 p2885194157 (by decide +kernel))
private theorem p153409 : Nat.Prime 153409 :=
  certified_prime (a:=19) (f:=[(2, 6), (3, 1), (17, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2885623291 : Nat.Prime 2885623291 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (19, 1), (153409, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 (.cons p153409 .nil)))))) (by decide +kernel)
private theorem p10930393 : Nat.Prime 10930393 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (11, 1), (37, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p373 .nil))))) (by decide +kernel)
private theorem p2885623753 : Nat.Prime 2885623753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (10930393, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10930393 .nil)))) (by decide +kernel)
private theorem row13428 : Covered 13428 13429 :=
  one (certified_pair (j:=13428) (d:=231) p2885623291 p2885623753 (by decide +kernel))
private theorem p25229 : Nat.Prime 25229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (17, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p53 .nil)))) (by decide +kernel)
private theorem p50459 : Nat.Prime 50459 :=
  certified_prime (a:=2) (f:=[(2, 1), (25229, 1)]) (.cons p2 (.cons p25229 .nil)) (by decide +kernel)
private theorem p18266159 : Nat.Prime 18266159 :=
  certified_prime (a:=7) (f:=[(2, 1), (181, 1), (50459, 1)]) (.cons p2 (.cons p181 (.cons p50459 .nil))) (by decide +kernel)
private theorem p2886053123 : Nat.Prime 2886053123 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (18266159, 1)]) (.cons p2 (.cons p79 (.cons p18266159 .nil))) (by decide +kernel)
private theorem p2153 : Nat.Prime 2153 :=
  certified_prime (a:=3) (f:=[(2, 3), (269, 1)]) (.cons p2 (.cons p269 .nil)) (by decide +kernel)
private theorem p2886053441 : Nat.Prime 2886053441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (59, 1), (71, 1), (2153, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p71 (.cons p2153 .nil))))) (by decide +kernel)
private theorem row13429 : Covered 13429 13430 :=
  one (certified_pair (j:=13429) (d:=159) p2886053123 p2886053441 (by decide +kernel))
private theorem p5519 : Nat.Prime 5519 :=
  certified_prime (a:=13) (f:=[(2, 1), (31, 1), (89, 1)]) (.cons p2 (.cons p31 (.cons p89 .nil))) (by decide +kernel)
private theorem p1589473 : Nat.Prime 1589473 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (5519, 1)]) (.cons p2 (.cons p3 (.cons p5519 .nil))) (by decide +kernel)
private theorem p2886482969 : Nat.Prime 2886482969 :=
  certified_prime (a:=3) (f:=[(2, 3), (227, 1), (1589473, 1)]) (.cons p2 (.cons p227 (.cons p1589473 .nil))) (by decide +kernel)
private theorem p1933 : Nat.Prime 1933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p5879 : Nat.Prime 5879 :=
  certified_prime (a:=11) (f:=[(2, 1), (2939, 1)]) (.cons p2 (.cons p2939 .nil)) (by decide +kernel)
private theorem p2886483179 : Nat.Prime 2886483179 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (1933, 1), (5879, 1)]) (.cons p2 (.cons p127 (.cons p1933 (.cons p5879 .nil)))) (by decide +kernel)
private theorem row13430 : Covered 13430 13431 :=
  one (certified_pair (j:=13430) (d:=105) p2886482969 p2886483179 (by decide +kernel))
private theorem p945289 : Nat.Prime 945289 :=
  certified_prime (a:=26) (f:=[(2, 3), (3, 2), (19, 1), (691, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p691 .nil)))) (by decide +kernel)
private theorem p2886912607 : Nat.Prime 2886912607 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (509, 1), (945289, 1)]) (.cons p2 (.cons p3 (.cons p509 (.cons p945289 .nil)))) (by decide +kernel)
private theorem p2886913189 : Nat.Prime 2886913189 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (43, 1), (59, 1), (73, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p59 (.cons p73 (.cons p433 .nil)))))) (by decide +kernel)
private theorem row13431 : Covered 13431 13432 :=
  one (certified_pair (j:=13431) (d:=291) p2886912607 p2886913189 (by decide +kernel))
private theorem p2129 : Nat.Prime 2129 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p306577 : Nat.Prime 306577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (2129, 1)]) (.cons p2 (.cons p3 (.cons p2129 .nil))) (by decide +kernel)
private theorem p2887342187 : Nat.Prime 2887342187 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (277, 1), (306577, 1)]) (.cons p2 (.cons p17 (.cons p277 (.cons p306577 .nil)))) (by decide +kernel)
private theorem p379 : Nat.Prime 379 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p3527 : Nat.Prime 3527 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (43, 1)]) (.cons p2 (.cons p41 (.cons p43 .nil))) (by decide +kernel)
private theorem p72183583 : Nat.Prime 72183583 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (379, 1), (3527, 1)]) (.cons p2 (.cons p3 (.cons p379 (.cons p3527 .nil)))) (by decide +kernel)
private theorem p2887343321 : Nat.Prime 2887343321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (72183583, 1)]) (.cons p2 (.cons p5 (.cons p72183583 .nil))) (by decide +kernel)
private theorem row13432 : Covered 13432 13433 :=
  one (certified_pair (j:=13432) (d:=567) p2887342187 p2887343321 (by decide +kernel))
private theorem p3251 : Nat.Prime 3251 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 3), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p2887772273 : Nat.Prime 2887772273 :=
  certified_prime (a:=5) (f:=[(2, 4), (7, 2), (11, 1), (103, 1), (3251, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p103 (.cons p3251 .nil))))) (by decide +kernel)
private theorem p1039 : Nat.Prime 1039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p241049 : Nat.Prime 241049 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (1039, 1)]) (.cons p2 (.cons p29 (.cons p1039 .nil))) (by decide +kernel)
private theorem p482099 : Nat.Prime 482099 :=
  certified_prime (a:=2) (f:=[(2, 1), (241049, 1)]) (.cons p2 (.cons p241049 .nil)) (by decide +kernel)
private theorem p2887773011 : Nat.Prime 2887773011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (599, 1), (482099, 1)]) (.cons p2 (.cons p5 (.cons p599 (.cons p482099 .nil)))) (by decide +kernel)
private theorem row13433 : Covered 13433 13434 :=
  one (certified_pair (j:=13433) (d:=369) p2887772273 p2887773011 (by decide +kernel))
private theorem p28315711 : Nat.Prime 28315711 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (5, 1), (17, 1), (31, 1), (199, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p31 (.cons p199 .nil)))))) (by decide +kernel)
private theorem p2888202523 : Nat.Prime 2888202523 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (28315711, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p28315711 .nil)))) (by decide +kernel)
private theorem p1604557 : Nat.Prime 1604557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (83, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p179 .nil)))) (by decide +kernel)
private theorem p2888202601 : Nat.Prime 2888202601 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 2), (1604557, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1604557 .nil)))) (by decide +kernel)
private theorem row13434 : Covered 13434 13435 :=
  one (certified_pair (j:=13434) (d:=39) p2888202523 p2888202601 (by decide +kernel))
private theorem p117577 : Nat.Prime 117577 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (23, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2888631737 : Nat.Prime 2888631737 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (83, 1), (117577, 1)]) (.cons p2 (.cons p37 (.cons p83 (.cons p117577 .nil)))) (by decide +kernel)
private theorem p1427 : Nat.Prime 1427 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p23 (.cons p31 .nil))) (by decide +kernel)
private theorem p5471 : Nat.Prime 5471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (547, 1)]) (.cons p2 (.cons p5 (.cons p547 .nil))) (by decide +kernel)
private theorem p2888633291 : Nat.Prime 2888633291 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (37, 1), (1427, 1), (5471, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1427 (.cons p5471 .nil))))) (by decide +kernel)
private theorem row13435 : Covered 13435 13436 :=
  one (certified_pair (j:=13435) (d:=777) p2888631737 p2888633291 (by decide +kernel))
private theorem p1601 : Nat.Prime 1601 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p20345509 : Nat.Prime 20345509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (353, 1), (1601, 1)]) (.cons p2 (.cons p3 (.cons p353 (.cons p1601 .nil)))) (by decide +kernel)
private theorem p2889062279 : Nat.Prime 2889062279 :=
  certified_prime (a:=11) (f:=[(2, 1), (71, 1), (20345509, 1)]) (.cons p2 (.cons p71 (.cons p20345509 .nil))) (by decide +kernel)
private theorem p6761 : Nat.Prime 6761 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (13, 2)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p459749 : Nat.Prime 459749 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (6761, 1)]) (.cons p2 (.cons p17 (.cons p6761 .nil))) (by decide +kernel)
private theorem p2889062717 : Nat.Prime 2889062717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1571, 1), (459749, 1)]) (.cons p2 (.cons p1571 (.cons p459749 .nil))) (by decide +kernel)
private theorem row13436 : Covered 13436 13437 :=
  one (certified_pair (j:=13436) (d:=219) p2889062279 p2889062717 (by decide +kernel))
private theorem p1723 : Nat.Prime 1723 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2889491677 : Nat.Prime 2889491677 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (61, 1), (79, 1), (1723, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p61 (.cons p79 (.cons p1723 .nil)))))) (by decide +kernel)
private theorem p19263289 : Nat.Prime 19263289 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (131, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p131 (.cons p557 .nil))))) (by decide +kernel)
private theorem p2889493351 : Nat.Prime 2889493351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (19263289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19263289 .nil)))) (by decide +kernel)
private theorem row13437 : Covered 13437 13438 :=
  one (certified_pair (j:=13437) (d:=837) p2889491677 p2889493351 (by decide +kernel))
private theorem p29917 : Nat.Prime 29917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p48299 : Nat.Prime 48299 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (31, 1), (41, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2889922367 : Nat.Prime 2889922367 :=
  certified_prime (a:=5) (f:=[(2, 1), (29917, 1), (48299, 1)]) (.cons p2 (.cons p29917 (.cons p48299 .nil))) (by decide +kernel)
private theorem p52127 : Nat.Prime 52127 :=
  certified_prime (a:=5) (f:=[(2, 1), (67, 1), (389, 1)]) (.cons p2 (.cons p67 (.cons p389 .nil))) (by decide +kernel)
private theorem p1563811 : Nat.Prime 1563811 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (52127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p52127 .nil)))) (by decide +kernel)
private theorem p103211527 : Nat.Prime 103211527 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (1563811, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1563811 .nil)))) (by decide +kernel)
private theorem p2889922757 : Nat.Prime 2889922757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (103211527, 1)]) (.cons p2 (.cons p7 (.cons p103211527 .nil))) (by decide +kernel)
private theorem row13438 : Covered 13438 13439 :=
  one (certified_pair (j:=13438) (d:=195) p2889922367 p2889922757 (by decide +kernel))
private theorem p4519 : Nat.Prime 4519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p14451763 : Nat.Prime 14451763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (41, 1), (4519, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p41 (.cons p4519 .nil))))) (by decide +kernel)
private theorem p1445176301 : Nat.Prime 1445176301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (14451763, 1)]) (.cons p2 (.cons p5 (.cons p14451763 .nil))) (by decide +kernel)
private theorem p2890352603 : Nat.Prime 2890352603 :=
  certified_prime (a:=2) (f:=[(2, 1), (1445176301, 1)]) (.cons p2 (.cons p1445176301 .nil)) (by decide +kernel)
private theorem p1193 : Nat.Prime 1193 :=
  certified_prime (a:=3) (f:=[(2, 3), (149, 1)]) (.cons p2 (.cons p149 .nil)) (by decide +kernel)
private theorem p409 : Nat.Prime 409 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p1637 : Nat.Prime 1637 :=
  certified_prime (a:=2) (f:=[(2, 2), (409, 1)]) (.cons p2 (.cons p409 .nil)) (by decide +kernel)
private theorem p2890352681 : Nat.Prime 2890352681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (1193, 1), (1637, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p1193 (.cons p1637 .nil))))) (by decide +kernel)
private theorem row13439 : Covered 13439 13440 :=
  one (certified_pair (j:=13439) (d:=39) p2890352603 p2890352681 (by decide +kernel))
private theorem p4583 : Nat.Prime 4583 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (79, 1)]) (.cons p2 (.cons p29 (.cons p79 .nil))) (by decide +kernel)
private theorem p2890782247 : Nat.Prime 2890782247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (503, 1), (4583, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p503 (.cons p4583 .nil)))))) (by decide +kernel)
private theorem p8863 : Nat.Prime 8863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p211 .nil)))) (by decide +kernel)
private theorem p106357 : Nat.Prime 106357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (8863, 1)]) (.cons p2 (.cons p3 (.cons p8863 .nil))) (by decide +kernel)
private theorem p2890783261 : Nat.Prime 2890783261 :=
  certified_prime (a:=14) (f:=[(2, 2), (3, 2), (5, 1), (151, 1), (106357, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p151 (.cons p106357 .nil))))) (by decide +kernel)
private theorem row13440 : Covered 13440 13441 :=
  one (certified_pair (j:=13440) (d:=507) p2890782247 p2890783261 (by decide +kernel))
private theorem p7103 : Nat.Prime 7103 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (67, 1)]) (.cons p2 (.cons p53 (.cons p67 .nil))) (by decide +kernel)
private theorem p568241 : Nat.Prime 568241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (7103, 1)]) (.cons p2 (.cons p5 (.cons p7103 .nil))) (by decide +kernel)
private theorem p1136483 : Nat.Prime 1136483 :=
  certified_prime (a:=2) (f:=[(2, 1), (568241, 1)]) (.cons p2 (.cons p568241 .nil)) (by decide +kernel)
private theorem p27275593 : Nat.Prime 27275593 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (1136483, 1)]) (.cons p2 (.cons p3 (.cons p1136483 .nil))) (by decide +kernel)
private theorem p2891212859 : Nat.Prime 2891212859 :=
  certified_prime (a:=2) (f:=[(2, 1), (53, 1), (27275593, 1)]) (.cons p2 (.cons p53 (.cons p27275593 .nil))) (by decide +kernel)
private theorem p4057 : Nat.Prime 4057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2891212937 : Nat.Prime 2891212937 :=
  certified_prime (a:=3) (f:=[(2, 3), (229, 1), (389, 1), (4057, 1)]) (.cons p2 (.cons p229 (.cons p389 (.cons p4057 .nil)))) (by decide +kernel)
private theorem row13441 : Covered 13441 13442 :=
  one (certified_pair (j:=13441) (d:=39) p2891212859 p2891212937 (by decide +kernel))
private theorem p6469 : Nat.Prime 6469 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p289164301 : Nat.Prime 289164301 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (149, 1), (6469, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p149 (.cons p6469 .nil))))) (by decide +kernel)
private theorem p2891643011 : Nat.Prime 2891643011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (289164301, 1)]) (.cons p2 (.cons p5 (.cons p289164301 .nil))) (by decide +kernel)
private theorem p99083 : Nat.Prime 99083 :=
  certified_prime (a:=2) (f:=[(2, 1), (107, 1), (463, 1)]) (.cons p2 (.cons p107 (.cons p463 .nil))) (by decide +kernel)
private theorem p594499 : Nat.Prime 594499 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (99083, 1)]) (.cons p2 (.cons p3 (.cons p99083 .nil))) (by decide +kernel)
private theorem p2891643137 : Nat.Prime 2891643137 :=
  certified_prime (a:=3) (f:=[(2, 8), (19, 1), (594499, 1)]) (.cons p2 (.cons p19 (.cons p594499 .nil))) (by decide +kernel)
private theorem row13442 : Covered 13442 13443 :=
  one (certified_pair (j:=13442) (d:=63) p2891643011 p2891643137 (by decide +kernel))
private theorem p4483 : Nat.Prime 4483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p96402433 : Nat.Prime 96402433 :=
  certified_prime (a:=10) (f:=[(2, 10), (3, 1), (7, 1), (4483, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4483 .nil)))) (by decide +kernel)
private theorem p2892072991 : Nat.Prime 2892072991 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (96402433, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p96402433 .nil)))) (by decide +kernel)
private theorem p1033 : Nat.Prime 1033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p8641 : Nat.Prime 8641 :=
  certified_prime (a:=17) (f:=[(2, 6), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2892073573 : Nat.Prime 2892073573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (1033, 1), (8641, 1)]) (.cons p2 (.cons p3 (.cons p1033 (.cons p8641 .nil)))) (by decide +kernel)
private theorem row13443 : Covered 13443 13444 :=
  one (certified_pair (j:=13443) (d:=291) p2892072991 p2892073573 (by decide +kernel))
private theorem p218401 : Nat.Prime 218401 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 1), (5, 2), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 .nil))))) (by decide +kernel)
private theorem p4804823 : Nat.Prime 4804823 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (218401, 1)]) (.cons p2 (.cons p11 (.cons p218401 .nil))) (by decide +kernel)
private theorem p2892503447 : Nat.Prime 2892503447 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (43, 1), (4804823, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p4804823 .nil)))) (by decide +kernel)
private theorem p73043 : Nat.Prime 73043 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (619, 1)]) (.cons p2 (.cons p59 (.cons p619 .nil))) (by decide +kernel)
private theorem p3652151 : Nat.Prime 3652151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (73043, 1)]) (.cons p2 (.cons p5 (.cons p73043 .nil))) (by decide +kernel)
private theorem p723125899 : Nat.Prime 723125899 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 1), (3652151, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p3652151 .nil)))) (by decide +kernel)
private theorem p2892503597 : Nat.Prime 2892503597 :=
  certified_prime (a:=2) (f:=[(2, 2), (723125899, 1)]) (.cons p2 (.cons p723125899 .nil)) (by decide +kernel)
private theorem row13444 : Covered 13444 13445 :=
  one (certified_pair (j:=13444) (d:=75) p2892503447 p2892503597 (by decide +kernel))
private theorem p9901 : Nat.Prime 9901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p36523 : Nat.Prime 36523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (2029, 1)]) (.cons p2 (.cons p3 (.cons p2029 .nil))) (by decide +kernel)
private theorem p146093 : Nat.Prime 146093 :=
  certified_prime (a:=2) (f:=[(2, 2), (36523, 1)]) (.cons p2 (.cons p36523 .nil)) (by decide +kernel)
private theorem p2892933587 : Nat.Prime 2892933587 :=
  certified_prime (a:=2) (f:=[(2, 1), (9901, 1), (146093, 1)]) (.cons p2 (.cons p9901 (.cons p146093 .nil))) (by decide +kernel)
private theorem p5479 : Nat.Prime 5479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 .nil)))) (by decide +kernel)
private theorem p131497 : Nat.Prime 131497 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (5479, 1)]) (.cons p2 (.cons p3 (.cons p5479 .nil))) (by decide +kernel)
private theorem p2892934001 : Nat.Prime 2892934001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (11, 1), (131497, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p131497 .nil)))) (by decide +kernel)
private theorem row13445 : Covered 13445 13446 :=
  one (certified_pair (j:=13445) (d:=207) p2892933587 p2892934001 (by decide +kernel))
private theorem p1301 : Nat.Prime 1301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p124897 : Nat.Prime 124897 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (1301, 1)]) (.cons p2 (.cons p3 (.cons p1301 .nil))) (by decide +kernel)
private theorem p2893363903 : Nat.Prime 2893363903 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 4), (11, 1), (13, 1), (124897, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p124897 .nil))))) (by decide +kernel)
private theorem p673 : Nat.Prime 673 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2893364293 : Nat.Prime 2893364293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (31, 1), (127, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 (.cons p127 (.cons p673 .nil))))))) (by decide +kernel)
private theorem row13446 : Covered 13446 13447 :=
  one (certified_pair (j:=13446) (d:=195) p2893363903 p2893364293 (by decide +kernel))
private theorem p11717 : Nat.Prime 11717 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (101, 1)]) (.cons p2 (.cons p29 (.cons p101 .nil))) (by decide +kernel)
private theorem p2893794359 : Nat.Prime 2893794359 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (23, 1), (59, 1), (11717, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p23 (.cons p59 (.cons p11717 .nil)))))) (by decide +kernel)
private theorem p1439 : Nat.Prime 1439 :=
  certified_prime (a:=7) (f:=[(2, 1), (719, 1)]) (.cons p2 (.cons p719 .nil)) (by decide +kernel)
private theorem p65768057 : Nat.Prime 65768057 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (197, 1), (1439, 1)]) (.cons p2 (.cons p29 (.cons p197 (.cons p1439 .nil)))) (by decide +kernel)
private theorem p2893794509 : Nat.Prime 2893794509 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (65768057, 1)]) (.cons p2 (.cons p11 (.cons p65768057 .nil))) (by decide +kernel)
private theorem row13447 : Covered 13447 13448 :=
  one (certified_pair (j:=13447) (d:=75) p2893794359 p2893794509 (by decide +kernel))
private theorem p8849 : Nat.Prime 8849 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (79, 1)]) (.cons p2 (.cons p7 (.cons p79 .nil))) (by decide +kernel)
private theorem p11681 : Nat.Prime 11681 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p73 .nil))) (by decide +kernel)
private theorem p2894224733 : Nat.Prime 2894224733 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (8849, 1), (11681, 1)]) (.cons p2 (.cons p7 (.cons p8849 (.cons p11681 .nil)))) (by decide +kernel)
private theorem p439 : Nat.Prime 439 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p18439 : Nat.Prime 18439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (439, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p439 .nil)))) (by decide +kernel)
private theorem p73757 : Nat.Prime 73757 :=
  certified_prime (a:=2) (f:=[(2, 2), (18439, 1)]) (.cons p2 (.cons p18439 .nil)) (by decide +kernel)
private theorem p16079027 : Nat.Prime 16079027 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (73757, 1)]) (.cons p2 (.cons p109 (.cons p73757 .nil))) (by decide +kernel)
private theorem p289422487 : Nat.Prime 289422487 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (16079027, 1)]) (.cons p2 (.cons p3 (.cons p16079027 .nil))) (by decide +kernel)
private theorem p2894224871 : Nat.Prime 2894224871 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (289422487, 1)]) (.cons p2 (.cons p5 (.cons p289422487 .nil))) (by decide +kernel)
private theorem row13448 : Covered 13448 13449 :=
  one (certified_pair (j:=13448) (d:=69) p2894224733 p2894224871 (by decide +kernel))
private theorem p8969 : Nat.Prime 8969 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (59, 1)]) (.cons p2 (.cons p19 (.cons p59 .nil))) (by decide +kernel)
private theorem p2894655061 : Nat.Prime 2894655061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (11, 1), (163, 1), (8969, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p163 (.cons p8969 .nil)))))) (by decide +kernel)
private theorem p1049 : Nat.Prime 1049 :=
  certified_prime (a:=3) (f:=[(2, 3), (131, 1)]) (.cons p2 (.cons p131 .nil)) (by decide +kernel)
private theorem p2099 : Nat.Prime 2099 :=
  certified_prime (a:=2) (f:=[(2, 1), (1049, 1)]) (.cons p2 (.cons p1049 .nil)) (by decide +kernel)
private theorem p482442557 : Nat.Prime 482442557 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 1), (1553, 1), (2099, 1)]) (.cons p2 (.cons p37 (.cons p1553 (.cons p2099 .nil)))) (by decide +kernel)
private theorem p2894655343 : Nat.Prime 2894655343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (482442557, 1)]) (.cons p2 (.cons p3 (.cons p482442557 .nil))) (by decide +kernel)
private theorem row13449 : Covered 13449 13450 :=
  one (certified_pair (j:=13449) (d:=141) p2894655061 p2894655343 (by decide +kernel))
private theorem p45589 : Nat.Prime 45589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p131 .nil)))) (by decide +kernel)
private theorem p2461807 : Nat.Prime 2461807 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (45589, 1)]) (.cons p2 (.cons p3 (.cons p45589 .nil))) (by decide +kernel)
private theorem p14770843 : Nat.Prime 14770843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (2461807, 1)]) (.cons p2 (.cons p3 (.cons p2461807 .nil))) (by decide +kernel)
private theorem p2895085229 : Nat.Prime 2895085229 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (14770843, 1)]) (.cons p2 (.cons p7 (.cons p14770843 .nil))) (by decide +kernel)
private theorem p17107 : Nat.Prime 17107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2851, 1)]) (.cons p2 (.cons p3 (.cons p2851 .nil))) (by decide +kernel)
private theorem p2895086039 : Nat.Prime 2895086039 :=
  certified_prime (a:=23) (f:=[(2, 1), (13, 1), (23, 1), (283, 1), (17107, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p283 (.cons p17107 .nil))))) (by decide +kernel)
private theorem row13450 : Covered 13450 13451 :=
  one (certified_pair (j:=13450) (d:=405) p2895085229 p2895086039 (by decide +kernel))
private theorem p71473 : Nat.Prime 71473 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (1489, 1)]) (.cons p2 (.cons p3 (.cons p1489 .nil))) (by decide +kernel)
private theorem p1715353 : Nat.Prime 1715353 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (71473, 1)]) (.cons p2 (.cons p3 (.cons p71473 .nil))) (by decide +kernel)
private theorem p1447757933 : Nat.Prime 1447757933 :=
  certified_prime (a:=2) (f:=[(2, 2), (211, 1), (1715353, 1)]) (.cons p2 (.cons p211 (.cons p1715353 .nil))) (by decide +kernel)
private theorem p2895515867 : Nat.Prime 2895515867 :=
  certified_prime (a:=2) (f:=[(2, 1), (1447757933, 1)]) (.cons p2 (.cons p1447757933 .nil)) (by decide +kernel)
private theorem p1847 : Nat.Prime 1847 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (71, 1)]) (.cons p2 (.cons p13 (.cons p71 .nil))) (by decide +kernel)
private theorem p254887 : Nat.Prime 254887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (1847, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p1847 .nil)))) (by decide +kernel)
private theorem p361939541 : Nat.Prime 361939541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (71, 1), (254887, 1)]) (.cons p2 (.cons p5 (.cons p71 (.cons p254887 .nil)))) (by decide +kernel)
private theorem p2895516329 : Nat.Prime 2895516329 :=
  certified_prime (a:=3) (f:=[(2, 3), (361939541, 1)]) (.cons p2 (.cons p361939541 .nil)) (by decide +kernel)
private theorem row13451 : Covered 13451 13452 :=
  one (certified_pair (j:=13451) (d:=231) p2895515867 p2895516329 (by decide +kernel))
private theorem p96531553 : Nat.Prime 96531553 :=
  certified_prime (a:=10) (f:=[(2, 5), (3, 2), (13, 1), (19, 1), (23, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p23 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p2895946591 : Nat.Prime 2895946591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (96531553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p96531553 .nil)))) (by decide +kernel)
private theorem p2895946597 : Nat.Prime 2895946597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (8969, 2)]) (.cons p2 (.cons p3 (.cons p8969 .nil))) (by decide +kernel)
private theorem row13452 : Covered 13452 13453 :=
  one (certified_pair (j:=13452) (d:=3) p2895946591 p2895946597 (by decide +kernel))
private theorem p2689 : Nat.Prime 2689 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2129689 : Nat.Prime 2129689 :=
  certified_prime (a:=34) (f:=[(2, 3), (3, 2), (11, 1), (2689, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p2689 .nil)))) (by decide +kernel)
private theorem p2896377041 : Nat.Prime 2896377041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1), (2129689, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2129689 .nil)))) (by decide +kernel)
private theorem p14338501 : Nat.Prime 14338501 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 3), (11, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p79 .nil))))) (by decide +kernel)
private theorem p2896377203 : Nat.Prime 2896377203 :=
  certified_prime (a:=2) (f:=[(2, 1), (101, 1), (14338501, 1)]) (.cons p2 (.cons p101 (.cons p14338501 .nil))) (by decide +kernel)
private theorem row13453 : Covered 13453 13454 :=
  one (certified_pair (j:=13453) (d:=81) p2896377041 p2896377203 (by decide +kernel))
private theorem p769 : Nat.Prime 769 :=
  certified_prime (a:=11) (f:=[(2, 8), (3, 1)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p289680763 : Nat.Prime 289680763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (769, 1), (8969, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p769 (.cons p8969 .nil))))) (by decide +kernel)
private theorem p2896807631 : Nat.Prime 2896807631 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (289680763, 1)]) (.cons p2 (.cons p5 (.cons p289680763 .nil))) (by decide +kernel)
private theorem p7958263 : Nat.Prime 7958263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (257, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 (.cons p397 .nil))))) (by decide +kernel)
private theorem p2896807733 : Nat.Prime 2896807733 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (7958263, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p7958263 .nil)))) (by decide +kernel)
private theorem row13454 : Covered 13454 13455 :=
  one (certified_pair (j:=13454) (d:=51) p2896807631 p2896807733 (by decide +kernel))
private theorem p1063597 : Nat.Prime 1063597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (61, 1), (1453, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p1453 .nil)))) (by decide +kernel)
private theorem p2897238229 : Nat.Prime 2897238229 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (227, 1), (1063597, 1)]) (.cons p2 (.cons p3 (.cons p227 (.cons p1063597 .nil)))) (by decide +kernel)
private theorem p238103 : Nat.Prime 238103 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (47, 1), (149, 1)]) (.cons p2 (.cons p17 (.cons p47 (.cons p149 .nil)))) (by decide +kernel)
private theorem p2857237 : Nat.Prime 2857237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (238103, 1)]) (.cons p2 (.cons p3 (.cons p238103 .nil))) (by decide +kernel)
private theorem p2897238319 : Nat.Prime 2897238319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 2), (2857237, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p2857237 .nil)))) (by decide +kernel)
private theorem row13455 : Covered 13455 13456 :=
  one (certified_pair (j:=13455) (d:=45) p2897238229 p2897238319 (by decide +kernel))
private theorem p677 : Nat.Prime 677 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2)]) (.cons p2 (.cons p13 .nil)) (by decide +kernel)
private theorem p181104271 : Nat.Prime 181104271 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (241, 1), (677, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p241 (.cons p677 .nil)))))) (by decide +kernel)
private theorem p2897668337 : Nat.Prime 2897668337 :=
  certified_prime (a:=3) (f:=[(2, 4), (181104271, 1)]) (.cons p2 (.cons p181104271 .nil)) (by decide +kernel)
private theorem p1201 : Nat.Prime 1201 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p57649 : Nat.Prime 57649 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p1201 .nil))) (by decide +kernel)
private theorem p23751389 : Nat.Prime 23751389 :=
  certified_prime (a:=2) (f:=[(2, 2), (103, 1), (57649, 1)]) (.cons p2 (.cons p103 (.cons p57649 .nil))) (by decide +kernel)
private theorem p2897669459 : Nat.Prime 2897669459 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (23751389, 1)]) (.cons p2 (.cons p61 (.cons p23751389 .nil))) (by decide +kernel)
private theorem row13456 : Covered 13456 13457 :=
  one (certified_pair (j:=13456) (d:=561) p2897668337 p2897669459 (by decide +kernel))
private theorem p109387 : Nat.Prime 109387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (59, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p103 .nil)))) (by decide +kernel)
private theorem p2898099179 : Nat.Prime 2898099179 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (1019, 1), (109387, 1)]) (.cons p2 (.cons p13 (.cons p1019 (.cons p109387 .nil)))) (by decide +kernel)
private theorem p7211 : Nat.Prime 7211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p14423 : Nat.Prime 14423 :=
  certified_prime (a:=5) (f:=[(2, 1), (7211, 1)]) (.cons p2 (.cons p7211 .nil)) (by decide +kernel)
private theorem p25117 : Nat.Prime 25117 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p23 .nil))))) (by decide +kernel)
private theorem p2898099929 : Nat.Prime 2898099929 :=
  certified_prime (a:=3) (f:=[(2, 3), (14423, 1), (25117, 1)]) (.cons p2 (.cons p14423 (.cons p25117 .nil))) (by decide +kernel)
private theorem row13457 : Covered 13457 13458 :=
  one (certified_pair (j:=13457) (d:=375) p2898099179 p2898099929 (by decide +kernel))
private theorem p10501921 : Nat.Prime 10501921 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 3), (5, 1), (11, 1), (13, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p17 .nil)))))) (by decide +kernel)
private theorem p483088367 : Nat.Prime 483088367 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (10501921, 1)]) (.cons p2 (.cons p23 (.cons p10501921 .nil))) (by decide +kernel)
private theorem p2898530203 : Nat.Prime 2898530203 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (483088367, 1)]) (.cons p2 (.cons p3 (.cons p483088367 .nil))) (by decide +kernel)
private theorem p2239 : Nat.Prime 2239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (373, 1)]) (.cons p2 (.cons p3 (.cons p373 .nil))) (by decide +kernel)
private theorem p277637 : Nat.Prime 277637 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (2239, 1)]) (.cons p2 (.cons p31 (.cons p2239 .nil))) (by decide +kernel)
private theorem p2898530281 : Nat.Prime 2898530281 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (29, 1), (277637, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p277637 .nil))))) (by decide +kernel)
private theorem row13458 : Covered 13458 13459 :=
  one (certified_pair (j:=13458) (d:=39) p2898530203 p2898530281 (by decide +kernel))
private theorem p449 : Nat.Prime 449 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p6287 : Nat.Prime 6287 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (449, 1)]) (.cons p2 (.cons p7 (.cons p449 .nil))) (by decide +kernel)
private theorem p207068633 : Nat.Prime 207068633 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (179, 1), (6287, 1)]) (.cons p2 (.cons p23 (.cons p179 (.cons p6287 .nil)))) (by decide +kernel)
private theorem p2898960863 : Nat.Prime 2898960863 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (207068633, 1)]) (.cons p2 (.cons p7 (.cons p207068633 .nil))) (by decide +kernel)
private theorem p1697 : Nat.Prime 1697 :=
  certified_prime (a:=3) (f:=[(2, 5), (53, 1)]) (.cons p2 (.cons p53 .nil)) (by decide +kernel)
private theorem p13577 : Nat.Prime 13577 :=
  certified_prime (a:=3) (f:=[(2, 3), (1697, 1)]) (.cons p2 (.cons p1697 .nil)) (by decide +kernel)
private theorem p144948053 : Nat.Prime 144948053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (157, 1), (13577, 1)]) (.cons p2 (.cons p17 (.cons p157 (.cons p13577 .nil)))) (by decide +kernel)
private theorem p2898961061 : Nat.Prime 2898961061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (144948053, 1)]) (.cons p2 (.cons p5 (.cons p144948053 .nil))) (by decide +kernel)
private theorem row13459 : Covered 13459 13460 :=
  one (certified_pair (j:=13459) (d:=99) p2898960863 p2898961061 (by decide +kernel))
private theorem p2899391501 : Nat.Prime 2899391501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (23, 1), (53, 1), (67, 1), (71, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p53 (.cons p67 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p21269 : Nat.Prime 21269 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (409, 1)]) (.cons p2 (.cons p13 (.cons p409 .nil))) (by decide +kernel)
private theorem p1701521 : Nat.Prime 1701521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (21269, 1)]) (.cons p2 (.cons p5 (.cons p21269 .nil))) (by decide +kernel)
private theorem p20418253 : Nat.Prime 20418253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1701521, 1)]) (.cons p2 (.cons p3 (.cons p1701521 .nil))) (by decide +kernel)
private theorem p2899391927 : Nat.Prime 2899391927 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (20418253, 1)]) (.cons p2 (.cons p71 (.cons p20418253 .nil))) (by decide +kernel)
private theorem row13460 : Covered 13460 13461 :=
  one (certified_pair (j:=13460) (d:=213) p2899391501 p2899391927 (by decide +kernel))
private theorem p194723 : Nat.Prime 194723 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (53, 1), (167, 1)]) (.cons p2 (.cons p11 (.cons p53 (.cons p167 .nil)))) (by decide +kernel)
private theorem p389447 : Nat.Prime 389447 :=
  certified_prime (a:=5) (f:=[(2, 1), (194723, 1)]) (.cons p2 (.cons p194723 .nil)) (by decide +kernel)
private theorem p2899822363 : Nat.Prime 2899822363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (73, 1), (389447, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p73 (.cons p389447 .nil))))) (by decide +kernel)
private theorem p17260849 : Nat.Prime 17260849 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 2), (11, 1), (17, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p641 .nil))))) (by decide +kernel)
private theorem p2899822633 : Nat.Prime 2899822633 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (17260849, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17260849 .nil)))) (by decide +kernel)
private theorem row13461 : Covered 13461 13462 :=
  one (certified_pair (j:=13461) (d:=135) p2899822363 p2899822633 (by decide +kernel))
private theorem p20897 : Nat.Prime 20897 :=
  certified_prime (a:=3) (f:=[(2, 5), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p2900252837 : Nat.Prime 2900252837 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (157, 1), (20897, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p157 (.cons p20897 .nil))))) (by decide +kernel)
private theorem p947 : Nat.Prime 947 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (43, 1)]) (.cons p2 (.cons p11 (.cons p43 .nil))) (by decide +kernel)
private theorem p2900253791 : Nat.Prime 2900253791 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (7, 1), (67, 1), (653, 1), (947, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p67 (.cons p653 (.cons p947 .nil)))))) (by decide +kernel)
private theorem row13462 : Covered 13462 13463 :=
  one (certified_pair (j:=13462) (d:=477) p2900252837 p2900253791 (by decide +kernel))
private theorem p2113 : Nat.Prime 2113 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p17159 : Nat.Prime 17159 :=
  certified_prime (a:=7) (f:=[(2, 1), (23, 1), (373, 1)]) (.cons p2 (.cons p23 (.cons p373 .nil))) (by decide +kernel)
private theorem p34319 : Nat.Prime 34319 :=
  certified_prime (a:=19) (f:=[(2, 1), (17159, 1)]) (.cons p2 (.cons p17159 .nil)) (by decide +kernel)
private theorem p68639 : Nat.Prime 68639 :=
  certified_prime (a:=7) (f:=[(2, 1), (34319, 1)]) (.cons p2 (.cons p34319 .nil)) (by decide +kernel)
private theorem p2900684141 : Nat.Prime 2900684141 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (2113, 1), (68639, 1)]) (.cons p2 (.cons p5 (.cons p2113 (.cons p68639 .nil)))) (by decide +kernel)
private theorem p2693 : Nat.Prime 2693 :=
  certified_prime (a:=2) (f:=[(2, 2), (673, 1)]) (.cons p2 (.cons p673 .nil)) (by decide +kernel)
private theorem p131849281 : Nat.Prime 131849281 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (5, 1), (17, 1), (2693, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p2693 .nil))))) (by decide +kernel)
private theorem p2900684183 : Nat.Prime 2900684183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (131849281, 1)]) (.cons p2 (.cons p11 (.cons p131849281 .nil))) (by decide +kernel)
private theorem row13463 : Covered 13463 13464 :=
  one (certified_pair (j:=13463) (d:=21) p2900684141 p2900684183 (by decide +kernel))
private theorem p3503761 : Nat.Prime 3503761 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (1123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1123 .nil))))) (by decide +kernel)
private theorem p161173007 : Nat.Prime 161173007 :=
  certified_prime (a:=5) (f:=[(2, 1), (23, 1), (3503761, 1)]) (.cons p2 (.cons p23 (.cons p3503761 .nil))) (by decide +kernel)
private theorem p2901114127 : Nat.Prime 2901114127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (161173007, 1)]) (.cons p2 (.cons p3 (.cons p161173007 .nil))) (by decide +kernel)
private theorem p40293277 : Nat.Prime 40293277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1787, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p1787 (.cons p1879 .nil)))) (by decide +kernel)
private theorem p241759663 : Nat.Prime 241759663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (40293277, 1)]) (.cons p2 (.cons p3 (.cons p40293277 .nil))) (by decide +kernel)
private theorem p2901115957 : Nat.Prime 2901115957 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (241759663, 1)]) (.cons p2 (.cons p3 (.cons p241759663 .nil))) (by decide +kernel)
private theorem row13464 : Covered 13464 13465 :=
  one (certified_pair (j:=13464) (d:=915) p2901114127 p2901115957 (by decide +kernel))
private theorem p95089 : Nat.Prime 95089 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem p2901545747 : Nat.Prime 2901545747 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (73, 1), (95089, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p73 (.cons p95089 .nil))))) (by decide +kernel)
private theorem p18134663 : Nat.Prime 18134663 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (37, 1), (2693, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p37 (.cons p2693 .nil))))) (by decide +kernel)
private theorem p36269327 : Nat.Prime 36269327 :=
  certified_prime (a:=5) (f:=[(2, 1), (18134663, 1)]) (.cons p2 (.cons p18134663 .nil)) (by decide +kernel)
private theorem p2901546161 : Nat.Prime 2901546161 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (36269327, 1)]) (.cons p2 (.cons p5 (.cons p36269327 .nil))) (by decide +kernel)
private theorem row13465 : Covered 13465 13466 :=
  one (certified_pair (j:=13465) (d:=207) p2901545747 p2901546161 (by decide +kernel))
private theorem p110291 : Nat.Prime 110291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p269 .nil)))) (by decide +kernel)
private theorem p2901976793 : Nat.Prime 2901976793 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (23, 1), (110291, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p23 (.cons p110291 .nil))))) (by decide +kernel)
private theorem p2591 : Nat.Prime 2591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p5437 : Nat.Prime 5437 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p2901977003 : Nat.Prime 2901977003 :=
  certified_prime (a:=2) (f:=[(2, 1), (103, 1), (2591, 1), (5437, 1)]) (.cons p2 (.cons p103 (.cons p2591 (.cons p5437 .nil)))) (by decide +kernel)
private theorem row13466 : Covered 13466 13467 :=
  one (certified_pair (j:=13466) (d:=105) p2901976793 p2901977003 (by decide +kernel))
private theorem p5167 : Nat.Prime 5167 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (7, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2902407241 : Nat.Prime 2902407241 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (151, 1), (5167, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p151 (.cons p5167 .nil)))))) (by decide +kernel)
private theorem p15439 : Nat.Prime 15439 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 .nil)))) (by decide +kernel)
private theorem p161244917 : Nat.Prime 161244917 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (373, 1), (15439, 1)]) (.cons p2 (.cons p7 (.cons p373 (.cons p15439 .nil)))) (by decide +kernel)
private theorem p2902408507 : Nat.Prime 2902408507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (161244917, 1)]) (.cons p2 (.cons p3 (.cons p161244917 .nil))) (by decide +kernel)
private theorem row13467 : Covered 13467 13468 :=
  one (certified_pair (j:=13467) (d:=633) p2902407241 p2902408507 (by decide +kernel))
private theorem p18911 : Nat.Prime 18911 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (31, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2902838501 : Nat.Prime 2902838501 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 3), (307, 1), (18911, 1)]) (.cons p2 (.cons p5 (.cons p307 (.cons p18911 .nil)))) (by decide +kernel)
private theorem p9833 : Nat.Prime 9833 :=
  certified_prime (a:=3) (f:=[(2, 3), (1229, 1)]) (.cons p2 (.cons p1229 .nil)) (by decide +kernel)
private theorem p147607 : Nat.Prime 147607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (73, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p337 .nil)))) (by decide +kernel)
private theorem p2902839263 : Nat.Prime 2902839263 :=
  certified_prime (a:=5) (f:=[(2, 1), (9833, 1), (147607, 1)]) (.cons p2 (.cons p9833 (.cons p147607 .nil))) (by decide +kernel)
private theorem row13468 : Covered 13468 13469 :=
  one (certified_pair (j:=13468) (d:=381) p2902838501 p2902839263 (by decide +kernel))
private theorem p413807 : Nat.Prime 413807 :=
  certified_prime (a:=5) (f:=[(2, 1), (113, 1), (1831, 1)]) (.cons p2 (.cons p113 (.cons p1831 .nil))) (by decide +kernel)
private theorem p2903269913 : Nat.Prime 2903269913 :=
  certified_prime (a:=3) (f:=[(2, 3), (877, 1), (413807, 1)]) (.cons p2 (.cons p877 (.cons p413807 .nil))) (by decide +kernel)
private theorem p6733 : Nat.Prime 6733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p13196681 : Nat.Prime 13196681 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 2), (6733, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6733 .nil)))) (by decide +kernel)
private theorem p26393363 : Nat.Prime 26393363 :=
  certified_prime (a:=2) (f:=[(2, 1), (13196681, 1)]) (.cons p2 (.cons p13196681 .nil)) (by decide +kernel)
private theorem p2903269931 : Nat.Prime 2903269931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (26393363, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p26393363 .nil)))) (by decide +kernel)
private theorem row13469 : Covered 13469 13470 :=
  one (certified_pair (j:=13469) (d:=9) p2903269913 p2903269931 (by decide +kernel))
private theorem p16061 : Nat.Prime 16061 :=
  certified_prime (a:=12) (f:=[(2, 2), (5, 1), (11, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p73 .nil)))) (by decide +kernel)
private theorem p5974693 : Nat.Prime 5974693 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (31, 1), (16061, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p16061 .nil)))) (by decide +kernel)
private theorem p2903700799 : Nat.Prime 2903700799 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (5974693, 1)]) (.cons p2 (.cons p3 (.cons p5974693 .nil))) (by decide +kernel)
private theorem p3967 : Nat.Prime 3967 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (661, 1)]) (.cons p2 (.cons p3 (.cons p661 .nil))) (by decide +kernel)
private theorem p2903701189 : Nat.Prime 2903701189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (181, 1), (337, 1), (3967, 1)]) (.cons p2 (.cons p3 (.cons p181 (.cons p337 (.cons p3967 .nil))))) (by decide +kernel)
private theorem row13470 : Covered 13470 13471 :=
  one (certified_pair (j:=13470) (d:=195) p2903700799 p2903701189 (by decide +kernel))
private theorem p2904131189 : Nat.Prime 2904131189 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (61, 1), (113, 1), (367, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p61 (.cons p113 (.cons p367 .nil)))))) (by decide +kernel)
private theorem p8695009 : Nat.Prime 8695009 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 2), (7, 1), (19, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p227 .nil))))) (by decide +kernel)
private theorem p2904133007 : Nat.Prime 2904133007 :=
  certified_prime (a:=5) (f:=[(2, 1), (167, 1), (8695009, 1)]) (.cons p2 (.cons p167 (.cons p8695009 .nil))) (by decide +kernel)
private theorem row13471 : Covered 13471 13472 :=
  one (certified_pair (j:=13471) (d:=909) p2904131189 p2904133007 (by decide +kernel))
private theorem p5903 : Nat.Prime 5903 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (227, 1)]) (.cons p2 (.cons p13 (.cons p227 .nil))) (by decide +kernel)
private theorem p11807 : Nat.Prime 11807 :=
  certified_prime (a:=5) (f:=[(2, 1), (5903, 1)]) (.cons p2 (.cons p5903 .nil)) (by decide +kernel)
private theorem p70843 : Nat.Prime 70843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11807, 1)]) (.cons p2 (.cons p3 (.cons p11807 .nil))) (by decide +kernel)
private theorem p145228151 : Nat.Prime 145228151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (41, 1), (70843, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p70843 .nil)))) (by decide +kernel)
private theorem p2904563021 : Nat.Prime 2904563021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (145228151, 1)]) (.cons p2 (.cons p5 (.cons p145228151 .nil))) (by decide +kernel)
private theorem p726140861 : Nat.Prime 726140861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (29, 1), (131, 1), (503, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 (.cons p131 (.cons p503 .nil)))))) (by decide +kernel)
private theorem p1452281723 : Nat.Prime 1452281723 :=
  certified_prime (a:=2) (f:=[(2, 1), (726140861, 1)]) (.cons p2 (.cons p726140861 .nil)) (by decide +kernel)
private theorem p2904563447 : Nat.Prime 2904563447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1452281723, 1)]) (.cons p2 (.cons p1452281723 .nil)) (by decide +kernel)
private theorem row13472 : Covered 13472 13473 :=
  one (certified_pair (j:=13472) (d:=213) p2904563021 p2904563447 (by decide +kernel))
private theorem p51137 : Nat.Prime 51137 :=
  certified_prime (a:=3) (f:=[(2, 6), (17, 1), (47, 1)]) (.cons p2 (.cons p17 (.cons p47 .nil))) (by decide +kernel)
private theorem p920467 : Nat.Prime 920467 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (51137, 1)]) (.cons p2 (.cons p3 (.cons p51137 .nil))) (by decide +kernel)
private theorem p2904993853 : Nat.Prime 2904993853 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (263, 1), (920467, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p920467 .nil)))) (by decide +kernel)
private theorem p135431 : Nat.Prime 135431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (467, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p467 .nil)))) (by decide +kernel)
private theorem p2904994951 : Nat.Prime 2904994951 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 2), (11, 1), (13, 1), (135431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p13 (.cons p135431 .nil)))))) (by decide +kernel)
private theorem row13473 : Covered 13473 13474 :=
  one (certified_pair (j:=13473) (d:=549) p2904993853 p2904994951 (by decide +kernel))
private theorem p4973 : Nat.Prime 4973 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (113, 1)]) (.cons p2 (.cons p11 (.cons p113 .nil))) (by decide +kernel)
private theorem p2905425521 : Nat.Prime 2905425521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (67, 1), (109, 1), (4973, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p109 (.cons p4973 .nil))))) (by decide +kernel)
private theorem p19697 : Nat.Prime 19697 :=
  certified_prime (a:=3) (f:=[(2, 4), (1231, 1)]) (.cons p2 (.cons p1231 .nil)) (by decide +kernel)
private theorem p2905425683 : Nat.Prime 2905425683 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (563, 1), (19697, 1)]) (.cons p2 (.cons p131 (.cons p563 (.cons p19697 .nil)))) (by decide +kernel)
private theorem row13474 : Covered 13474 13475 :=
  one (certified_pair (j:=13474) (d:=81) p2905425521 p2905425683 (by decide +kernel))
private theorem p3037 : Nat.Prime 3037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 .nil)))) (by decide +kernel)
private theorem p3767 : Nat.Prime 3767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (269, 1)]) (.cons p2 (.cons p7 (.cons p269 .nil))) (by decide +kernel)
private theorem p2905856267 : Nat.Prime 2905856267 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (3037, 1), (3767, 1)]) (.cons p2 (.cons p127 (.cons p3037 (.cons p3767 .nil)))) (by decide +kernel)
private theorem p293 : Nat.Prime 293 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1)]) (.cons p2 (.cons p73 .nil)) (by decide +kernel)
private theorem p7264643 : Nat.Prime 7264643 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (11, 1), (23, 1), (293, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p23 (.cons p293 .nil))))) (by decide +kernel)
private theorem p14529287 : Nat.Prime 14529287 :=
  certified_prime (a:=5) (f:=[(2, 1), (7264643, 1)]) (.cons p2 (.cons p7264643 .nil)) (by decide +kernel)
private theorem p2905857401 : Nat.Prime 2905857401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (14529287, 1)]) (.cons p2 (.cons p5 (.cons p14529287 .nil))) (by decide +kernel)
private theorem row13475 : Covered 13475 13476 :=
  one (certified_pair (j:=13475) (d:=567) p2905856267 p2905857401 (by decide +kernel))
private theorem p787 : Nat.Prime 787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p131 .nil))) (by decide +kernel)
private theorem p146383 : Nat.Prime 146383 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (31, 1), (787, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p787 .nil)))) (by decide +kernel)
private theorem p2906288083 : Nat.Prime 2906288083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (1103, 1), (146383, 1)]) (.cons p2 (.cons p3 (.cons p1103 (.cons p146383 .nil)))) (by decide +kernel)
private theorem p665359 : Nat.Prime 665359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (173, 1), (641, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p641 .nil)))) (by decide +kernel)
private theorem p2906288113 : Nat.Prime 2906288113 :=
  certified_prime (a:=15) (f:=[(2, 4), (3, 1), (7, 1), (13, 1), (665359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p665359 .nil))))) (by decide +kernel)
private theorem row13476 : Covered 13476 13477 :=
  one (certified_pair (j:=13476) (d:=15) p2906288083 p2906288113 (by decide +kernel))
private theorem p4493 : Nat.Prime 4493 :=
  certified_prime (a:=2) (f:=[(2, 2), (1123, 1)]) (.cons p2 (.cons p1123 .nil)) (by decide +kernel)
private theorem p26959 : Nat.Prime 26959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (4493, 1)]) (.cons p2 (.cons p3 (.cons p4493 .nil))) (by decide +kernel)
private theorem p290671939 : Nat.Prime 290671939 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (599, 1), (26959, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p26959 .nil)))) (by decide +kernel)
private theorem p2906719391 : Nat.Prime 2906719391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (290671939, 1)]) (.cons p2 (.cons p5 (.cons p290671939 .nil))) (by decide +kernel)
private theorem p3851 : Nat.Prime 3851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (7, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2906719397 : Nat.Prime 2906719397 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (3851, 2)]) (.cons p2 (.cons p7 (.cons p3851 .nil))) (by decide +kernel)
private theorem row13477 : Covered 13477 13478 :=
  one (certified_pair (j:=13477) (d:=3) p2906719391 p2906719397 (by decide +kernel))
private theorem p5711 : Nat.Prime 5711 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (571, 1)]) (.cons p2 (.cons p5 (.cons p571 .nil))) (by decide +kernel)
private theorem p127261 : Nat.Prime 127261 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 .nil))))) (by decide +kernel)
private theorem p1453575143 : Nat.Prime 1453575143 :=
  certified_prime (a:=5) (f:=[(2, 1), (5711, 1), (127261, 1)]) (.cons p2 (.cons p5711 (.cons p127261 .nil))) (by decide +kernel)
private theorem p2907150287 : Nat.Prime 2907150287 :=
  certified_prime (a:=5) (f:=[(2, 1), (1453575143, 1)]) (.cons p2 (.cons p1453575143 .nil)) (by decide +kernel)
private theorem p773 : Nat.Prime 773 :=
  certified_prime (a:=2) (f:=[(2, 2), (193, 1)]) (.cons p2 (.cons p193 .nil)) (by decide +kernel)
private theorem p190159 : Nat.Prime 190159 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (773, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p773 .nil)))) (by decide +kernel)
private theorem p7986679 : Nat.Prime 7986679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (190159, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p190159 .nil)))) (by decide +kernel)
private theorem p2907151157 : Nat.Prime 2907151157 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (7986679, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p7986679 .nil)))) (by decide +kernel)
private theorem row13478 : Covered 13478 13479 :=
  one (certified_pair (j:=13478) (d:=435) p2907150287 p2907151157 (by decide +kernel))
private theorem p3259 : Nat.Prime 3259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p2907582031 : Nat.Prime 2907582031 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (23, 1), (431, 1), (3259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p431 (.cons p3259 .nil)))))) (by decide +kernel)
private theorem p6607 : Nat.Prime 6607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (367, 1)]) (.cons p2 (.cons p3 (.cons p367 .nil))) (by decide +kernel)
private theorem p2907582133 : Nat.Prime 2907582133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 2), (31, 1), (6607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p31 (.cons p6607 .nil)))))) (by decide +kernel)
private theorem row13479 : Covered 13479 13480 :=
  one (certified_pair (j:=13479) (d:=51) p2907582031 p2907582133 (by decide +kernel))
private theorem p1861 : Nat.Prime 1861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p241931 : Nat.Prime 241931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (1861, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1861 .nil)))) (by decide +kernel)
private theorem p2908010621 : Nat.Prime 2908010621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (601, 1), (241931, 1)]) (.cons p2 (.cons p5 (.cons p601 (.cons p241931 .nil)))) (by decide +kernel)
private theorem p5503 : Nat.Prime 5503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p131 .nil)))) (by decide +kernel)
private theorem p264221 : Nat.Prime 264221 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (11, 1), (1201, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1201 .nil)))) (by decide +kernel)
private theorem p2908016327 : Nat.Prime 2908016327 :=
  certified_prime (a:=5) (f:=[(2, 1), (5503, 1), (264221, 1)]) (.cons p2 (.cons p5503 (.cons p264221 .nil))) (by decide +kernel)
private theorem row13480 : Covered 13480 13481 :=
  one (certified_pair (j:=13480) (d:=2853) p2908010621 p2908016327 (by decide +kernel))
private theorem p11719 : Nat.Prime 11719 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2908444859 : Nat.Prime 2908444859 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (29, 1), (389, 1), (11719, 1)]) (.cons p2 (.cons p11 (.cons p29 (.cons p389 (.cons p11719 .nil))))) (by decide +kernel)
private theorem p202877 : Nat.Prime 202877 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (757, 1)]) (.cons p2 (.cons p67 (.cons p757 .nil))) (by decide +kernel)
private theorem p11361113 : Nat.Prime 11361113 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (202877, 1)]) (.cons p2 (.cons p7 (.cons p202877 .nil))) (by decide +kernel)
private theorem p363555617 : Nat.Prime 363555617 :=
  certified_prime (a:=3) (f:=[(2, 5), (11361113, 1)]) (.cons p2 (.cons p11361113 .nil)) (by decide +kernel)
private theorem p2908444937 : Nat.Prime 2908444937 :=
  certified_prime (a:=3) (f:=[(2, 3), (363555617, 1)]) (.cons p2 (.cons p363555617 .nil)) (by decide +kernel)
private theorem row13481 : Covered 13481 13482 :=
  one (certified_pair (j:=13481) (d:=39) p2908444859 p2908444937 (by decide +kernel))
private theorem p149911 : Nat.Prime 149911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (19, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p263 .nil))))) (by decide +kernel)
private theorem p899467 : Nat.Prime 899467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (149911, 1)]) (.cons p2 (.cons p3 (.cons p149911 .nil))) (by decide +kernel)
private theorem p2908876279 : Nat.Prime 2908876279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (11, 1), (899467, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p899467 .nil))))) (by decide +kernel)
private theorem p26934041 : Nat.Prime 26934041 :=
  certified_prime (a:=11) (f:=[(2, 3), (5, 1), (7, 1), (29, 1), (31, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p31 (.cons p107 .nil)))))) (by decide +kernel)
private theorem p2908876429 : Nat.Prime 2908876429 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (26934041, 1)]) (.cons p2 (.cons p3 (.cons p26934041 .nil))) (by decide +kernel)
private theorem row13482 : Covered 13482 13483 :=
  one (certified_pair (j:=13482) (d:=75) p2908876279 p2908876429 (by decide +kernel))
private theorem p967 : Nat.Prime 967 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p63823 : Nat.Prime 63823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (967, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p967 .nil)))) (by decide +kernel)
private theorem p66120629 : Nat.Prime 66120629 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (37, 1), (63823, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p63823 .nil)))) (by decide +kernel)
private theorem p2909307677 : Nat.Prime 2909307677 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (66120629, 1)]) (.cons p2 (.cons p11 (.cons p66120629 .nil))) (by decide +kernel)
private theorem p78203 : Nat.Prime 78203 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (641, 1)]) (.cons p2 (.cons p61 (.cons p641 .nil))) (by decide +kernel)
private theorem p2909308007 : Nat.Prime 2909308007 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (19, 1), (89, 1), (78203, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p89 (.cons p78203 .nil))))) (by decide +kernel)
private theorem row13483 : Covered 13483 13484 :=
  one (certified_pair (j:=13483) (d:=165) p2909307677 p2909308007 (by decide +kernel))
private theorem p3793 : Nat.Prime 3793 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p8161 : Nat.Prime 8161 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2909739263 : Nat.Prime 2909739263 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (3793, 1), (8161, 1)]) (.cons p2 (.cons p47 (.cons p3793 (.cons p8161 .nil)))) (by decide +kernel)
private theorem p60343 : Nat.Prime 60343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (89, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p89 (.cons p113 .nil)))) (by decide +kernel)
private theorem p2909739461 : Nat.Prime 2909739461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (2411, 1), (60343, 1)]) (.cons p2 (.cons p5 (.cons p2411 (.cons p60343 .nil)))) (by decide +kernel)
private theorem row13484 : Covered 13484 13485 :=
  one (certified_pair (j:=13484) (d:=99) p2909739263 p2909739461 (by decide +kernel))
private theorem p2910170797 : Nat.Prime 2910170797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (19, 1), (823, 1), (1193, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p823 (.cons p1193 .nil)))))) (by decide +kernel)
private theorem p45779 : Nat.Prime 45779 :=
  certified_prime (a:=2) (f:=[(2, 1), (47, 1), (487, 1)]) (.cons p2 (.cons p47 (.cons p487 .nil))) (by decide +kernel)
private theorem p2910171031 : Nat.Prime 2910171031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (163, 1), (45779, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p163 (.cons p45779 .nil)))))) (by decide +kernel)
private theorem row13485 : Covered 13485 13486 :=
  one (certified_pair (j:=13485) (d:=117) p2910170797 p2910171031 (by decide +kernel))
private theorem p1669 : Nat.Prime 1669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p21799 : Nat.Prime 21799 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p173 .nil)))) (by decide +kernel)
private theorem p363825311 : Nat.Prime 363825311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (1669, 1), (21799, 1)]) (.cons p2 (.cons p5 (.cons p1669 (.cons p21799 .nil)))) (by decide +kernel)
private theorem p2910602489 : Nat.Prime 2910602489 :=
  certified_prime (a:=3) (f:=[(2, 3), (363825311, 1)]) (.cons p2 (.cons p363825311 .nil)) (by decide +kernel)
private theorem p76943 : Nat.Prime 76943 :=
  certified_prime (a:=10) (f:=[(2, 1), (17, 1), (31, 1), (73, 1)]) (.cons p2 (.cons p17 (.cons p31 (.cons p73 .nil)))) (by decide +kernel)
private theorem p1077203 : Nat.Prime 1077203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (76943, 1)]) (.cons p2 (.cons p7 (.cons p76943 .nil))) (by decide +kernel)
private theorem p2910602507 : Nat.Prime 2910602507 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (193, 1), (1077203, 1)]) (.cons p2 (.cons p7 (.cons p193 (.cons p1077203 .nil)))) (by decide +kernel)
private theorem row13486 : Covered 13486 13487 :=
  one (certified_pair (j:=13486) (d:=9) p2910602489 p2910602507 (by decide +kernel))
private theorem p254461 : Nat.Prime 254461 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (4241, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4241 .nil)))) (by decide +kernel)
private theorem p2911033841 : Nat.Prime 2911033841 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1), (13, 1), (254461, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p254461 .nil))))) (by decide +kernel)
private theorem p1021 : Nat.Prime 1021 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2741 : Nat.Prime 2741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1)]) (.cons p2 (.cons p5 (.cons p137 .nil))) (by decide +kernel)
private theorem p5483 : Nat.Prime 5483 :=
  certified_prime (a:=2) (f:=[(2, 1), (2741, 1)]) (.cons p2 (.cons p2741 .nil)) (by decide +kernel)
private theorem p111962861 : Nat.Prime 111962861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1021, 1), (5483, 1)]) (.cons p2 (.cons p5 (.cons p1021 (.cons p5483 .nil)))) (by decide +kernel)
private theorem p2911034387 : Nat.Prime 2911034387 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (111962861, 1)]) (.cons p2 (.cons p13 (.cons p111962861 .nil))) (by decide +kernel)
private theorem row13487 : Covered 13487 13488 :=
  one (certified_pair (j:=13487) (d:=273) p2911033841 p2911034387 (by decide +kernel))
private theorem p7523 : Nat.Prime 7523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3761, 1)]) (.cons p2 (.cons p3761 .nil)) (by decide +kernel)
private theorem p45139 : Nat.Prime 45139 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7523, 1)]) (.cons p2 (.cons p3 (.cons p7523 .nil))) (by decide +kernel)
private theorem p19409771 : Nat.Prime 19409771 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (45139, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p45139 .nil)))) (by decide +kernel)
private theorem p2911465651 : Nat.Prime 2911465651 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (19409771, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19409771 .nil)))) (by decide +kernel)
private theorem p7621 : Nat.Prime 7621 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p127 .nil)))) (by decide +kernel)
private theorem p2911465873 : Nat.Prime 2911465873 :=
  certified_prime (a:=17) (f:=[(2, 4), (3, 2), (7, 1), (379, 1), (7621, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p379 (.cons p7621 .nil))))) (by decide +kernel)
private theorem row13488 : Covered 13488 13489 :=
  one (certified_pair (j:=13488) (d:=111) p2911465651 p2911465873 (by decide +kernel))
private theorem p617 : Nat.Prime 617 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p7 (.cons p11 .nil))) (by decide +kernel)
private theorem p1067411 : Nat.Prime 1067411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (173, 1), (617, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p617 .nil)))) (by decide +kernel)
private theorem p66179483 : Nat.Prime 66179483 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (1067411, 1)]) (.cons p2 (.cons p31 (.cons p1067411 .nil))) (by decide +kernel)
private theorem p2911897253 : Nat.Prime 2911897253 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (66179483, 1)]) (.cons p2 (.cons p11 (.cons p66179483 .nil))) (by decide +kernel)
private theorem p1499 : Nat.Prime 1499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (107, 1)]) (.cons p2 (.cons p7 (.cons p107 .nil))) (by decide +kernel)
private theorem p15325777 : Nat.Prime 15325777 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (71, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p2911897631 : Nat.Prime 2911897631 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (19, 1), (15325777, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p15325777 .nil)))) (by decide +kernel)
private theorem row13489 : Covered 13489 13490 :=
  one (certified_pair (j:=13489) (d:=189) p2911897253 p2911897631 (by decide +kernel))
private theorem p5021257 : Nat.Prime 5021257 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (31, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p397 .nil))))) (by decide +kernel)
private theorem p2912329061 : Nat.Prime 2912329061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (29, 1), (5021257, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p5021257 .nil)))) (by decide +kernel)
private theorem p8179 : Nat.Prime 8179 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (29, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p47 .nil)))) (by decide +kernel)
private theorem p178037 : Nat.Prime 178037 :=
  certified_prime (a:=2) (f:=[(2, 2), (47, 1), (947, 1)]) (.cons p2 (.cons p47 (.cons p947 .nil))) (by decide +kernel)
private theorem p2912329247 : Nat.Prime 2912329247 :=
  certified_prime (a:=5) (f:=[(2, 1), (8179, 1), (178037, 1)]) (.cons p2 (.cons p8179 (.cons p178037 .nil))) (by decide +kernel)
private theorem row13490 : Covered 13490 13491 :=
  one (certified_pair (j:=13490) (d:=93) p2912329061 p2912329247 (by decide +kernel))
private theorem p2861 : Nat.Prime 2861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p85831 : Nat.Prime 85831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2861, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2861 .nil)))) (by decide +kernel)
private theorem p2912760817 : Nat.Prime 2912760817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (101, 1), (85831, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p85831 .nil))))) (by decide +kernel)
private theorem p616849 : Nat.Prime 616849 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (71, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p181 .nil)))) (by decide +kernel)
private theorem p2912760979 : Nat.Prime 2912760979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (787, 1), (616849, 1)]) (.cons p2 (.cons p3 (.cons p787 (.cons p616849 .nil)))) (by decide +kernel)
private theorem row13491 : Covered 13491 13492 :=
  one (certified_pair (j:=13491) (d:=81) p2912760817 p2912760979 (by decide +kernel))
private theorem p881 : Nat.Prime 881 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p5969657 : Nat.Prime 5969657 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (11, 2), (881, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p881 .nil)))) (by decide +kernel)
private theorem p2913192617 : Nat.Prime 2913192617 :=
  certified_prime (a:=5) (f:=[(2, 3), (61, 1), (5969657, 1)]) (.cons p2 (.cons p61 (.cons p5969657 .nil))) (by decide +kernel)
private theorem p41617039 : Nat.Prime 41617039 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (137, 1), (197, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p197 (.cons p257 .nil))))) (by decide +kernel)
private theorem p2913192731 : Nat.Prime 2913192731 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (41617039, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41617039 .nil)))) (by decide +kernel)
private theorem row13492 : Covered 13492 13493 :=
  one (certified_pair (j:=13492) (d:=57) p2913192617 p2913192731 (by decide +kernel))
private theorem p811 : Nat.Prime 811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p1663 : Nat.Prime 1663 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p6653 : Nat.Prime 6653 :=
  certified_prime (a:=2) (f:=[(2, 2), (1663, 1)]) (.cons p2 (.cons p1663 .nil)) (by decide +kernel)
private theorem p359263 : Nat.Prime 359263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (6653, 1)]) (.cons p2 (.cons p3 (.cons p6653 .nil))) (by decide +kernel)
private theorem p2913622931 : Nat.Prime 2913622931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (811, 1), (359263, 1)]) (.cons p2 (.cons p5 (.cons p811 (.cons p359263 .nil)))) (by decide +kernel)
private theorem p182101627 : Nat.Prime 182101627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (31, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p31 (.cons p2027 .nil)))))) (by decide +kernel)
private theorem p2913626033 : Nat.Prime 2913626033 :=
  certified_prime (a:=3) (f:=[(2, 4), (182101627, 1)]) (.cons p2 (.cons p182101627 .nil)) (by decide +kernel)
private theorem row13493 : Covered 13493 13494 :=
  one (certified_pair (j:=13493) (d:=1551) p2913622931 p2913626033 (by decide +kernel))
private theorem p19427041 : Nat.Prime 19427041 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 4), (5, 1), (1499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1499 .nil)))) (by decide +kernel)
private theorem p2914056151 : Nat.Prime 2914056151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (19427041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19427041 .nil)))) (by decide +kernel)
private theorem p69761 : Nat.Prime 69761 :=
  certified_prime (a:=3) (f:=[(2, 7), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p2914056493 : Nat.Prime 2914056493 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (59, 2), (69761, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p69761 .nil)))) (by decide +kernel)
private theorem row13494 : Covered 13494 13495 :=
  one (certified_pair (j:=13494) (d:=171) p2914056151 p2914056493 (by decide +kernel))
private theorem p16253 : Nat.Prime 16253 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (239, 1)]) (.cons p2 (.cons p17 (.cons p239 .nil))) (by decide +kernel)
private theorem p145724399 : Nat.Prime 145724399 :=
  certified_prime (a:=7) (f:=[(2, 1), (4483, 1), (16253, 1)]) (.cons p2 (.cons p4483 (.cons p16253 .nil))) (by decide +kernel)
private theorem p2914487981 : Nat.Prime 2914487981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (145724399, 1)]) (.cons p2 (.cons p5 (.cons p145724399 .nil))) (by decide +kernel)
private theorem p8999 : Nat.Prime 8999 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p10636819 : Nat.Prime 10636819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (197, 1), (8999, 1)]) (.cons p2 (.cons p3 (.cons p197 (.cons p8999 .nil)))) (by decide +kernel)
private theorem p2914488407 : Nat.Prime 2914488407 :=
  certified_prime (a:=5) (f:=[(2, 1), (137, 1), (10636819, 1)]) (.cons p2 (.cons p137 (.cons p10636819 .nil))) (by decide +kernel)
private theorem row13495 : Covered 13495 13496 :=
  one (certified_pair (j:=13495) (d:=213) p2914487981 p2914488407 (by decide +kernel))
private theorem p2777 : Nat.Prime 2777 :=
  certified_prime (a:=3) (f:=[(2, 3), (347, 1)]) (.cons p2 (.cons p347 .nil)) (by decide +kernel)
private theorem p933073 : Nat.Prime 933073 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (2777, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2777 .nil)))) (by decide +kernel)
private theorem p2914920053 : Nat.Prime 2914920053 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (71, 1), (933073, 1)]) (.cons p2 (.cons p11 (.cons p71 (.cons p933073 .nil)))) (by decide +kernel)
private theorem p246151 : Nat.Prime 246151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p547 .nil)))) (by decide +kernel)
private theorem p2914920143 : Nat.Prime 2914920143 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (191, 1), (246151, 1)]) (.cons p2 (.cons p31 (.cons p191 (.cons p246151 .nil)))) (by decide +kernel)
private theorem row13496 : Covered 13496 13497 :=
  one (certified_pair (j:=13496) (d:=45) p2914920053 p2914920143 (by decide +kernel))
private theorem p7193 : Nat.Prime 7193 :=
  certified_prime (a:=3) (f:=[(2, 3), (29, 1), (31, 1)]) (.cons p2 (.cons p29 (.cons p31 .nil))) (by decide +kernel)
private theorem p100703 : Nat.Prime 100703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (7193, 1)]) (.cons p2 (.cons p7 (.cons p7193 .nil))) (by decide +kernel)
private theorem p2915351851 : Nat.Prime 2915351851 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 2), (193, 1), (100703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 (.cons p100703 .nil))))) (by decide +kernel)
private theorem p275449 : Nat.Prime 275449 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (23, 1), (499, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p499 .nil)))) (by decide +kernel)
private theorem p2915352217 : Nat.Prime 2915352217 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (7, 2), (275449, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p275449 .nil)))) (by decide +kernel)
private theorem row13497 : Covered 13497 13498 :=
  one (certified_pair (j:=13497) (d:=183) p2915351851 p2915352217 (by decide +kernel))
private theorem p1609 : Nat.Prime 1609 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p93323 : Nat.Prime 93323 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1609, 1)]) (.cons p2 (.cons p29 (.cons p1609 .nil))) (by decide +kernel)
private theorem p2915783813 : Nat.Prime 2915783813 :=
  certified_prime (a:=2) (f:=[(2, 2), (73, 1), (107, 1), (93323, 1)]) (.cons p2 (.cons p73 (.cons p107 (.cons p93323 .nil)))) (by decide +kernel)
private theorem p29033 : Nat.Prime 29033 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (191, 1)]) (.cons p2 (.cons p19 (.cons p191 .nil))) (by decide +kernel)
private theorem p2915784191 : Nat.Prime 2915784191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 2), (83, 1), (29033, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p83 (.cons p29033 .nil))))) (by decide +kernel)
private theorem row13498 : Covered 13498 13499 :=
  one (certified_pair (j:=13498) (d:=189) p2915783813 p2915784191 (by decide +kernel))
private theorem p8563 : Nat.Prime 8563 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1427, 1)]) (.cons p2 (.cons p3 (.cons p1427 .nil))) (by decide +kernel)
private theorem p6781897 : Nat.Prime 6781897 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (11, 1), (8563, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p8563 .nil)))) (by decide +kernel)
private theorem p2916215711 : Nat.Prime 2916215711 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (43, 1), (6781897, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p6781897 .nil)))) (by decide +kernel)
private theorem p3488297 : Nat.Prime 3488297 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (167, 1), (373, 1)]) (.cons p2 (.cons p7 (.cons p167 (.cons p373 .nil)))) (by decide +kernel)
private theorem p2916216293 : Nat.Prime 2916216293 :=
  certified_prime (a:=5) (f:=[(2, 2), (11, 1), (19, 1), (3488297, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p3488297 .nil)))) (by decide +kernel)
private theorem row13499 : Covered 13499 13500 :=
  one (certified_pair (j:=13499) (d:=291) p2916215711 p2916216293 (by decide +kernel))
private theorem p1061 : Nat.Prime 1061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p53 .nil))) (by decide +kernel)
private theorem p2113513 : Nat.Prime 2113513 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (83, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p2916647941 : Nat.Prime 2916647941 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (23, 1), (2113513, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p2113513 .nil))))) (by decide +kernel)
private theorem p196169 : Nat.Prime 196169 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p113 .nil)))) (by decide +kernel)
private theorem p392339 : Nat.Prime 392339 :=
  certified_prime (a:=2) (f:=[(2, 1), (196169, 1)]) (.cons p2 (.cons p196169 .nil)) (by decide +kernel)
private theorem p2916648127 : Nat.Prime 2916648127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (59, 1), (392339, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p392339 .nil))))) (by decide +kernel)
private theorem row13500 : Covered 13500 13501 :=
  one (certified_pair (j:=13500) (d:=93) p2916647941 p2916648127 (by decide +kernel))
private theorem p195253 : Nat.Prime 195253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (53, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p307 .nil)))) (by decide +kernel)
private theorem p17572771 : Nat.Prime 17572771 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (195253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p195253 .nil)))) (by decide +kernel)
private theorem p2917079987 : Nat.Prime 2917079987 :=
  certified_prime (a:=2) (f:=[(2, 1), (83, 1), (17572771, 1)]) (.cons p2 (.cons p83 (.cons p17572771 .nil))) (by decide +kernel)
private theorem p26045359 : Nat.Prime 26045359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (43, 1), (157, 1), (643, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p157 (.cons p643 .nil))))) (by decide +kernel)
private theorem p2917080209 : Nat.Prime 2917080209 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (26045359, 1)]) (.cons p2 (.cons p7 (.cons p26045359 .nil))) (by decide +kernel)
private theorem row13501 : Covered 13501 13502 :=
  one (certified_pair (j:=13501) (d:=111) p2917079987 p2917080209 (by decide +kernel))
private theorem p2503 : Nat.Prime 2503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p2917511819 : Nat.Prime 2917511819 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (127, 1), (353, 1), (2503, 1)]) (.cons p2 (.cons p13 (.cons p127 (.cons p353 (.cons p2503 .nil))))) (by decide +kernel)
private theorem p2377 : Nat.Prime 2377 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p1635377 : Nat.Prime 1635377 :=
  certified_prime (a:=3) (f:=[(2, 4), (43, 1), (2377, 1)]) (.cons p2 (.cons p43 (.cons p2377 .nil))) (by decide +kernel)
private theorem p2917512569 : Nat.Prime 2917512569 :=
  certified_prime (a:=3) (f:=[(2, 3), (223, 1), (1635377, 1)]) (.cons p2 (.cons p223 (.cons p1635377 .nil))) (by decide +kernel)
private theorem row13502 : Covered 13502 13503 :=
  one (certified_pair (j:=13502) (d:=375) p2917511819 p2917512569 (by decide +kernel))
private theorem p578957 : Nat.Prime 578957 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p29 (.cons p31 .nil))))) (by decide +kernel)
private theorem p97264777 : Nat.Prime 97264777 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (578957, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p578957 .nil)))) (by decide +kernel)
private theorem p2917943311 : Nat.Prime 2917943311 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (97264777, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97264777 .nil)))) (by decide +kernel)
private theorem p2069 : Nat.Prime 2069 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p47 .nil))) (by decide +kernel)
private theorem p4139 : Nat.Prime 4139 :=
  certified_prime (a:=2) (f:=[(2, 1), (2069, 1)]) (.cons p2 (.cons p2069 .nil)) (by decide +kernel)
private theorem p9791 : Nat.Prime 9791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p89 .nil)))) (by decide +kernel)
private theorem p19583 : Nat.Prime 19583 :=
  certified_prime (a:=5) (f:=[(2, 1), (9791, 1)]) (.cons p2 (.cons p9791 .nil)) (by decide +kernel)
private theorem p2917945333 : Nat.Prime 2917945333 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (4139, 1), (19583, 1)]) (.cons p2 (.cons p3 (.cons p4139 (.cons p19583 .nil)))) (by decide +kernel)
private theorem row13503 : Covered 13503 13504 :=
  one (certified_pair (j:=13503) (d:=1011) p2917943311 p2917945333 (by decide +kernel))
private theorem p587 : Nat.Prime 587 :=
  certified_prime (a:=2) (f:=[(2, 1), (293, 1)]) (.cons p2 (.cons p293 .nil)) (by decide +kernel)
private theorem p2918376161 : Nat.Prime 2918376161 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (7, 1), (23, 1), (193, 1), (587, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 (.cons p193 (.cons p587 .nil)))))) (by decide +kernel)
private theorem p2311 : Nat.Prime 2311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p64709 : Nat.Prime 64709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (2311, 1)]) (.cons p2 (.cons p7 (.cons p2311 .nil))) (by decide +kernel)
private theorem p3235451 : Nat.Prime 3235451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (64709, 1)]) (.cons p2 (.cons p5 (.cons p64709 .nil))) (by decide +kernel)
private theorem p2918376803 : Nat.Prime 2918376803 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (41, 1), (3235451, 1)]) (.cons p2 (.cons p11 (.cons p41 (.cons p3235451 .nil)))) (by decide +kernel)
private theorem row13504 : Covered 13504 13505 :=
  one (certified_pair (j:=13504) (d:=321) p2918376161 p2918376803 (by decide +kernel))
private theorem p4219 : Nat.Prime 4219 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p37 .nil)))) (by decide +kernel)
private theorem p1468213 : Nat.Prime 1468213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (4219, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p4219 .nil)))) (by decide +kernel)
private theorem p208486247 : Nat.Prime 208486247 :=
  certified_prime (a:=7) (f:=[(2, 1), (71, 1), (1468213, 1)]) (.cons p2 (.cons p71 (.cons p1468213 .nil))) (by decide +kernel)
private theorem p2918807459 : Nat.Prime 2918807459 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (208486247, 1)]) (.cons p2 (.cons p7 (.cons p208486247 .nil))) (by decide +kernel)
private theorem p807193 : Nat.Prime 807193 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p101 .nil)))) (by decide +kernel)
private theorem p2918809889 : Nat.Prime 2918809889 :=
  certified_prime (a:=3) (f:=[(2, 5), (113, 1), (807193, 1)]) (.cons p2 (.cons p113 (.cons p807193 .nil))) (by decide +kernel)
private theorem row13505 : Covered 13505 13506 :=
  one (certified_pair (j:=13505) (d:=1215) p2918807459 p2918809889 (by decide +kernel))
private theorem p94309 : Nat.Prime 94309 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (29, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p271 .nil)))) (by decide +kernel)
private theorem p2919240787 : Nat.Prime 2919240787 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (67, 1), (94309, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p67 (.cons p94309 .nil)))))) (by decide +kernel)
private theorem p3187 : Nat.Prime 3187 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p6361 : Nat.Prime 6361 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p53 .nil)))) (by decide +kernel)
private theorem p2919241009 : Nat.Prime 2919241009 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (3187, 1), (6361, 1)]) (.cons p2 (.cons p3 (.cons p3187 (.cons p6361 .nil)))) (by decide +kernel)
private theorem row13506 : Covered 13506 13507 :=
  one (certified_pair (j:=13506) (d:=111) p2919240787 p2919241009 (by decide +kernel))
private theorem p7877 : Nat.Prime 7877 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (179, 1)]) (.cons p2 (.cons p11 (.cons p179 .nil))) (by decide +kernel)
private theorem p2919673067 : Nat.Prime 2919673067 :=
  certified_prime (a:=2) (f:=[(2, 1), (241, 1), (769, 1), (7877, 1)]) (.cons p2 (.cons p241 (.cons p769 (.cons p7877 .nil)))) (by decide +kernel)
private theorem p331781 : Nat.Prime 331781 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (53, 1), (313, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p313 .nil)))) (by decide +kernel)
private theorem p6635621 : Nat.Prime 6635621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (331781, 1)]) (.cons p2 (.cons p5 (.cons p331781 .nil))) (by decide +kernel)
private theorem p2919673241 : Nat.Prime 2919673241 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 1), (11, 1), (6635621, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p6635621 .nil)))) (by decide +kernel)
private theorem row13507 : Covered 13507 13508 :=
  one (certified_pair (j:=13507) (d:=87) p2919673067 p2919673241 (by decide +kernel))
private theorem p2521 : Nat.Prime 2521 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 2), (5, 1), (7, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 .nil)))) (by decide +kernel)
private theorem p730026139 : Nat.Prime 730026139 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 2), (167, 1), (2521, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p167 (.cons p2521 .nil))))) (by decide +kernel)
private theorem p2920104557 : Nat.Prime 2920104557 :=
  certified_prime (a:=2) (f:=[(2, 2), (730026139, 1)]) (.cons p2 (.cons p730026139 .nil)) (by decide +kernel)
private theorem p9187 : Nat.Prime 9187 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p1531 .nil))) (by decide +kernel)
private theorem p1460053163 : Nat.Prime 1460053163 :=
  certified_prime (a:=2) (f:=[(2, 1), (229, 1), (347, 1), (9187, 1)]) (.cons p2 (.cons p229 (.cons p347 (.cons p9187 .nil)))) (by decide +kernel)
private theorem p2920106327 : Nat.Prime 2920106327 :=
  certified_prime (a:=5) (f:=[(2, 1), (1460053163, 1)]) (.cons p2 (.cons p1460053163 .nil)) (by decide +kernel)
private theorem row13508 : Covered 13508 13509 :=
  one (certified_pair (j:=13508) (d:=885) p2920104557 p2920106327 (by decide +kernel))
private theorem p2251 : Nat.Prime 2251 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p12168907 : Nat.Prime 12168907 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (53, 1), (2251, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p53 (.cons p2251 .nil))))) (by decide +kernel)
private theorem p2920537681 : Nat.Prime 2920537681 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (12168907, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12168907 .nil)))) (by decide +kernel)
private theorem p727 : Nat.Prime 727 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p2920537843 : Nat.Prime 2920537843 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (131, 1), (269, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p131 (.cons p269 (.cons p727 .nil)))))) (by decide +kernel)
private theorem row13509 : Covered 13509 13510 :=
  one (certified_pair (j:=13509) (d:=81) p2920537681 p2920537843 (by decide +kernel))
private theorem p2119717 : Nat.Prime 2119717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (19, 1), (1033, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1033 .nil)))) (by decide +kernel)
private theorem p2920970027 : Nat.Prime 2920970027 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (53, 1), (2119717, 1)]) (.cons p2 (.cons p13 (.cons p53 (.cons p2119717 .nil)))) (by decide +kernel)
private theorem p22469 : Nat.Prime 22469 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (137, 1)]) (.cons p2 (.cons p41 (.cons p137 .nil))) (by decide +kernel)
private theorem p14604851 : Nat.Prime 14604851 :=
  certified_prime (a:=10) (f:=[(2, 1), (5, 2), (13, 1), (22469, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p22469 .nil)))) (by decide +kernel)
private theorem p2920970201 : Nat.Prime 2920970201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (14604851, 1)]) (.cons p2 (.cons p5 (.cons p14604851 .nil))) (by decide +kernel)
private theorem row13510 : Covered 13510 13511 :=
  one (certified_pair (j:=13510) (d:=87) p2920970027 p2920970201 (by decide +kernel))
private theorem p2921402177 : Nat.Prime 2921402177 :=
  certified_prime (a:=3) (f:=[(2, 6), (7, 1), (11, 1), (307, 1), (1931, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p307 (.cons p1931 .nil))))) (by decide +kernel)
private theorem p6131 : Nat.Prime 6131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (613, 1)]) (.cons p2 (.cons p5 (.cons p613 .nil))) (by decide +kernel)
private theorem p36787 : Nat.Prime 36787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (6131, 1)]) (.cons p2 (.cons p3 (.cons p6131 .nil))) (by decide +kernel)
private theorem p2921402819 : Nat.Prime 2921402819 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (673, 1), (36787, 1)]) (.cons p2 (.cons p59 (.cons p673 (.cons p36787 .nil)))) (by decide +kernel)
private theorem row13511 : Covered 13511 13512 :=
  one (certified_pair (j:=13511) (d:=321) p2921402177 p2921402819 (by decide +kernel))
private theorem p486972401 : Nat.Prime 486972401 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (89, 1), (13679, 1)]) (.cons p2 (.cons p5 (.cons p89 (.cons p13679 .nil)))) (by decide +kernel)
private theorem p2921834407 : Nat.Prime 2921834407 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (486972401, 1)]) (.cons p2 (.cons p3 (.cons p486972401 .nil))) (by decide +kernel)
private theorem p193243 : Nat.Prime 193243 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (43, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p107 .nil))))) (by decide +kernel)
private theorem p2318917 : Nat.Prime 2318917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (193243, 1)]) (.cons p2 (.cons p3 (.cons p193243 .nil))) (by decide +kernel)
private theorem p2921835421 : Nat.Prime 2921835421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (2318917, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p2318917 .nil))))) (by decide +kernel)
private theorem row13512 : Covered 13512 13513 :=
  one (certified_pair (j:=13512) (d:=507) p2921834407 p2921835421 (by decide +kernel))
private theorem p6793 : Nat.Prime 6793 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p132830323 : Nat.Prime 132830323 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3259, 1), (6793, 1)]) (.cons p2 (.cons p3 (.cons p3259 (.cons p6793 .nil)))) (by decide +kernel)
private theorem p2922267107 : Nat.Prime 2922267107 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (132830323, 1)]) (.cons p2 (.cons p11 (.cons p132830323 .nil))) (by decide +kernel)
private theorem p53093 : Nat.Prime 53093 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1021, 1)]) (.cons p2 (.cons p13 (.cons p1021 .nil))) (by decide +kernel)
private theorem p106187 : Nat.Prime 106187 :=
  certified_prime (a:=2) (f:=[(2, 1), (53093, 1)]) (.cons p2 (.cons p53093 .nil)) (by decide +kernel)
private theorem p2123741 : Nat.Prime 2123741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (106187, 1)]) (.cons p2 (.cons p5 (.cons p106187 .nil))) (by decide +kernel)
private theorem p2922267617 : Nat.Prime 2922267617 :=
  certified_prime (a:=3) (f:=[(2, 5), (43, 1), (2123741, 1)]) (.cons p2 (.cons p43 (.cons p2123741 .nil))) (by decide +kernel)
private theorem row13513 : Covered 13513 13514 :=
  one (certified_pair (j:=13513) (d:=255) p2922267107 p2922267617 (by decide +kernel))
private theorem p1223 : Nat.Prime 1223 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p47 .nil))) (by decide +kernel)
private theorem p68489 : Nat.Prime 68489 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (1223, 1)]) (.cons p2 (.cons p7 (.cons p1223 .nil))) (by decide +kernel)
private theorem p2922699587 : Nat.Prime 2922699587 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (1123, 1), (68489, 1)]) (.cons p2 (.cons p19 (.cons p1123 (.cons p68489 .nil)))) (by decide +kernel)
private theorem p2837 : Nat.Prime 2837 :=
  certified_prime (a:=2) (f:=[(2, 2), (709, 1)]) (.cons p2 (.cons p709 .nil)) (by decide +kernel)
private theorem p16097 : Nat.Prime 16097 :=
  certified_prime (a:=3) (f:=[(2, 5), (503, 1)]) (.cons p2 (.cons p503 .nil)) (by decide +kernel)
private theorem p2922700097 : Nat.Prime 2922700097 :=
  certified_prime (a:=3) (f:=[(2, 6), (2837, 1), (16097, 1)]) (.cons p2 (.cons p2837 (.cons p16097 .nil))) (by decide +kernel)
private theorem row13514 : Covered 13514 13515 :=
  one (certified_pair (j:=13514) (d:=255) p2922699587 p2922700097 (by decide +kernel))
private theorem p842887 : Nat.Prime 842887 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (11, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2923132117 : Nat.Prime 2923132117 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 2), (842887, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p842887 .nil)))) (by decide +kernel)
private theorem p13687 : Nat.Prime 13687 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (2281, 1)]) (.cons p2 (.cons p3 (.cons p2281 .nil))) (by decide +kernel)
private theorem p2923132591 : Nat.Prime 2923132591 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (7, 1), (113, 1), (13687, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p113 (.cons p13687 .nil)))))) (by decide +kernel)
private theorem row13515 : Covered 13515 13516 :=
  one (certified_pair (j:=13515) (d:=237) p2923132117 p2923132591 (by decide +kernel))
private theorem p317227 : Nat.Prime 317227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 2), (13, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p83 .nil))))) (by decide +kernel)
private theorem p11420173 : Nat.Prime 11420173 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (317227, 1)]) (.cons p2 (.cons p3 (.cons p317227 .nil))) (by decide +kernel)
private theorem p2923564289 : Nat.Prime 2923564289 :=
  certified_prime (a:=3) (f:=[(2, 8), (11420173, 1)]) (.cons p2 (.cons p11420173 .nil)) (by decide +kernel)
private theorem p45680711 : Nat.Prime 45680711 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (47, 1), (83, 1), (1171, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p83 (.cons p1171 .nil))))) (by decide +kernel)
private theorem p1461782753 : Nat.Prime 1461782753 :=
  certified_prime (a:=3) (f:=[(2, 5), (45680711, 1)]) (.cons p2 (.cons p45680711 .nil)) (by decide +kernel)
private theorem p2923565507 : Nat.Prime 2923565507 :=
  certified_prime (a:=2) (f:=[(2, 1), (1461782753, 1)]) (.cons p2 (.cons p1461782753 .nil)) (by decide +kernel)
private theorem row13516 : Covered 13516 13517 :=
  one (certified_pair (j:=13516) (d:=609) p2923564289 p2923565507 (by decide +kernel))
private theorem p71317 : Nat.Prime 71317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p283 .nil)))) (by decide +kernel)
private theorem p7131701 : Nat.Prime 7131701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (71317, 1)]) (.cons p2 (.cons p5 (.cons p71317 .nil))) (by decide +kernel)
private theorem p2923997411 : Nat.Prime 2923997411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (41, 1), (7131701, 1)]) (.cons p2 (.cons p5 (.cons p41 (.cons p7131701 .nil)))) (by decide +kernel)
private theorem p659 : Nat.Prime 659 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p7 (.cons p47 .nil))) (by decide +kernel)
private theorem p147617 : Nat.Prime 147617 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (659, 1)]) (.cons p2 (.cons p7 (.cons p659 .nil))) (by decide +kernel)
private theorem p2923997537 : Nat.Prime 2923997537 :=
  certified_prime (a:=3) (f:=[(2, 5), (619, 1), (147617, 1)]) (.cons p2 (.cons p619 (.cons p147617 .nil))) (by decide +kernel)
private theorem row13517 : Covered 13517 13518 :=
  one (certified_pair (j:=13517) (d:=63) p2923997411 p2923997537 (by decide +kernel))
private theorem p1579 : Nat.Prime 1579 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p263 .nil))) (by decide +kernel)
private theorem p15791 : Nat.Prime 15791 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (1579, 1)]) (.cons p2 (.cons p5 (.cons p1579 .nil))) (by decide +kernel)
private theorem p2924430037 : Nat.Prime 2924430037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (23, 1), (61, 1), (15791, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p23 (.cons p61 (.cons p15791 .nil)))))) (by decide +kernel)
private theorem p8123417 : Nat.Prime 8123417 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 2), (17, 1), (23, 1), (53, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p23 (.cons p53 .nil))))) (by decide +kernel)
private theorem p487405021 : Nat.Prime 487405021 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (8123417, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8123417 .nil)))) (by decide +kernel)
private theorem p2924430127 : Nat.Prime 2924430127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (487405021, 1)]) (.cons p2 (.cons p3 (.cons p487405021 .nil))) (by decide +kernel)
private theorem row13518 : Covered 13518 13519 :=
  one (certified_pair (j:=13518) (d:=45) p2924430037 p2924430127 (by decide +kernel))
private theorem p907 : Nat.Prime 907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p151 .nil))) (by decide +kernel)
private theorem p838069 : Nat.Prime 838069 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 1), (7, 1), (11, 1), (907, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p907 .nil))))) (by decide +kernel)
private theorem p2924860811 : Nat.Prime 2924860811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1), (838069, 1)]) (.cons p2 (.cons p5 (.cons p349 (.cons p838069 .nil)))) (by decide +kernel)
private theorem p1709 : Nat.Prime 1709 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p61 .nil))) (by decide +kernel)
private theorem p2924864633 : Nat.Prime 2924864633 :=
  certified_prime (a:=3) (f:=[(2, 3), (31, 1), (67, 1), (103, 1), (1709, 1)]) (.cons p2 (.cons p31 (.cons p67 (.cons p103 (.cons p1709 .nil))))) (by decide +kernel)
private theorem row13519 : Covered 13519 13520 :=
  one (certified_pair (j:=13519) (d:=1911) p2924860811 p2924864633 (by decide +kernel))
private theorem p13523 : Nat.Prime 13523 :=
  certified_prime (a:=2) (f:=[(2, 1), (6761, 1)]) (.cons p2 (.cons p6761 .nil)) (by decide +kernel)
private theorem p2925295361 : Nat.Prime 2925295361 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (13, 2), (13523, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p13523 .nil)))) (by decide +kernel)
private theorem p13463 : Nat.Prime 13463 :=
  certified_prime (a:=5) (f:=[(2, 1), (53, 1), (127, 1)]) (.cons p2 (.cons p53 (.cons p127 .nil))) (by decide +kernel)
private theorem p26927 : Nat.Prime 26927 :=
  certified_prime (a:=5) (f:=[(2, 1), (13463, 1)]) (.cons p2 (.cons p13463 .nil)) (by decide +kernel)
private theorem p54319 : Nat.Prime 54319 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (823, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p823 .nil)))) (by decide +kernel)
private theorem p2925295427 : Nat.Prime 2925295427 :=
  certified_prime (a:=2) (f:=[(2, 1), (26927, 1), (54319, 1)]) (.cons p2 (.cons p26927 (.cons p54319 .nil))) (by decide +kernel)
private theorem row13520 : Covered 13520 13521 :=
  one (certified_pair (j:=13520) (d:=33) p2925295361 p2925295427 (by decide +kernel))
private theorem p683 : Nat.Prime 683 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p1495771 : Nat.Prime 1495771 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (73, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 (.cons p683 .nil))))) (by decide +kernel)
private theorem p2925728077 : Nat.Prime 2925728077 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (163, 1), (1495771, 1)]) (.cons p2 (.cons p3 (.cons p163 (.cons p1495771 .nil)))) (by decide +kernel)
private theorem p26267 : Nat.Prime 26267 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (571, 1)]) (.cons p2 (.cons p23 (.cons p571 .nil))) (by decide +kernel)
private theorem p682943 : Nat.Prime 682943 :=
  certified_prime (a:=7) (f:=[(2, 1), (13, 1), (26267, 1)]) (.cons p2 (.cons p13 (.cons p26267 .nil))) (by decide +kernel)
private theorem p9561203 : Nat.Prime 9561203 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (682943, 1)]) (.cons p2 (.cons p7 (.cons p682943 .nil))) (by decide +kernel)
private theorem p2925728119 : Nat.Prime 2925728119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (9561203, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p9561203 .nil)))) (by decide +kernel)
private theorem row13521 : Covered 13521 13522 :=
  one (certified_pair (j:=13521) (d:=21) p2925728077 p2925728119 (by decide +kernel))
private theorem p541 : Nat.Prime 541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p9739 : Nat.Prime 9739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (541, 1)]) (.cons p2 (.cons p3 (.cons p541 .nil))) (by decide +kernel)
private theorem p175303 : Nat.Prime 175303 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (9739, 1)]) (.cons p2 (.cons p3 (.cons p9739 .nil))) (by decide +kernel)
private theorem p1051819 : Nat.Prime 1051819 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (175303, 1)]) (.cons p2 (.cons p3 (.cons p175303 .nil))) (by decide +kernel)
private theorem p2926160459 : Nat.Prime 2926160459 :=
  certified_prime (a:=6) (f:=[(2, 1), (13, 1), (107, 1), (1051819, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p1051819 .nil)))) (by decide +kernel)
private theorem p4357 : Nat.Prime 4357 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 2)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p365770151 : Nat.Prime 365770151 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (23, 1), (73, 1), (4357, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p73 (.cons p4357 .nil))))) (by decide +kernel)
private theorem p2926161209 : Nat.Prime 2926161209 :=
  certified_prime (a:=3) (f:=[(2, 3), (365770151, 1)]) (.cons p2 (.cons p365770151 .nil)) (by decide +kernel)
private theorem row13522 : Covered 13522 13523 :=
  one (certified_pair (j:=13522) (d:=375) p2926160459 p2926161209 (by decide +kernel))
private theorem p69847 : Nat.Prime 69847 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (7, 1), (1663, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1663 .nil)))) (by decide +kernel)
private theorem p698471 : Nat.Prime 698471 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (69847, 1)]) (.cons p2 (.cons p5 (.cons p69847 .nil))) (by decide +kernel)
private theorem p2926593491 : Nat.Prime 2926593491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (419, 1), (698471, 1)]) (.cons p2 (.cons p5 (.cons p419 (.cons p698471 .nil)))) (by decide +kernel)
private theorem p739 : Nat.Prime 739 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (41, 1)]) (.cons p2 (.cons p3 (.cons p41 .nil))) (by decide +kernel)
private theorem p2926593713 : Nat.Prime 2926593713 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (19, 1), (739, 1), (1861, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p739 (.cons p1861 .nil))))) (by decide +kernel)
private theorem row13523 : Covered 13523 13524 :=
  one (certified_pair (j:=13523) (d:=111) p2926593491 p2926593713 (by decide +kernel))
private theorem p7757 : Nat.Prime 7757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (277, 1)]) (.cons p2 (.cons p7 (.cons p277 .nil))) (by decide +kernel)
private theorem p2927026381 : Nat.Prime 2927026381 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (19, 1), (331, 1), (7757, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p331 (.cons p7757 .nil)))))) (by decide +kernel)
private theorem p54204193 : Nat.Prime 54204193 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (7, 2), (23, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p167 .nil))))) (by decide +kernel)
private theorem p2927026423 : Nat.Prime 2927026423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (54204193, 1)]) (.cons p2 (.cons p3 (.cons p54204193 .nil))) (by decide +kernel)
private theorem row13524 : Covered 13524 13525 :=
  one (certified_pair (j:=13524) (d:=21) p2927026381 p2927026423 (by decide +kernel))
private theorem p27551 : Nat.Prime 27551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (19, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p2927459057 : Nat.Prime 2927459057 :=
  certified_prime (a:=3) (f:=[(2, 4), (29, 1), (229, 1), (27551, 1)]) (.cons p2 (.cons p29 (.cons p229 (.cons p27551 .nil)))) (by decide +kernel)
private theorem p24767 : Nat.Prime 24767 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p61 .nil)))) (by decide +kernel)
private theorem p292745941 : Nat.Prime 292745941 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (197, 1), (24767, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p197 (.cons p24767 .nil))))) (by decide +kernel)
private theorem p2927459411 : Nat.Prime 2927459411 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (292745941, 1)]) (.cons p2 (.cons p5 (.cons p292745941 .nil))) (by decide +kernel)
private theorem row13525 : Covered 13525 13526 :=
  one (certified_pair (j:=13525) (d:=177) p2927459057 p2927459411 (by decide +kernel))
private theorem p1367 : Nat.Prime 1367 :=
  certified_prime (a:=5) (f:=[(2, 1), (683, 1)]) (.cons p2 (.cons p683 .nil)) (by decide +kernel)
private theorem p158573 : Nat.Prime 158573 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (1367, 1)]) (.cons p2 (.cons p29 (.cons p1367 .nil))) (by decide +kernel)
private theorem p2927891873 : Nat.Prime 2927891873 :=
  certified_prime (a:=3) (f:=[(2, 5), (577, 1), (158573, 1)]) (.cons p2 (.cons p577 (.cons p158573 .nil))) (by decide +kernel)
private theorem p3457 : Nat.Prime 3457 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 3)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p5801 : Nat.Prime 5801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p29 .nil))) (by decide +kernel)
private theorem p2927892323 : Nat.Prime 2927892323 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (3457, 1), (5801, 1)]) (.cons p2 (.cons p73 (.cons p3457 (.cons p5801 .nil)))) (by decide +kernel)
private theorem row13526 : Covered 13526 13527 :=
  one (certified_pair (j:=13526) (d:=225) p2927891873 p2927892323 (by decide +kernel))
private theorem p7177267 : Nat.Prime 7177267 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (373, 1), (1069, 1)]) (.cons p2 (.cons p3 (.cons p373 (.cons p1069 .nil)))) (by decide +kernel)
private theorem p2928324937 : Nat.Prime 2928324937 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (17, 1), (7177267, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7177267 .nil)))) (by decide +kernel)
private theorem p4007 : Nat.Prime 4007 :=
  certified_prime (a:=5) (f:=[(2, 1), (2003, 1)]) (.cons p2 (.cons p2003 .nil)) (by decide +kernel)
private theorem p464813 : Nat.Prime 464813 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (4007, 1)]) (.cons p2 (.cons p29 (.cons p4007 .nil))) (by decide +kernel)
private theorem p929627 : Nat.Prime 929627 :=
  certified_prime (a:=2) (f:=[(2, 1), (464813, 1)]) (.cons p2 (.cons p464813 .nil)) (by decide +kernel)
private theorem p2928325051 : Nat.Prime 2928325051 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 2), (7, 1), (929627, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p929627 .nil))))) (by decide +kernel)
private theorem row13527 : Covered 13527 13528 :=
  one (certified_pair (j:=13527) (d:=57) p2928324937 p2928325051 (by decide +kernel))
private theorem p3011 : Nat.Prime 3011 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p2928757547 : Nat.Prime 2928757547 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (13, 1), (19, 1), (179, 1), (3011, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p19 (.cons p179 (.cons p3011 .nil)))))) (by decide +kernel)
private theorem p520021 : Nat.Prime 520021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 5), (5, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p107 .nil)))) (by decide +kernel)
private theorem p183047393 : Nat.Prime 183047393 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (520021, 1)]) (.cons p2 (.cons p11 (.cons p520021 .nil))) (by decide +kernel)
private theorem p366094787 : Nat.Prime 366094787 :=
  certified_prime (a:=2) (f:=[(2, 1), (183047393, 1)]) (.cons p2 (.cons p183047393 .nil)) (by decide +kernel)
private theorem p2928758297 : Nat.Prime 2928758297 :=
  certified_prime (a:=3) (f:=[(2, 3), (366094787, 1)]) (.cons p2 (.cons p366094787 .nil)) (by decide +kernel)
private theorem row13528 : Covered 13528 13529 :=
  one (certified_pair (j:=13528) (d:=375) p2928757547 p2928758297 (by decide +kernel))
private theorem p10243 : Nat.Prime 10243 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (569, 1)]) (.cons p2 (.cons p3 (.cons p569 .nil))) (by decide +kernel)
private theorem p2383 : Nat.Prime 2383 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (397, 1)]) (.cons p2 (.cons p3 (.cons p397 .nil))) (by decide +kernel)
private theorem p28597 : Nat.Prime 28597 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2383, 1)]) (.cons p2 (.cons p3 (.cons p2383 .nil))) (by decide +kernel)
private theorem p2929190711 : Nat.Prime 2929190711 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (10243, 1), (28597, 1)]) (.cons p2 (.cons p5 (.cons p10243 (.cons p28597 .nil)))) (by decide +kernel)
private theorem p20921 : Nat.Prime 20921 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (523, 1)]) (.cons p2 (.cons p5 (.cons p523 .nil))) (by decide +kernel)
private theorem p2929191053 : Nat.Prime 2929191053 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (71, 1), (20921, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p71 (.cons p20921 .nil))))) (by decide +kernel)
private theorem row13529 : Covered 13529 13530 :=
  one (certified_pair (j:=13529) (d:=171) p2929190711 p2929191053 (by decide +kernel))
private theorem p26041 : Nat.Prime 26041 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p31 .nil))))) (by decide +kernel)
private theorem p260411 : Nat.Prime 260411 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (26041, 1)]) (.cons p2 (.cons p5 (.cons p26041 .nil))) (by decide +kernel)
private theorem p2929623751 : Nat.Prime 2929623751 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 4), (260411, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p260411 .nil)))) (by decide +kernel)
private theorem p2609 : Nat.Prime 2609 :=
  certified_prime (a:=3) (f:=[(2, 4), (163, 1)]) (.cons p2 (.cons p163 .nil)) (by decide +kernel)
private theorem p318299 : Nat.Prime 318299 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (2609, 1)]) (.cons p2 (.cons p61 (.cons p2609 .nil))) (by decide +kernel)
private theorem p2929623997 : Nat.Prime 2929623997 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (13, 1), (59, 1), (318299, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p59 (.cons p318299 .nil))))) (by decide +kernel)
private theorem row13530 : Covered 13530 13531 :=
  one (certified_pair (j:=13530) (d:=123) p2929623751 p2929623997 (by decide +kernel))
private theorem p193301 : Nat.Prime 193301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (1933, 1)]) (.cons p2 (.cons p5 (.cons p1933 .nil))) (by decide +kernel)
private theorem p2930056559 : Nat.Prime 2930056559 :=
  certified_prime (a:=22) (f:=[(2, 1), (11, 1), (13, 1), (53, 1), (193301, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p53 (.cons p193301 .nil))))) (by decide +kernel)
private theorem p3631 : Nat.Prime 3631 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (11, 2)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p11867 : Nat.Prime 11867 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (349, 1)]) (.cons p2 (.cons p17 (.cons p349 .nil))) (by decide +kernel)
private theorem p2930057237 : Nat.Prime 2930057237 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (3631, 1), (11867, 1)]) (.cons p2 (.cons p17 (.cons p3631 (.cons p11867 .nil)))) (by decide +kernel)
private theorem row13531 : Covered 13531 13532 :=
  one (certified_pair (j:=13531) (d:=339) p2930056559 p2930057237 (by decide +kernel))
private theorem p2707 : Nat.Prime 2707 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p2930489921 : Nat.Prime 2930489921 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1), (199, 1), (2707, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p199 (.cons p2707 .nil))))) (by decide +kernel)
private theorem p932683 : Nat.Prime 932683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (359, 1), (433, 1)]) (.cons p2 (.cons p3 (.cons p359 (.cons p433 .nil)))) (by decide +kernel)
private theorem p2930489987 : Nat.Prime 2930489987 :=
  certified_prime (a:=2) (f:=[(2, 1), (1571, 1), (932683, 1)]) (.cons p2 (.cons p1571 (.cons p932683 .nil))) (by decide +kernel)
private theorem row13532 : Covered 13532 13533 :=
  one (certified_pair (j:=13532) (d:=33) p2930489921 p2930489987 (by decide +kernel))
private theorem p734567 : Nat.Prime 734567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (71, 1), (739, 1)]) (.cons p2 (.cons p7 (.cons p71 (.cons p739 .nil)))) (by decide +kernel)
private theorem p2930922331 : Nat.Prime 2930922331 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (19, 1), (734567, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p734567 .nil)))))) (by decide +kernel)
private theorem p129641 : Nat.Prime 129641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (463, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p463 .nil)))) (by decide +kernel)
private theorem p122121823 : Nat.Prime 122121823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (157, 1), (129641, 1)]) (.cons p2 (.cons p3 (.cons p157 (.cons p129641 .nil)))) (by decide +kernel)
private theorem p2930923753 : Nat.Prime 2930923753 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (122121823, 1)]) (.cons p2 (.cons p3 (.cons p122121823 .nil))) (by decide +kernel)
private theorem row13533 : Covered 13533 13534 :=
  one (certified_pair (j:=13533) (d:=711) p2930922331 p2930923753 (by decide +kernel))
private theorem p9241 : Nat.Prime 9241 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 .nil))))) (by decide +kernel)
private theorem p11329 : Nat.Prime 11329 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p59 .nil))) (by decide +kernel)
private theorem p2931356093 : Nat.Prime 2931356093 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (9241, 1), (11329, 1)]) (.cons p2 (.cons p7 (.cons p9241 (.cons p11329 .nil)))) (by decide +kernel)
private theorem p12517 : Nat.Prime 12517 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p2931356231 : Nat.Prime 2931356231 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (2129, 1), (12517, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2129 (.cons p12517 .nil))))) (by decide +kernel)
private theorem row13534 : Covered 13534 13535 :=
  one (certified_pair (j:=13534) (d:=69) p2931356093 p2931356231 (by decide +kernel))
private theorem p173273 : Nat.Prime 173273 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 2), (179, 1)]) (.cons p2 (.cons p11 (.cons p179 .nil))) (by decide +kernel)
private theorem p346547 : Nat.Prime 346547 :=
  certified_prime (a:=2) (f:=[(2, 1), (173273, 1)]) (.cons p2 (.cons p173273 .nil)) (by decide +kernel)
private theorem p293178763 : Nat.Prime 293178763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (47, 1), (346547, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p346547 .nil)))) (by decide +kernel)
private theorem p2931787631 : Nat.Prime 2931787631 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (293178763, 1)]) (.cons p2 (.cons p5 (.cons p293178763 .nil))) (by decide +kernel)
private theorem p1151 : Nat.Prime 1151 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (23, 1)]) (.cons p2 (.cons p5 (.cons p23 .nil))) (by decide +kernel)
private theorem p4668457 : Nat.Prime 4668457 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (13, 2), (1151, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1151 .nil)))) (by decide +kernel)
private theorem p2931790997 : Nat.Prime 2931790997 :=
  certified_prime (a:=2) (f:=[(2, 2), (157, 1), (4668457, 1)]) (.cons p2 (.cons p157 (.cons p4668457 .nil))) (by decide +kernel)
private theorem row13535 : Covered 13535 13536 :=
  one (certified_pair (j:=13535) (d:=1683) p2931787631 p2931790997 (by decide +kernel))
private theorem p57413 : Nat.Prime 57413 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (463, 1)]) (.cons p2 (.cons p31 (.cons p463 .nil))) (by decide +kernel)
private theorem p114827 : Nat.Prime 114827 :=
  certified_prime (a:=2) (f:=[(2, 1), (57413, 1)]) (.cons p2 (.cons p57413 .nil)) (by decide +kernel)
private theorem p2932222273 : Nat.Prime 2932222273 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (19, 1), (114827, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 (.cons p114827 .nil))))) (by decide +kernel)
private theorem p8923 : Nat.Prime 8923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1487, 1)]) (.cons p2 (.cons p3 (.cons p1487 .nil))) (by decide +kernel)
private theorem p2932222723 : Nat.Prime 2932222723 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (383, 1), (8923, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p383 (.cons p8923 .nil)))))) (by decide +kernel)
private theorem row13536 : Covered 13536 13537 :=
  one (certified_pair (j:=13536) (d:=225) p2932222273 p2932222723 (by decide +kernel))
private theorem p5441 : Nat.Prime 5441 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p733163869 : Nat.Prime 733163869 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (19, 1), (197, 1), (5441, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p197 (.cons p5441 .nil))))) (by decide +kernel)
private theorem p2932655477 : Nat.Prime 2932655477 :=
  certified_prime (a:=2) (f:=[(2, 2), (733163869, 1)]) (.cons p2 (.cons p733163869 .nil)) (by decide +kernel)
private theorem p701 : Nat.Prime 701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p12619 : Nat.Prime 12619 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p8379017 : Nat.Prime 8379017 :=
  certified_prime (a:=3) (f:=[(2, 3), (83, 1), (12619, 1)]) (.cons p2 (.cons p83 (.cons p12619 .nil))) (by decide +kernel)
private theorem p2932655951 : Nat.Prime 2932655951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 1), (8379017, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8379017 .nil)))) (by decide +kernel)
private theorem row13537 : Covered 13537 13538 :=
  one (certified_pair (j:=13537) (d:=237) p2932655477 p2932655951 (by decide +kernel))
private theorem p2687 : Nat.Prime 2687 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (79, 1)]) (.cons p2 (.cons p17 (.cons p79 .nil))) (by decide +kernel)
private theorem p1117793 : Nat.Prime 1117793 :=
  certified_prime (a:=3) (f:=[(2, 5), (13, 1), (2687, 1)]) (.cons p2 (.cons p13 (.cons p2687 .nil))) (by decide +kernel)
private theorem p2933088833 : Nat.Prime 2933088833 :=
  certified_prime (a:=3) (f:=[(2, 6), (41, 1), (1117793, 1)]) (.cons p2 (.cons p41 (.cons p1117793 .nil))) (by decide +kernel)
private theorem p2933089091 : Nat.Prime 2933089091 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (19, 1), (79, 1), (263, 1), (743, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p79 (.cons p263 (.cons p743 .nil)))))) (by decide +kernel)
private theorem row13538 : Covered 13538 13539 :=
  one (certified_pair (j:=13538) (d:=129) p2933088833 p2933089091 (by decide +kernel))
private theorem p1438001 : Nat.Prime 1438001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (719, 1)]) (.cons p2 (.cons p5 (.cons p719 .nil))) (by decide +kernel)
private theorem p2933522041 : Nat.Prime 2933522041 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (1438001, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p1438001 .nil))))) (by decide +kernel)
private theorem p2933522443 : Nat.Prime 2933522443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (23, 1), (139, 1), (2683, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p139 (.cons p2683 .nil)))))) (by decide +kernel)
private theorem row13539 : Covered 13539 13540 :=
  one (certified_pair (j:=13539) (d:=201) p2933522041 p2933522443 (by decide +kernel))
private theorem p7027 : Nat.Prime 7027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p70271 : Nat.Prime 70271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7027, 1)]) (.cons p2 (.cons p5 (.cons p7027 .nil))) (by decide +kernel)
private theorem p4778429 : Nat.Prime 4778429 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (70271, 1)]) (.cons p2 (.cons p17 (.cons p70271 .nil))) (by decide +kernel)
private theorem p2933955407 : Nat.Prime 2933955407 :=
  certified_prime (a:=5) (f:=[(2, 1), (307, 1), (4778429, 1)]) (.cons p2 (.cons p307 (.cons p4778429 .nil))) (by decide +kernel)
private theorem p2933955701 : Nat.Prime 2933955701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (13, 1), (37, 1), (181, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p37 (.cons p181 (.cons p337 .nil)))))) (by decide +kernel)
private theorem row13540 : Covered 13540 13541 :=
  one (certified_pair (j:=13540) (d:=147) p2933955407 p2933955701 (by decide +kernel))
private theorem p1597 : Nat.Prime 1597 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p3943 : Nat.Prime 3943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p2934388487 : Nat.Prime 2934388487 :=
  certified_prime (a:=5) (f:=[(2, 1), (233, 1), (1597, 1), (3943, 1)]) (.cons p2 (.cons p233 (.cons p1597 (.cons p3943 .nil)))) (by decide +kernel)
private theorem p2934389309 : Nat.Prime 2934389309 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (59, 1), (379, 1), (619, 1)]) (.cons p2 (.cons p53 (.cons p59 (.cons p379 (.cons p619 .nil))))) (by decide +kernel)
private theorem row13541 : Covered 13541 13542 :=
  one (certified_pair (j:=13541) (d:=411) p2934388487 p2934389309 (by decide +kernel))
private theorem p1777 : Nat.Prime 1777 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p13763 : Nat.Prime 13763 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (983, 1)]) (.cons p2 (.cons p7 (.cons p983 .nil))) (by decide +kernel)
private theorem p48913703 : Nat.Prime 48913703 :=
  certified_prime (a:=5) (f:=[(2, 1), (1777, 1), (13763, 1)]) (.cons p2 (.cons p1777 (.cons p13763 .nil))) (by decide +kernel)
private theorem p2934822181 : Nat.Prime 2934822181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (48913703, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p48913703 .nil)))) (by decide +kernel)
private theorem p4327 : Nat.Prime 4327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p103 .nil)))) (by decide +kernel)
private theorem p2934822367 : Nat.Prime 2934822367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (769, 1), (4327, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p769 (.cons p4327 .nil))))) (by decide +kernel)
private theorem row13542 : Covered 13542 13543 :=
  one (certified_pair (j:=13542) (d:=93) p2934822181 p2934822367 (by decide +kernel))
private theorem p29569 : Nat.Prime 29569 :=
  certified_prime (a:=17) (f:=[(2, 7), (3, 1), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2935255493 : Nat.Prime 2935255493 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (23, 1), (83, 1), (29569, 1)]) (.cons p2 (.cons p13 (.cons p23 (.cons p83 (.cons p29569 .nil))))) (by decide +kernel)
private theorem p2767 : Nat.Prime 2767 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p461 .nil))) (by decide +kernel)
private theorem p132817 : Nat.Prime 132817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (2767, 1)]) (.cons p2 (.cons p3 (.cons p2767 .nil))) (by decide +kernel)
private theorem p17266211 : Nat.Prime 17266211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (132817, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p132817 .nil)))) (by decide +kernel)
private theorem p2935255871 : Nat.Prime 2935255871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (17, 1), (17266211, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p17266211 .nil)))) (by decide +kernel)
private theorem row13543 : Covered 13543 13544 :=
  one (certified_pair (j:=13543) (d:=189) p2935255493 p2935255871 (by decide +kernel))
private theorem p586903 : Nat.Prime 586903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (29, 1), (3373, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p3373 .nil)))) (by decide +kernel)
private theorem p2935688807 : Nat.Prime 2935688807 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (61, 1), (586903, 1)]) (.cons p2 (.cons p41 (.cons p61 (.cons p586903 .nil)))) (by decide +kernel)
private theorem p1619 : Nat.Prime 1619 :=
  certified_prime (a:=2) (f:=[(2, 1), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p77713 : Nat.Prime 77713 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (1619, 1)]) (.cons p2 (.cons p3 (.cons p1619 .nil))) (by decide +kernel)
private theorem p932557 : Nat.Prime 932557 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (77713, 1)]) (.cons p2 (.cons p3 (.cons p77713 .nil))) (by decide +kernel)
private theorem p2935689437 : Nat.Prime 2935689437 :=
  certified_prime (a:=2) (f:=[(2, 2), (787, 1), (932557, 1)]) (.cons p2 (.cons p787 (.cons p932557 .nil))) (by decide +kernel)
private theorem row13544 : Covered 13544 13545 :=
  one (certified_pair (j:=13544) (d:=315) p2935688807 p2935689437 (by decide +kernel))
private theorem p4649 : Nat.Prime 4649 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p489353741 : Nat.Prime 489353741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 1), (277, 1), (4649, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p277 (.cons p4649 .nil))))) (by decide +kernel)
private theorem p2936122447 : Nat.Prime 2936122447 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (489353741, 1)]) (.cons p2 (.cons p3 (.cons p489353741 .nil))) (by decide +kernel)
private theorem p3673 : Nat.Prime 3673 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (17, 1)]) (.cons p2 (.cons p3 (.cons p17 .nil))) (by decide +kernel)
private theorem p4441 : Nat.Prime 4441 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2936122741 : Nat.Prime 2936122741 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (3673, 1), (4441, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3673 (.cons p4441 .nil))))) (by decide +kernel)
private theorem row13545 : Covered 13545 13546 :=
  one (certified_pair (j:=13545) (d:=147) p2936122447 p2936122741 (by decide +kernel))
private theorem p714143 : Nat.Prime 714143 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 2), (13, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p227 .nil)))) (by decide +kernel)
private theorem p2936556017 : Nat.Prime 2936556017 :=
  certified_prime (a:=3) (f:=[(2, 4), (257, 1), (714143, 1)]) (.cons p2 (.cons p257 (.cons p714143 .nil))) (by decide +kernel)
private theorem p937 : Nat.Prime 937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p223007 : Nat.Prime 223007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (17, 1), (937, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p937 .nil)))) (by decide +kernel)
private theorem p1468278089 : Nat.Prime 1468278089 :=
  certified_prime (a:=3) (f:=[(2, 3), (823, 1), (223007, 1)]) (.cons p2 (.cons p823 (.cons p223007 .nil))) (by decide +kernel)
private theorem p2936556179 : Nat.Prime 2936556179 :=
  certified_prime (a:=2) (f:=[(2, 1), (1468278089, 1)]) (.cons p2 (.cons p1468278089 .nil)) (by decide +kernel)
private theorem row13546 : Covered 13546 13547 :=
  one (certified_pair (j:=13546) (d:=81) p2936556017 p2936556179 (by decide +kernel))
private theorem p2399 : Nat.Prime 2399 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (109, 1)]) (.cons p2 (.cons p11 (.cons p109 .nil))) (by decide +kernel)
private theorem p4799 : Nat.Prime 4799 :=
  certified_prime (a:=7) (f:=[(2, 1), (2399, 1)]) (.cons p2 (.cons p2399 .nil)) (by decide +kernel)
private theorem p2159551 : Nat.Prime 2159551 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (5, 2), (4799, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4799 .nil)))) (by decide +kernel)
private theorem p2936989361 : Nat.Prime 2936989361 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 1), (17, 1), (2159551, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p2159551 .nil)))) (by decide +kernel)
private theorem p96269 : Nat.Prime 96269 :=
  certified_prime (a:=2) (f:=[(2, 2), (41, 1), (587, 1)]) (.cons p2 (.cons p41 (.cons p587 .nil))) (by decide +kernel)
private theorem p192539 : Nat.Prime 192539 :=
  certified_prime (a:=2) (f:=[(2, 1), (96269, 1)]) (.cons p2 (.cons p96269 .nil)) (by decide +kernel)
private theorem p2936989907 : Nat.Prime 2936989907 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (263, 1), (192539, 1)]) (.cons p2 (.cons p29 (.cons p263 (.cons p192539 .nil)))) (by decide +kernel)
private theorem row13547 : Covered 13547 13548 :=
  one (certified_pair (j:=13547) (d:=273) p2936989361 p2936989907 (by decide +kernel))
private theorem p48957049 : Nat.Prime 48957049 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 4), (7, 1), (43, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p251 .nil))))) (by decide +kernel)
private theorem p489570491 : Nat.Prime 489570491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (48957049, 1)]) (.cons p2 (.cons p5 (.cons p48957049 .nil))) (by decide +kernel)
private theorem p2937422947 : Nat.Prime 2937422947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (489570491, 1)]) (.cons p2 (.cons p3 (.cons p489570491 .nil))) (by decide +kernel)
private theorem p7993 : Nat.Prime 7993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p31973 : Nat.Prime 31973 :=
  certified_prime (a:=2) (f:=[(2, 2), (7993, 1)]) (.cons p2 (.cons p7993 .nil)) (by decide +kernel)
private theorem p2937423457 : Nat.Prime 2937423457 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 2), (11, 1), (29, 1), (31973, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p31973 .nil))))) (by decide +kernel)
private theorem row13548 : Covered 13548 13549 :=
  one (certified_pair (j:=13548) (d:=255) p2937422947 p2937423457 (by decide +kernel))
private theorem p10247 : Nat.Prime 10247 :=
  certified_prime (a:=5) (f:=[(2, 1), (47, 1), (109, 1)]) (.cons p2 (.cons p47 (.cons p109 .nil))) (by decide +kernel)
private theorem p4057813 : Nat.Prime 4057813 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (10247, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p10247 .nil)))) (by decide +kernel)
private theorem p2937856613 : Nat.Prime 2937856613 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (4057813, 1)]) (.cons p2 (.cons p181 (.cons p4057813 .nil))) (by decide +kernel)
private theorem p1459 : Nat.Prime 1459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p3301 : Nat.Prime 3301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p2937856991 : Nat.Prime 2937856991 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (61, 1), (1459, 1), (3301, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p1459 (.cons p3301 .nil))))) (by decide +kernel)
private theorem row13549 : Covered 13549 13550 :=
  one (certified_pair (j:=13549) (d:=189) p2937856613 p2937856991 (by decide +kernel))
private theorem p9041 : Nat.Prime 9041 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p113 .nil))) (by decide +kernel)
private theorem p3959959 : Nat.Prime 3959959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (73, 1), (9041, 1)]) (.cons p2 (.cons p3 (.cons p73 (.cons p9041 .nil)))) (by decide +kernel)
private theorem p2938289579 : Nat.Prime 2938289579 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (53, 1), (3959959, 1)]) (.cons p2 (.cons p7 (.cons p53 (.cons p3959959 .nil)))) (by decide +kernel)
private theorem p797 : Nat.Prime 797 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1)]) (.cons p2 (.cons p199 .nil)) (by decide +kernel)
private theorem p3600847 : Nat.Prime 3600847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (251, 1), (797, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p797 .nil)))) (by decide +kernel)
private theorem p21605083 : Nat.Prime 21605083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3600847, 1)]) (.cons p2 (.cons p3 (.cons p3600847 .nil))) (by decide +kernel)
private theorem p2938291289 : Nat.Prime 2938291289 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (21605083, 1)]) (.cons p2 (.cons p17 (.cons p21605083 .nil))) (by decide +kernel)
private theorem row13550 : Covered 13550 13551 :=
  one (certified_pair (j:=13550) (d:=855) p2938289579 p2938291289 (by decide +kernel))
private theorem p733 : Nat.Prime 733 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p21991 : Nat.Prime 21991 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p733 .nil)))) (by decide +kernel)
private theorem p131947 : Nat.Prime 131947 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (21991, 1)]) (.cons p2 (.cons p3 (.cons p21991 .nil))) (by decide +kernel)
private theorem p8444609 : Nat.Prime 8444609 :=
  certified_prime (a:=3) (f:=[(2, 6), (131947, 1)]) (.cons p2 (.cons p131947 .nil)) (by decide +kernel)
private theorem p2938723933 : Nat.Prime 2938723933 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (29, 1), (8444609, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p8444609 .nil)))) (by decide +kernel)
private theorem p2063 : Nat.Prime 2063 :=
  certified_prime (a:=5) (f:=[(2, 1), (1031, 1)]) (.cons p2 (.cons p1031 .nil)) (by decide +kernel)
private theorem p4127 : Nat.Prime 4127 :=
  certified_prime (a:=5) (f:=[(2, 1), (2063, 1)]) (.cons p2 (.cons p2063 .nil)) (by decide +kernel)
private theorem p24763 : Nat.Prime 24763 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (4127, 1)]) (.cons p2 (.cons p3 (.cons p4127 .nil))) (by decide +kernel)
private theorem p2938724263 : Nat.Prime 2938724263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (347, 1), (24763, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p347 (.cons p24763 .nil))))) (by decide +kernel)
private theorem row13551 : Covered 13551 13552 :=
  one (certified_pair (j:=13551) (d:=165) p2938723933 p2938724263 (by decide +kernel))
private theorem p86111 : Nat.Prime 86111 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (79, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p79 (.cons p109 .nil)))) (by decide +kernel)
private theorem p172223 : Nat.Prime 172223 :=
  certified_prime (a:=5) (f:=[(2, 1), (86111, 1)]) (.cons p2 (.cons p86111 .nil)) (by decide +kernel)
private theorem p2939157719 : Nat.Prime 2939157719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 1), (53, 1), (172223, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p53 (.cons p172223 .nil))))) (by decide +kernel)
private theorem p734789467 : Nat.Prime 734789467 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (31, 1), (227, 1), (5801, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p227 (.cons p5801 .nil))))) (by decide +kernel)
private theorem p2939157869 : Nat.Prime 2939157869 :=
  certified_prime (a:=2) (f:=[(2, 2), (734789467, 1)]) (.cons p2 (.cons p734789467 .nil)) (by decide +kernel)
private theorem row13552 : Covered 13552 13553 :=
  one (certified_pair (j:=13552) (d:=75) p2939157719 p2939157869 (by decide +kernel))
private theorem p2939591513 : Nat.Prime 2939591513 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (13, 1), (1597, 1), (1609, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p1597 (.cons p1609 .nil))))) (by decide +kernel)
private theorem p17669 : Nat.Prime 17669 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (631, 1)]) (.cons p2 (.cons p7 (.cons p631 .nil))) (by decide +kernel)
private theorem p2939591531 : Nat.Prime 2939591531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (127, 1), (131, 1), (17669, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p131 (.cons p17669 .nil))))) (by decide +kernel)
private theorem row13553 : Covered 13553 13554 :=
  one (certified_pair (j:=13553) (d:=9) p2939591513 p2939591531 (by decide +kernel))
private theorem p1583 : Nat.Prime 1583 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p113 .nil))) (by decide +kernel)
private theorem p212123 : Nat.Prime 212123 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (1583, 1)]) (.cons p2 (.cons p67 (.cons p1583 .nil))) (by decide +kernel)
private theorem p2940024781 : Nat.Prime 2940024781 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (11, 1), (212123, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p212123 .nil)))))) (by decide +kernel)
private theorem p1429 : Nat.Prime 1429 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p82883 : Nat.Prime 82883 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (1429, 1)]) (.cons p2 (.cons p29 (.cons p1429 .nil))) (by decide +kernel)
private theorem p490004297 : Nat.Prime 490004297 :=
  certified_prime (a:=3) (f:=[(2, 3), (739, 1), (82883, 1)]) (.cons p2 (.cons p739 (.cons p82883 .nil))) (by decide +kernel)
private theorem p2940025783 : Nat.Prime 2940025783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (490004297, 1)]) (.cons p2 (.cons p3 (.cons p490004297 .nil))) (by decide +kernel)
private theorem row13554 : Covered 13554 13555 :=
  one (certified_pair (j:=13554) (d:=501) p2940024781 p2940025783 (by decide +kernel))
private theorem p1237 : Nat.Prime 1237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p103 .nil))) (by decide +kernel)
private theorem p49481 : Nat.Prime 49481 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (1237, 1)]) (.cons p2 (.cons p5 (.cons p1237 .nil))) (by decide +kernel)
private theorem p2940457907 : Nat.Prime 2940457907 :=
  certified_prime (a:=2) (f:=[(2, 1), (43, 1), (691, 1), (49481, 1)]) (.cons p2 (.cons p43 (.cons p691 (.cons p49481 .nil)))) (by decide +kernel)
private theorem p3541 : Nat.Prime 3541 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p59 .nil)))) (by decide +kernel)
private theorem p212461 : Nat.Prime 212461 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (3541, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3541 .nil)))) (by decide +kernel)
private theorem p2940460241 : Nat.Prime 2940460241 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (173, 1), (212461, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p212461 .nil)))) (by decide +kernel)
private theorem row13555 : Covered 13555 13556 :=
  one (certified_pair (j:=13555) (d:=1167) p2940457907 p2940460241 (by decide +kernel))
private theorem p30341 : Nat.Prime 30341 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (37, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p41 .nil)))) (by decide +kernel)
private theorem p367611557 : Nat.Prime 367611557 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (233, 1), (30341, 1)]) (.cons p2 (.cons p13 (.cons p233 (.cons p30341 .nil)))) (by decide +kernel)
private theorem p2940892457 : Nat.Prime 2940892457 :=
  certified_prime (a:=3) (f:=[(2, 3), (367611557, 1)]) (.cons p2 (.cons p367611557 .nil)) (by decide +kernel)
private theorem p1844977 : Nat.Prime 1844977 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (7, 1), (17, 2), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p19 .nil))))) (by decide +kernel)
private theorem p2940893339 : Nat.Prime 2940893339 :=
  certified_prime (a:=2) (f:=[(2, 1), (797, 1), (1844977, 1)]) (.cons p2 (.cons p797 (.cons p1844977 .nil))) (by decide +kernel)
private theorem row13556 : Covered 13556 13557 :=
  one (certified_pair (j:=13556) (d:=441) p2940892457 p2940893339 (by decide +kernel))
private theorem p3985537 : Nat.Prime 3985537 :=
  certified_prime (a:=7) (f:=[(2, 7), (3, 1), (97, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p107 .nil)))) (by decide +kernel)
private theorem p2941326307 : Nat.Prime 2941326307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41, 1), (3985537, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3985537 .nil)))) (by decide +kernel)
private theorem p87539 : Nat.Prime 87539 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (23, 1), (173, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p173 .nil)))) (by decide +kernel)
private theorem p175079 : Nat.Prime 175079 :=
  certified_prime (a:=7) (f:=[(2, 1), (87539, 1)]) (.cons p2 (.cons p87539 .nil)) (by decide +kernel)
private theorem p2941327201 : Nat.Prime 2941327201 :=
  certified_prime (a:=47) (f:=[(2, 5), (3, 1), (5, 2), (7, 1), (175079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p175079 .nil))))) (by decide +kernel)
private theorem row13557 : Covered 13557 13558 :=
  one (certified_pair (j:=13557) (d:=447) p2941326307 p2941327201 (by decide +kernel))
private theorem p3049 : Nat.Prime 3049 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (127, 1)]) (.cons p2 (.cons p3 (.cons p127 .nil))) (by decide +kernel)
private theorem p5743 : Nat.Prime 5743 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 2), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 .nil)))) (by decide +kernel)
private theorem p241207 : Nat.Prime 241207 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (5743, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p5743 .nil)))) (by decide +kernel)
private theorem p2941760573 : Nat.Prime 2941760573 :=
  certified_prime (a:=2) (f:=[(2, 2), (3049, 1), (241207, 1)]) (.cons p2 (.cons p3049 (.cons p241207 .nil))) (by decide +kernel)
private theorem p4513 : Nat.Prime 4513 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p433249 : Nat.Prime 433249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (4513, 1)]) (.cons p2 (.cons p3 (.cons p4513 .nil))) (by decide +kernel)
private theorem p2941760711 : Nat.Prime 2941760711 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (97, 1), (433249, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p97 (.cons p433249 .nil))))) (by decide +kernel)
private theorem row13558 : Covered 13558 13559 :=
  one (certified_pair (j:=13558) (d:=69) p2941760573 p2941760711 (by decide +kernel))
private theorem p14543 : Nat.Prime 14543 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (661, 1)]) (.cons p2 (.cons p11 (.cons p661 .nil))) (by decide +kernel)
private theorem p20231 : Nat.Prime 20231 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (7, 1), (17, 2)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2942194331 : Nat.Prime 2942194331 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (14543, 1), (20231, 1)]) (.cons p2 (.cons p5 (.cons p14543 (.cons p20231 .nil)))) (by decide +kernel)
private theorem p13537 : Nat.Prime 13537 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p324889 : Nat.Prime 324889 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (13537, 1)]) (.cons p2 (.cons p3 (.cons p13537 .nil))) (by decide +kernel)
private theorem p367774349 : Nat.Prime 367774349 :=
  certified_prime (a:=2) (f:=[(2, 2), (283, 1), (324889, 1)]) (.cons p2 (.cons p283 (.cons p324889 .nil))) (by decide +kernel)
private theorem p2942194793 : Nat.Prime 2942194793 :=
  certified_prime (a:=3) (f:=[(2, 3), (367774349, 1)]) (.cons p2 (.cons p367774349 .nil)) (by decide +kernel)
private theorem row13559 : Covered 13559 13560 :=
  one (certified_pair (j:=13559) (d:=231) p2942194331 p2942194793 (by decide +kernel))
private theorem p25537 : Nat.Prime 25537 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (7, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p19 .nil)))) (by decide +kernel)
private theorem p2942628511 : Nat.Prime 2942628511 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (167, 1), (25537, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p167 (.cons p25537 .nil)))))) (by decide +kernel)
private theorem p2942628517 : Nat.Prime 2942628517 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (9041, 2)]) (.cons p2 (.cons p3 (.cons p9041 .nil))) (by decide +kernel)
private theorem row13560 : Covered 13560 13561 :=
  one (certified_pair (j:=13560) (d:=3) p2942628511 p2942628517 (by decide +kernel))
private theorem p2943061679 : Nat.Prime 2943061679 :=
  certified_prime (a:=29) (f:=[(2, 1), (127, 1), (223, 2), (233, 1)]) (.cons p2 (.cons p127 (.cons p223 (.cons p233 .nil)))) (by decide +kernel)
private theorem p2111 : Nat.Prime 2111 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p211 .nil))) (by decide +kernel)
private theorem p4909 : Nat.Prime 4909 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (409, 1)]) (.cons p2 (.cons p3 (.cons p409 .nil))) (by decide +kernel)
private theorem p2943063317 : Nat.Prime 2943063317 :=
  certified_prime (a:=2) (f:=[(2, 2), (71, 1), (2111, 1), (4909, 1)]) (.cons p2 (.cons p71 (.cons p2111 (.cons p4909 .nil)))) (by decide +kernel)
private theorem row13561 : Covered 13561 13562 :=
  one (certified_pair (j:=13561) (d:=819) p2943061679 p2943063317 (by decide +kernel))
private theorem p12323 : Nat.Prime 12323 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (101, 1)]) (.cons p2 (.cons p61 (.cons p101 .nil))) (by decide +kernel)
private theorem p2943496427 : Nat.Prime 2943496427 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (9187, 1), (12323, 1)]) (.cons p2 (.cons p13 (.cons p9187 (.cons p12323 .nil)))) (by decide +kernel)
private theorem p4079 : Nat.Prime 4079 :=
  certified_prime (a:=11) (f:=[(2, 1), (2039, 1)]) (.cons p2 (.cons p2039 .nil)) (by decide +kernel)
private theorem p32633 : Nat.Prime 32633 :=
  certified_prime (a:=3) (f:=[(2, 3), (4079, 1)]) (.cons p2 (.cons p4079 .nil)) (by decide +kernel)
private theorem p2943496601 : Nat.Prime 2943496601 :=
  certified_prime (a:=15) (f:=[(2, 3), (5, 2), (11, 1), (41, 1), (32633, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 (.cons p32633 .nil))))) (by decide +kernel)
private theorem row13562 : Covered 13562 13563 :=
  one (certified_pair (j:=13562) (d:=87) p2943496427 p2943496601 (by decide +kernel))
private theorem p929 : Nat.Prime 929 :=
  certified_prime (a:=3) (f:=[(2, 5), (29, 1)]) (.cons p2 (.cons p29 .nil)) (by decide +kernel)
private theorem p4001 : Nat.Prime 4001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3)]) (.cons p2 (.cons p5 .nil)) (by decide +kernel)
private theorem p24007 : Nat.Prime 24007 :=
  certified_prime (a:=17) (f:=[(2, 1), (3, 1), (4001, 1)]) (.cons p2 (.cons p3 (.cons p4001 .nil))) (by decide +kernel)
private theorem p2943930397 : Nat.Prime 2943930397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (929, 1), (24007, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p929 (.cons p24007 .nil))))) (by decide +kernel)
private theorem p3203 : Nat.Prime 3203 :=
  certified_prime (a:=2) (f:=[(2, 1), (1601, 1)]) (.cons p2 (.cons p1601 .nil)) (by decide +kernel)
private theorem p1351667 : Nat.Prime 1351667 :=
  certified_prime (a:=2) (f:=[(2, 1), (211, 1), (3203, 1)]) (.cons p2 (.cons p211 (.cons p3203 .nil))) (by decide +kernel)
private theorem p2943930727 : Nat.Prime 2943930727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 2), (1351667, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1351667 .nil)))) (by decide +kernel)
private theorem row13563 : Covered 13563 13564 :=
  one (certified_pair (j:=13563) (d:=165) p2943930397 p2943930727 (by decide +kernel))
private theorem p1871 : Nat.Prime 1871 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (11, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p5684099 : Nat.Prime 5684099 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (31, 1), (1871, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p1871 .nil)))) (by decide +kernel)
private theorem p2944363283 : Nat.Prime 2944363283 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (37, 1), (5684099, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p5684099 .nil)))) (by decide +kernel)
private theorem p86599 : Nat.Prime 86599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (17, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p283 .nil)))) (by decide +kernel)
private theorem p2944366001 : Nat.Prime 2944366001 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 3), (17, 1), (86599, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p86599 .nil)))) (by decide +kernel)
private theorem row13564 : Covered 13564 13565 :=
  one (certified_pair (j:=13564) (d:=1359) p2944363283 p2944366001 (by decide +kernel))
private theorem p14321 : Nat.Prime 14321 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p179 .nil))) (by decide +kernel)
private theorem p25703 : Nat.Prime 25703 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (181, 1)]) (.cons p2 (.cons p71 (.cons p181 .nil))) (by decide +kernel)
private theorem p51407 : Nat.Prime 51407 :=
  certified_prime (a:=5) (f:=[(2, 1), (25703, 1)]) (.cons p2 (.cons p25703 .nil)) (by decide +kernel)
private theorem p2944798589 : Nat.Prime 2944798589 :=
  certified_prime (a:=2) (f:=[(2, 2), (14321, 1), (51407, 1)]) (.cons p2 (.cons p14321 (.cons p51407 .nil))) (by decide +kernel)
private theorem p180419 : Nat.Prime 180419 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (263, 1)]) (.cons p2 (.cons p7 (.cons p263 .nil))) (by decide +kernel)
private theorem p2944798919 : Nat.Prime 2944798919 :=
  certified_prime (a:=17) (f:=[(2, 1), (8161, 1), (180419, 1)]) (.cons p2 (.cons p8161 (.cons p180419 .nil))) (by decide +kernel)
private theorem row13565 : Covered 13565 13566 :=
  one (certified_pair (j:=13565) (d:=165) p2944798589 p2944798919 (by decide +kernel))
private theorem p9721 : Nat.Prime 9721 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 5), (5, 1)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p933217 : Nat.Prime 933217 :=
  certified_prime (a:=15) (f:=[(2, 5), (3, 1), (9721, 1)]) (.cons p2 (.cons p3 (.cons p9721 .nil))) (by decide +kernel)
private theorem p2945232853 : Nat.Prime 2945232853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (263, 1), (933217, 1)]) (.cons p2 (.cons p3 (.cons p263 (.cons p933217 .nil)))) (by decide +kernel)
private theorem p490872157 : Nat.Prime 490872157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (149, 1), (281, 1), (977, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p281 (.cons p977 .nil))))) (by decide +kernel)
private theorem p2945232943 : Nat.Prime 2945232943 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (490872157, 1)]) (.cons p2 (.cons p3 (.cons p490872157 .nil))) (by decide +kernel)
private theorem row13566 : Covered 13566 13567 :=
  one (certified_pair (j:=13566) (d:=45) p2945232853 p2945232943 (by decide +kernel))
private theorem p5981 : Nat.Prime 5981 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (13, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20521 : Nat.Prime 20521 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 .nil)))) (by decide +kernel)
private theorem p736416607 : Nat.Prime 736416607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (5981, 1), (20521, 1)]) (.cons p2 (.cons p3 (.cons p5981 (.cons p20521 .nil)))) (by decide +kernel)
private theorem p2945666429 : Nat.Prime 2945666429 :=
  certified_prime (a:=2) (f:=[(2, 2), (736416607, 1)]) (.cons p2 (.cons p736416607 .nil)) (by decide +kernel)
private theorem p11119 : Nat.Prime 11119 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (109, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p109 .nil)))) (by decide +kernel)
private theorem p2945667719 : Nat.Prime 2945667719 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (127, 1), (149, 1), (11119, 1)]) (.cons p2 (.cons p7 (.cons p127 (.cons p149 (.cons p11119 .nil))))) (by decide +kernel)
private theorem row13567 : Covered 13567 13568 :=
  one (certified_pair (j:=13567) (d:=645) p2945666429 p2945667719 (by decide +kernel))
private theorem p2946099797 : Nat.Prime 2946099797 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (1013, 1), (2251, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p1013 (.cons p2251 .nil))))) (by decide +kernel)
private theorem p76001 : Nat.Prime 76001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p1473051383 : Nat.Prime 1473051383 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (881, 1), (76001, 1)]) (.cons p2 (.cons p11 (.cons p881 (.cons p76001 .nil)))) (by decide +kernel)
private theorem p2946102767 : Nat.Prime 2946102767 :=
  certified_prime (a:=5) (f:=[(2, 1), (1473051383, 1)]) (.cons p2 (.cons p1473051383 .nil)) (by decide +kernel)
private theorem row13568 : Covered 13568 13569 :=
  one (certified_pair (j:=13568) (d:=1485) p2946099797 p2946102767 (by decide +kernel))
private theorem p2946535201 : Nat.Prime 2946535201 :=
  certified_prime (a:=29) (f:=[(2, 5), (3, 2), (5, 2), (7, 1), (17, 1), (19, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p19 (.cons p181 .nil))))))) (by decide +kernel)
private theorem p21351709 : Nat.Prime 21351709 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (7, 1), (61, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p463 .nil))))) (by decide +kernel)
private theorem p2946535843 : Nat.Prime 2946535843 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (21351709, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p21351709 .nil)))) (by decide +kernel)
private theorem row13569 : Covered 13569 13570 :=
  one (certified_pair (j:=13569) (d:=321) p2946535201 p2946535843 (by decide +kernel))
private theorem p10459 : Nat.Prime 10459 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 .nil)))) (by decide +kernel)
private theorem p2946969677 : Nat.Prime 2946969677 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (347, 1), (10459, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p347 (.cons p10459 .nil))))) (by decide +kernel)
private theorem p50221 : Nat.Prime 50221 :=
  certified_prime (a:=13) (f:=[(2, 2), (3, 4), (5, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 .nil)))) (by decide +kernel)
private theorem p1807957 : Nat.Prime 1807957 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (50221, 1)]) (.cons p2 (.cons p3 (.cons p50221 .nil))) (by decide +kernel)
private theorem p2946969911 : Nat.Prime 2946969911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (163, 1), (1807957, 1)]) (.cons p2 (.cons p5 (.cons p163 (.cons p1807957 .nil)))) (by decide +kernel)
private theorem row13570 : Covered 13570 13571 :=
  one (certified_pair (j:=13570) (d:=117) p2946969677 p2946969911 (by decide +kernel))
private theorem p1473701951 : Nat.Prime 1473701951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (17, 1), (41, 1), (863, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p41 (.cons p863 .nil)))))) (by decide +kernel)
private theorem p2947403903 : Nat.Prime 2947403903 :=
  certified_prime (a:=5) (f:=[(2, 1), (1473701951, 1)]) (.cons p2 (.cons p1473701951 .nil)) (by decide +kernel)
private theorem p5413 : Nat.Prime 5413 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p32479 : Nat.Prime 32479 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5413, 1)]) (.cons p2 (.cons p3 (.cons p5413 .nil))) (by decide +kernel)
private theorem p2947404293 : Nat.Prime 2947404293 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 2), (463, 1), (32479, 1)]) (.cons p2 (.cons p7 (.cons p463 (.cons p32479 .nil)))) (by decide +kernel)
private theorem row13571 : Covered 13571 13572 :=
  one (certified_pair (j:=13571) (d:=195) p2947403903 p2947404293 (by decide +kernel))
private theorem p33029 : Nat.Prime 33029 :=
  certified_prime (a:=2) (f:=[(2, 2), (23, 1), (359, 1)]) (.cons p2 (.cons p23 (.cons p359 .nil))) (by decide +kernel)
private theorem p2947838251 : Nat.Prime 2947838251 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (17, 1), (33029, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p33029 .nil)))))) (by decide +kernel)
private theorem p13647401 : Nat.Prime 13647401 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (13, 1), (29, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 (.cons p181 .nil))))) (by decide +kernel)
private theorem p2947838617 : Nat.Prime 2947838617 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13647401, 1)]) (.cons p2 (.cons p3 (.cons p13647401 .nil))) (by decide +kernel)
private theorem row13572 : Covered 13572 13573 :=
  one (certified_pair (j:=13572) (d:=183) p2947838251 p2947838617 (by decide +kernel))
private theorem p294827257 : Nat.Prime 294827257 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 3), (19, 3), (199, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p199 .nil)))) (by decide +kernel)
private theorem p2948272571 : Nat.Prime 2948272571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (294827257, 1)]) (.cons p2 (.cons p5 (.cons p294827257 .nil))) (by decide +kernel)
private theorem p839 : Nat.Prime 839 :=
  certified_prime (a:=11) (f:=[(2, 1), (419, 1)]) (.cons p2 (.cons p419 .nil)) (by decide +kernel)
private theorem p16023223 : Nat.Prime 16023223 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (839, 1), (1061, 1)]) (.cons p2 (.cons p3 (.cons p839 (.cons p1061 .nil)))) (by decide +kernel)
private theorem p2948273033 : Nat.Prime 2948273033 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (16023223, 1)]) (.cons p2 (.cons p23 (.cons p16023223 .nil))) (by decide +kernel)
private theorem row13573 : Covered 13573 13574 :=
  one (certified_pair (j:=13573) (d:=231) p2948272571 p2948273033 (by decide +kernel))
private theorem p1543 : Nat.Prime 1543 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p257 .nil))) (by decide +kernel)
private theorem p955511 : Nat.Prime 955511 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (19, 1), (47, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p47 (.cons p107 .nil))))) (by decide +kernel)
private theorem p2948706947 : Nat.Prime 2948706947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1543, 1), (955511, 1)]) (.cons p2 (.cons p1543 (.cons p955511 .nil))) (by decide +kernel)
private theorem p23293 : Nat.Prime 23293 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (647, 1)]) (.cons p2 (.cons p3 (.cons p647 .nil))) (by decide +kernel)
private theorem p2948707457 : Nat.Prime 2948707457 :=
  certified_prime (a:=3) (f:=[(2, 7), (23, 1), (43, 1), (23293, 1)]) (.cons p2 (.cons p23 (.cons p43 (.cons p23293 .nil)))) (by decide +kernel)
private theorem row13574 : Covered 13574 13575 :=
  one (certified_pair (j:=13574) (d:=255) p2948706947 p2948707457 (by decide +kernel))
private theorem p14281 : Nat.Prime 14281 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p17209 : Nat.Prime 17209 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p2949140749 : Nat.Prime 2949140749 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (14281, 1), (17209, 1)]) (.cons p2 (.cons p3 (.cons p14281 (.cons p17209 .nil)))) (by decide +kernel)
private theorem p3343699 : Nat.Prime 3343699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (431, 2)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p2949142519 : Nat.Prime 2949142519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 2), (3343699, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p3343699 .nil)))) (by decide +kernel)
private theorem row13575 : Covered 13575 13576 :=
  one (certified_pair (j:=13575) (d:=885) p2949140749 p2949142519 (by decide +kernel))
private theorem p141101 : Nat.Prime 141101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (17, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p737393827 : Nat.Prime 737393827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (67, 1), (141101, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p141101 .nil))))) (by decide +kernel)
private theorem p2949575309 : Nat.Prime 2949575309 :=
  certified_prime (a:=2) (f:=[(2, 2), (737393827, 1)]) (.cons p2 (.cons p737393827 .nil)) (by decide +kernel)
private theorem p4153 : Nat.Prime 4153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p173 .nil))) (by decide +kernel)
private theorem p1474788443 : Nat.Prime 1474788443 :=
  certified_prime (a:=2) (f:=[(2, 1), (277, 1), (641, 1), (4153, 1)]) (.cons p2 (.cons p277 (.cons p641 (.cons p4153 .nil)))) (by decide +kernel)
private theorem p2949576887 : Nat.Prime 2949576887 :=
  certified_prime (a:=5) (f:=[(2, 1), (1474788443, 1)]) (.cons p2 (.cons p1474788443 .nil)) (by decide +kernel)
private theorem row13576 : Covered 13576 13577 :=
  one (certified_pair (j:=13576) (d:=789) p2949575309 p2949576887 (by decide +kernel))
private theorem p7603 : Nat.Prime 7603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p97001 : Nat.Prime 97001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (97, 1)]) (.cons p2 (.cons p5 (.cons p97 .nil))) (by decide +kernel)
private theorem p194003 : Nat.Prime 194003 :=
  certified_prime (a:=2) (f:=[(2, 1), (97001, 1)]) (.cons p2 (.cons p97001 .nil)) (by decide +kernel)
private theorem p2950009619 : Nat.Prime 2950009619 :=
  certified_prime (a:=2) (f:=[(2, 1), (7603, 1), (194003, 1)]) (.cons p2 (.cons p7603 (.cons p194003 .nil))) (by decide +kernel)
private theorem p26339389 : Nat.Prime 26339389 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (139, 1), (15791, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p15791 .nil)))) (by decide +kernel)
private theorem p2950011569 : Nat.Prime 2950011569 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (26339389, 1)]) (.cons p2 (.cons p7 (.cons p26339389 .nil))) (by decide +kernel)
private theorem row13577 : Covered 13577 13578 :=
  one (certified_pair (j:=13577) (d:=975) p2950009619 p2950011569 (by decide +kernel))
private theorem p9059 : Nat.Prime 9059 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (647, 1)]) (.cons p2 (.cons p7 (.cons p647 .nil))) (by decide +kernel)
private theorem p5924587 : Nat.Prime 5924587 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (109, 1), (9059, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p9059 .nil)))) (by decide +kernel)
private theorem p2950444327 : Nat.Prime 2950444327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (83, 1), (5924587, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p5924587 .nil)))) (by decide +kernel)
private theorem p35311 : Nat.Prime 35311 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (107, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p107 .nil))))) (by decide +kernel)
private theorem p2950445917 : Nat.Prime 2950445917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (11, 1), (211, 1), (35311, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p211 (.cons p35311 .nil))))) (by decide +kernel)
private theorem row13578 : Covered 13578 13579 :=
  one (certified_pair (j:=13578) (d:=795) p2950444327 p2950445917 (by decide +kernel))
private theorem p8171 : Nat.Prime 8171 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p43 .nil)))) (by decide +kernel)
private theorem p637339 : Nat.Prime 637339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (8171, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p8171 .nil)))) (by decide +kernel)
private theorem p2950879571 : Nat.Prime 2950879571 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (463, 1), (637339, 1)]) (.cons p2 (.cons p5 (.cons p463 (.cons p637339 .nil)))) (by decide +kernel)
private theorem p26347141 : Nat.Prime 26347141 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (5, 1), (97, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p97 (.cons p503 .nil))))) (by decide +kernel)
private theorem p2950879793 : Nat.Prime 2950879793 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (26347141, 1)]) (.cons p2 (.cons p7 (.cons p26347141 .nil))) (by decide +kernel)
private theorem row13579 : Covered 13579 13580 :=
  one (certified_pair (j:=13579) (d:=111) p2950879571 p2950879793 (by decide +kernel))
private theorem p1535543 : Nat.Prime 1535543 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (19, 1), (2377, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p2377 .nil)))) (by decide +kernel)
private theorem p2951313647 : Nat.Prime 2951313647 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 2), (1535543, 1)]) (.cons p2 (.cons p31 (.cons p1535543 .nil))) (by decide +kernel)
private theorem p2951314901 : Nat.Prime 2951314901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (127, 1), (281, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p281 (.cons p827 .nil))))) (by decide +kernel)
private theorem row13580 : Covered 13580 13581 :=
  one (certified_pair (j:=13580) (d:=627) p2951313647 p2951314901 (by decide +kernel))
private theorem p1093 : Nat.Prime 1093 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p4373 : Nat.Prime 4373 :=
  certified_prime (a:=2) (f:=[(2, 2), (1093, 1)]) (.cons p2 (.cons p1093 .nil)) (by decide +kernel)
private theorem p2951748763 : Nat.Prime 2951748763 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (31, 1), (191, 1), (4373, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p31 (.cons p191 (.cons p4373 .nil)))))) (by decide +kernel)
private theorem p328849 : Nat.Prime 328849 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (13, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p31 .nil))))) (by decide +kernel)
private theorem p7234679 : Nat.Prime 7234679 :=
  certified_prime (a:=14) (f:=[(2, 1), (11, 1), (328849, 1)]) (.cons p2 (.cons p11 (.cons p328849 .nil))) (by decide +kernel)
private theorem p2951749033 : Nat.Prime 2951749033 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (7234679, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p7234679 .nil)))) (by decide +kernel)
private theorem row13581 : Covered 13581 13582 :=
  one (certified_pair (j:=13581) (d:=135) p2951748763 p2951749033 (by decide +kernel))
private theorem p2952183191 : Nat.Prime 2952183191 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (149, 1), (281, 1), (641, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p149 (.cons p281 (.cons p641 .nil)))))) (by decide +kernel)
private theorem p2952183917 : Nat.Prime 2952183917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (167, 1), (383, 1), (1049, 1)]) (.cons p2 (.cons p11 (.cons p167 (.cons p383 (.cons p1049 .nil))))) (by decide +kernel)
private theorem row13582 : Covered 13582 13583 :=
  one (certified_pair (j:=13582) (d:=363) p2952183191 p2952183917 (by decide +kernel))
private theorem p3253 : Nat.Prime 3253 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p271 .nil))) (by decide +kernel)
private theorem p3491 : Nat.Prime 3491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (349, 1)]) (.cons p2 (.cons p5 (.cons p349 .nil))) (by decide +kernel)
private theorem p2952617981 : Nat.Prime 2952617981 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (3253, 1), (3491, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p3253 (.cons p3491 .nil))))) (by decide +kernel)
private theorem p249503 : Nat.Prime 249503 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 2), (1031, 1)]) (.cons p2 (.cons p11 (.cons p1031 .nil))) (by decide +kernel)
private theorem p2952618503 : Nat.Prime 2952618503 :=
  certified_prime (a:=5) (f:=[(2, 1), (61, 1), (97, 1), (249503, 1)]) (.cons p2 (.cons p61 (.cons p97 (.cons p249503 .nil)))) (by decide +kernel)
private theorem row13583 : Covered 13583 13584 :=
  one (certified_pair (j:=13583) (d:=261) p2952617981 p2952618503 (by decide +kernel))
private theorem p40099 : Nat.Prime 40099 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (41, 1), (163, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p163 .nil)))) (by decide +kernel)
private theorem p1363367 : Nat.Prime 1363367 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (40099, 1)]) (.cons p2 (.cons p17 (.cons p40099 .nil))) (by decide +kernel)
private theorem p2953052923 : Nat.Prime 2953052923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19, 2), (1363367, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1363367 .nil)))) (by decide +kernel)
private theorem p19301 : Nat.Prime 19301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (193, 1)]) (.cons p2 (.cons p5 (.cons p193 .nil))) (by decide +kernel)
private theorem p2953053001 : Nat.Prime 2953053001 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 3), (17, 1), (19301, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p19301 .nil))))) (by decide +kernel)
private theorem row13584 : Covered 13584 13585 :=
  one (certified_pair (j:=13584) (d:=39) p2953052923 p2953053001 (by decide +kernel))
private theorem p42192679 : Nat.Prime 42192679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (353, 1), (1811, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p353 (.cons p1811 .nil))))) (by decide +kernel)
private theorem p2953487531 : Nat.Prime 2953487531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (42192679, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p42192679 .nil)))) (by decide +kernel)
private theorem p29867 : Nat.Prime 29867 :=
  certified_prime (a:=2) (f:=[(2, 1), (109, 1), (137, 1)]) (.cons p2 (.cons p109 (.cons p137 .nil))) (by decide +kernel)
private theorem p2953487897 : Nat.Prime 2953487897 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (263, 1), (29867, 1)]) (.cons p2 (.cons p47 (.cons p263 (.cons p29867 .nil)))) (by decide +kernel)
private theorem row13585 : Covered 13585 13586 :=
  one (certified_pair (j:=13585) (d:=183) p2953487531 p2953487897 (by decide +kernel))
private theorem p8369 : Nat.Prime 8369 :=
  certified_prime (a:=3) (f:=[(2, 4), (523, 1)]) (.cons p2 (.cons p523 .nil)) (by decide +kernel)
private theorem p1476961121 : Nat.Prime 1476961121 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (1103, 1), (8369, 1)]) (.cons p2 (.cons p5 (.cons p1103 (.cons p8369 .nil)))) (by decide +kernel)
private theorem p2953922243 : Nat.Prime 2953922243 :=
  certified_prime (a:=2) (f:=[(2, 1), (1476961121, 1)]) (.cons p2 (.cons p1476961121 .nil)) (by decide +kernel)
private theorem p182431 : Nat.Prime 182431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (2027, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2027 .nil)))) (by decide +kernel)
private theorem p2953922753 : Nat.Prime 2953922753 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (23, 1), (182431, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p182431 .nil)))) (by decide +kernel)
private theorem row13586 : Covered 13586 13587 :=
  one (certified_pair (j:=13586) (d:=255) p2953922243 p2953922753 (by decide +kernel))
private theorem p98478563 : Nat.Prime 98478563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (71, 1), (7621, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71 (.cons p7621 .nil))))) (by decide +kernel)
private theorem p2954356891 : Nat.Prime 2954356891 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (98478563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p98478563 .nil)))) (by decide +kernel)
private theorem p7793 : Nat.Prime 7793 :=
  certified_prime (a:=3) (f:=[(2, 4), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p11190749 : Nat.Prime 11190749 :=
  certified_prime (a:=2) (f:=[(2, 2), (359, 1), (7793, 1)]) (.cons p2 (.cons p359 (.cons p7793 .nil))) (by decide +kernel)
private theorem p2954357737 : Nat.Prime 2954357737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (11, 1), (11190749, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p11190749 .nil)))) (by decide +kernel)
private theorem row13587 : Covered 13587 13588 :=
  one (certified_pair (j:=13587) (d:=423) p2954356891 p2954357737 (by decide +kernel))
private theorem p209381 : Nat.Prime 209381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (19, 2), (29, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p29 .nil)))) (by decide +kernel)
private theorem p418763 : Nat.Prime 418763 :=
  certified_prime (a:=2) (f:=[(2, 1), (209381, 1)]) (.cons p2 (.cons p209381 .nil)) (by decide +kernel)
private theorem p105528277 : Nat.Prime 105528277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 1), (418763, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p418763 .nil)))) (by decide +kernel)
private theorem p2954791757 : Nat.Prime 2954791757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (105528277, 1)]) (.cons p2 (.cons p7 (.cons p105528277 .nil))) (by decide +kernel)
private theorem p5839511 : Nat.Prime 5839511 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (641, 1), (911, 1)]) (.cons p2 (.cons p5 (.cons p641 (.cons p911 .nil)))) (by decide +kernel)
private theorem p2954792567 : Nat.Prime 2954792567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (5839511, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p5839511 .nil)))) (by decide +kernel)
private theorem row13588 : Covered 13588 13589 :=
  one (certified_pair (j:=13588) (d:=405) p2954791757 p2954792567 (by decide +kernel))
private theorem p10909 : Nat.Prime 10909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p16931 : Nat.Prime 16931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1693, 1)]) (.cons p2 (.cons p5 (.cons p1693 .nil))) (by decide +kernel)
private theorem p135449 : Nat.Prime 135449 :=
  certified_prime (a:=3) (f:=[(2, 3), (16931, 1)]) (.cons p2 (.cons p16931 .nil)) (by decide +kernel)
private theorem p2955226283 : Nat.Prime 2955226283 :=
  certified_prime (a:=2) (f:=[(2, 1), (10909, 1), (135449, 1)]) (.cons p2 (.cons p10909 (.cons p135449 .nil))) (by decide +kernel)
private theorem p2110877 : Nat.Prime 2110877 :=
  certified_prime (a:=2) (f:=[(2, 2), (599, 1), (881, 1)]) (.cons p2 (.cons p599 (.cons p881 .nil))) (by decide +kernel)
private theorem p2955227801 : Nat.Prime 2955227801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (7, 1), (2110877, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2110877 .nil)))) (by decide +kernel)
private theorem row13589 : Covered 13589 13590 :=
  one (certified_pair (j:=13589) (d:=759) p2955226283 p2955227801 (by decide +kernel))
private theorem p4177 : Nat.Prime 4177 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p14741 : Nat.Prime 14741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (67, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p67 .nil)))) (by decide +kernel)
private theorem p29483 : Nat.Prime 29483 :=
  certified_prime (a:=2) (f:=[(2, 1), (14741, 1)]) (.cons p2 (.cons p14741 .nil)) (by decide +kernel)
private theorem p58967 : Nat.Prime 58967 :=
  certified_prime (a:=5) (f:=[(2, 1), (29483, 1)]) (.cons p2 (.cons p29483 .nil)) (by decide +kernel)
private theorem p2955661909 : Nat.Prime 2955661909 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (4177, 1), (58967, 1)]) (.cons p2 (.cons p3 (.cons p4177 (.cons p58967 .nil)))) (by decide +kernel)
private theorem p16633 : Nat.Prime 16633 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 .nil)))) (by decide +kernel)
private theorem p66533 : Nat.Prime 66533 :=
  certified_prime (a:=2) (f:=[(2, 2), (16633, 1)]) (.cons p2 (.cons p16633 .nil)) (by decide +kernel)
private theorem p492610333 : Nat.Prime 492610333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (617, 1), (66533, 1)]) (.cons p2 (.cons p3 (.cons p617 (.cons p66533 .nil)))) (by decide +kernel)
private theorem p2955661999 : Nat.Prime 2955661999 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (492610333, 1)]) (.cons p2 (.cons p3 (.cons p492610333 .nil))) (by decide +kernel)
private theorem row13590 : Covered 13590 13591 :=
  one (certified_pair (j:=13590) (d:=45) p2955661909 p2955661999 (by decide +kernel))
private theorem p12547 : Nat.Prime 12547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 .nil)))) (by decide +kernel)
private theorem p125471 : Nat.Prime 125471 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (12547, 1)]) (.cons p2 (.cons p5 (.cons p12547 .nil))) (by decide +kernel)
private theorem p1478048381 : Nat.Prime 1478048381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 1), (31, 1), (125471, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p31 (.cons p125471 .nil))))) (by decide +kernel)
private theorem p2956096763 : Nat.Prime 2956096763 :=
  certified_prime (a:=2) (f:=[(2, 1), (1478048381, 1)]) (.cons p2 (.cons p1478048381 .nil)) (by decide +kernel)
private theorem p94771 : Nat.Prime 94771 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 6), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p2956097033 : Nat.Prime 2956097033 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (557, 1), (94771, 1)]) (.cons p2 (.cons p7 (.cons p557 (.cons p94771 .nil)))) (by decide +kernel)
private theorem row13591 : Covered 13591 13592 :=
  one (certified_pair (j:=13591) (d:=135) p2956096763 p2956097033 (by decide +kernel))
private theorem p6551 : Nat.Prime 6551 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p5 (.cons p131 .nil))) (by decide +kernel)
private theorem p45131 : Nat.Prime 45131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (4513, 1)]) (.cons p2 (.cons p5 (.cons p4513 .nil))) (by decide +kernel)
private theorem p2956531811 : Nat.Prime 2956531811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (6551, 1), (45131, 1)]) (.cons p2 (.cons p5 (.cons p6551 (.cons p45131 .nil)))) (by decide +kernel)
private theorem p202613 : Nat.Prime 202613 :=
  certified_prime (a:=2) (f:=[(2, 2), (37, 3)]) (.cons p2 (.cons p37 .nil)) (by decide +kernel)
private theorem p1215679 : Nat.Prime 1215679 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (202613, 1)]) (.cons p2 (.cons p3 (.cons p202613 .nil))) (by decide +kernel)
private theorem p4862717 : Nat.Prime 4862717 :=
  certified_prime (a:=2) (f:=[(2, 2), (1215679, 1)]) (.cons p2 (.cons p1215679 .nil)) (by decide +kernel)
private theorem p2956531937 : Nat.Prime 2956531937 :=
  certified_prime (a:=3) (f:=[(2, 5), (19, 1), (4862717, 1)]) (.cons p2 (.cons p19 (.cons p4862717 .nil))) (by decide +kernel)
private theorem row13592 : Covered 13592 13593 :=
  one (certified_pair (j:=13592) (d:=63) p2956531811 p2956531937 (by decide +kernel))
private theorem p21061 : Nat.Prime 21061 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 4), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p1516393 : Nat.Prime 1516393 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 2), (21061, 1)]) (.cons p2 (.cons p3 (.cons p21061 .nil))) (by decide +kernel)
private theorem p2956966351 : Nat.Prime 2956966351 :=
  certified_prime (a:=21) (f:=[(2, 1), (3, 1), (5, 2), (13, 1), (1516393, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p1516393 .nil))))) (by decide +kernel)
private theorem p2956967413 : Nat.Prime 2956967413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (43, 1), (467, 1), (1753, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p43 (.cons p467 (.cons p1753 .nil)))))) (by decide +kernel)
private theorem row13593 : Covered 13593 13594 :=
  one (certified_pair (j:=13593) (d:=531) p2956966351 p2956967413 (by decide +kernel))
private theorem p5023 : Nat.Prime 5023 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (31, 1)]) (.cons p2 (.cons p3 (.cons p31 .nil))) (by decide +kernel)
private theorem p2957401757 : Nat.Prime 2957401757 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1), (127, 1), (5023, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p127 (.cons p5023 .nil))))) (by decide +kernel)
private theorem p1329767 : Nat.Prime 1329767 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (101, 1), (227, 1)]) (.cons p2 (.cons p29 (.cons p101 (.cons p227 .nil)))) (by decide +kernel)
private theorem p10638137 : Nat.Prime 10638137 :=
  certified_prime (a:=3) (f:=[(2, 3), (1329767, 1)]) (.cons p2 (.cons p1329767 .nil)) (by decide +kernel)
private theorem p2957402087 : Nat.Prime 2957402087 :=
  certified_prime (a:=5) (f:=[(2, 1), (139, 1), (10638137, 1)]) (.cons p2 (.cons p139 (.cons p10638137 .nil))) (by decide +kernel)
private theorem row13594 : Covered 13594 13595 :=
  one (certified_pair (j:=13594) (d:=165) p2957401757 p2957402087 (by decide +kernel))
private theorem p389189 : Nat.Prime 389189 :=
  certified_prime (a:=2) (f:=[(2, 2), (149, 1), (653, 1)]) (.cons p2 (.cons p149 (.cons p653 .nil))) (by decide +kernel)
private theorem p59156729 : Nat.Prime 59156729 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (389189, 1)]) (.cons p2 (.cons p19 (.cons p389189 .nil))) (by decide +kernel)
private theorem p2957836451 : Nat.Prime 2957836451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (59156729, 1)]) (.cons p2 (.cons p5 (.cons p59156729 .nil))) (by decide +kernel)
private theorem p4217 : Nat.Prime 4217 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (31, 1)]) (.cons p2 (.cons p17 (.cons p31 .nil))) (by decide +kernel)
private theorem p2957837537 : Nat.Prime 2957837537 :=
  certified_prime (a:=3) (f:=[(2, 5), (23, 1), (953, 1), (4217, 1)]) (.cons p2 (.cons p23 (.cons p953 (.cons p4217 .nil)))) (by decide +kernel)
private theorem row13595 : Covered 13595 13596 :=
  one (certified_pair (j:=13595) (d:=543) p2957836451 p2957837537 (by decide +kernel))
private theorem p3319 : Nat.Prime 3319 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p79 .nil)))) (by decide +kernel)
private theorem p411557 : Nat.Prime 411557 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (3319, 1)]) (.cons p2 (.cons p31 (.cons p3319 .nil))) (by decide +kernel)
private theorem p2958271717 : Nat.Prime 2958271717 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (599, 1), (411557, 1)]) (.cons p2 (.cons p3 (.cons p599 (.cons p411557 .nil)))) (by decide +kernel)
private theorem p997 : Nat.Prime 997 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p23549 : Nat.Prime 23549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 2)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p2958272479 : Nat.Prime 2958272479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (997, 1), (23549, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p997 (.cons p23549 .nil))))) (by decide +kernel)
private theorem row13596 : Covered 13596 13597 :=
  one (certified_pair (j:=13596) (d:=381) p2958271717 p2958272479 (by decide +kernel))
private theorem p13597 : Nat.Prime 13597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p103 .nil)))) (by decide +kernel)
private theorem p2958707201 : Nat.Prime 2958707201 :=
  certified_prime (a:=3) (f:=[(2, 9), (5, 2), (17, 1), (13597, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p13597 .nil)))) (by decide +kernel)
private theorem p2917 : Nat.Prime 2917 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 6)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p6673 : Nat.Prime 6673 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p139 .nil))) (by decide +kernel)
private theorem p507149 : Nat.Prime 507149 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (6673, 1)]) (.cons p2 (.cons p19 (.cons p6673 .nil))) (by decide +kernel)
private theorem p2958707267 : Nat.Prime 2958707267 :=
  certified_prime (a:=2) (f:=[(2, 1), (2917, 1), (507149, 1)]) (.cons p2 (.cons p2917 (.cons p507149 .nil))) (by decide +kernel)
private theorem row13597 : Covered 13597 13598 :=
  one (certified_pair (j:=13597) (d:=33) p2958707201 p2958707267 (by decide +kernel))
private theorem p235901 : Nat.Prime 235901 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (337, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p337 .nil)))) (by decide +kernel)
private theorem p23118299 : Nat.Prime 23118299 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (235901, 1)]) (.cons p2 (.cons p7 (.cons p235901 .nil))) (by decide +kernel)
private theorem p2959142273 : Nat.Prime 2959142273 :=
  certified_prime (a:=3) (f:=[(2, 7), (23118299, 1)]) (.cons p2 (.cons p23118299 .nil)) (by decide +kernel)
private theorem p3853 : Nat.Prime 3853 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (107, 1)]) (.cons p2 (.cons p3 (.cons p107 .nil))) (by decide +kernel)
private theorem p76801 : Nat.Prime 76801 :=
  certified_prime (a:=17) (f:=[(2, 10), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p2959142531 : Nat.Prime 2959142531 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (3853, 1), (76801, 1)]) (.cons p2 (.cons p5 (.cons p3853 (.cons p76801 .nil)))) (by decide +kernel)
private theorem row13598 : Covered 13598 13599 :=
  one (certified_pair (j:=13598) (d:=129) p2959142273 p2959142531 (by decide +kernel))
private theorem p13339 : Nat.Prime 13339 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (13, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 .nil)))) (by decide +kernel)
private theorem p6163 : Nat.Prime 6163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p79 .nil)))) (by decide +kernel)
private theorem p36979 : Nat.Prime 36979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (6163, 1)]) (.cons p2 (.cons p3 (.cons p6163 .nil))) (by decide +kernel)
private theorem p2959577287 : Nat.Prime 2959577287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13339, 1), (36979, 1)]) (.cons p2 (.cons p3 (.cons p13339 (.cons p36979 .nil)))) (by decide +kernel)
private theorem p3473683 : Nat.Prime 3473683 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (67, 1), (8641, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p8641 .nil)))) (by decide +kernel)
private theorem p2959577917 : Nat.Prime 2959577917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (71, 1), (3473683, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p3473683 .nil)))) (by decide +kernel)
private theorem row13599 : Covered 13599 13600 :=
  one (certified_pair (j:=13599) (d:=315) p2959577287 p2959577917 (by decide +kernel))
private theorem p859 : Nat.Prime 859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p156631 : Nat.Prime 156631 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p227 .nil))))) (by decide +kernel)
private theorem p2960012639 : Nat.Prime 2960012639 :=
  certified_prime (a:=19) (f:=[(2, 1), (11, 1), (859, 1), (156631, 1)]) (.cons p2 (.cons p11 (.cons p859 (.cons p156631 .nil)))) (by decide +kernel)
private theorem p2999 : Nat.Prime 2999 :=
  certified_prime (a:=17) (f:=[(2, 1), (1499, 1)]) (.cons p2 (.cons p1499 .nil)) (by decide +kernel)
private theorem p105714751 : Nat.Prime 105714751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (47, 1), (2999, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p2999 .nil))))) (by decide +kernel)
private theorem p2960013029 : Nat.Prime 2960013029 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (105714751, 1)]) (.cons p2 (.cons p7 (.cons p105714751 .nil))) (by decide +kernel)
private theorem row13600 : Covered 13600 13601 :=
  one (certified_pair (j:=13600) (d:=195) p2960012639 p2960013029 (by decide +kernel))
private theorem p91757 : Nat.Prime 91757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (29, 1), (113, 1)]) (.cons p2 (.cons p7 (.cons p29 (.cons p113 .nil)))) (by decide +kernel)
private theorem p2960447849 : Nat.Prime 2960447849 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (109, 1), (91757, 1)]) (.cons p2 (.cons p37 (.cons p109 (.cons p91757 .nil)))) (by decide +kernel)
private theorem p4019 : Nat.Prime 4019 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p8039 : Nat.Prime 8039 :=
  certified_prime (a:=11) (f:=[(2, 1), (4019, 1)]) (.cons p2 (.cons p4019 .nil)) (by decide +kernel)
private theorem p96469 : Nat.Prime 96469 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (8039, 1)]) (.cons p2 (.cons p3 (.cons p8039 .nil))) (by decide +kernel)
private theorem p385877 : Nat.Prime 385877 :=
  certified_prime (a:=2) (f:=[(2, 2), (96469, 1)]) (.cons p2 (.cons p96469 .nil)) (by decide +kernel)
private theorem p1480224173 : Nat.Prime 1480224173 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (137, 1), (385877, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p385877 .nil)))) (by decide +kernel)
private theorem p2960448347 : Nat.Prime 2960448347 :=
  certified_prime (a:=2) (f:=[(2, 1), (1480224173, 1)]) (.cons p2 (.cons p1480224173 .nil)) (by decide +kernel)
private theorem row13601 : Covered 13601 13602 :=
  one (certified_pair (j:=13601) (d:=249) p2960447849 p2960448347 (by decide +kernel))
private theorem p143287 : Nat.Prime 143287 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (11, 1), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p167 .nil))))) (by decide +kernel)
private theorem p4012037 : Nat.Prime 4012037 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (143287, 1)]) (.cons p2 (.cons p7 (.cons p143287 .nil))) (by decide +kernel)
private theorem p2960883307 : Nat.Prime 2960883307 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (41, 1), (4012037, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p4012037 .nil)))) (by decide +kernel)
private theorem p177511 : Nat.Prime 177511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (61, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p97 .nil))))) (by decide +kernel)
private theorem p2960883481 : Nat.Prime 2960883481 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (139, 1), (177511, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p139 (.cons p177511 .nil))))) (by decide +kernel)
private theorem row13602 : Covered 13602 13603 :=
  one (certified_pair (j:=13602) (d:=87) p2960883307 p2960883481 (by decide +kernel))
private theorem p241543 : Nat.Prime 241543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 5), (7, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2415431 : Nat.Prime 2415431 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (241543, 1)]) (.cons p2 (.cons p5 (.cons p241543 .nil))) (by decide +kernel)
private theorem p2961318407 : Nat.Prime 2961318407 :=
  certified_prime (a:=5) (f:=[(2, 1), (613, 1), (2415431, 1)]) (.cons p2 (.cons p613 (.cons p2415431 .nil))) (by decide +kernel)
private theorem p1211669 : Nat.Prime 1211669 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (107, 1), (149, 1)]) (.cons p2 (.cons p19 (.cons p107 (.cons p149 .nil)))) (by decide +kernel)
private theorem p2961319037 : Nat.Prime 2961319037 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (47, 1), (1211669, 1)]) (.cons p2 (.cons p13 (.cons p47 (.cons p1211669 .nil)))) (by decide +kernel)
private theorem row13603 : Covered 13603 13604 :=
  one (certified_pair (j:=13603) (d:=315) p2961318407 p2961319037 (by decide +kernel))
private theorem p34439 : Nat.Prime 34439 :=
  certified_prime (a:=11) (f:=[(2, 1), (67, 1), (257, 1)]) (.cons p2 (.cons p67 (.cons p257 .nil))) (by decide +kernel)
private theorem p2961754001 : Nat.Prime 2961754001 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 3), (43, 1), (34439, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p34439 .nil)))) (by decide +kernel)
private theorem p2961754163 : Nat.Prime 2961754163 :=
  certified_prime (a:=2) (f:=[(2, 1), (19, 1), (47, 1), (53, 1), (67, 1), (467, 1)]) (.cons p2 (.cons p19 (.cons p47 (.cons p53 (.cons p67 (.cons p467 .nil)))))) (by decide +kernel)
private theorem row13604 : Covered 13604 13605 :=
  one (certified_pair (j:=13604) (d:=81) p2961754001 p2961754163 (by decide +kernel))
private theorem p54193 : Nat.Prime 54193 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (1129, 1)]) (.cons p2 (.cons p3 (.cons p1129 .nil))) (by decide +kernel)
private theorem p98739647 : Nat.Prime 98739647 :=
  certified_prime (a:=5) (f:=[(2, 1), (911, 1), (54193, 1)]) (.cons p2 (.cons p911 (.cons p54193 .nil))) (by decide +kernel)
private theorem p2962189411 : Nat.Prime 2962189411 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (98739647, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p98739647 .nil)))) (by decide +kernel)
private theorem p46681 : Nat.Prime 46681 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (389, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p389 .nil)))) (by decide +kernel)
private theorem p2962189537 : Nat.Prime 2962189537 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (661, 1), (46681, 1)]) (.cons p2 (.cons p3 (.cons p661 (.cons p46681 .nil)))) (by decide +kernel)
private theorem row13605 : Covered 13605 13606 :=
  one (certified_pair (j:=13605) (d:=63) p2962189411 p2962189537 (by decide +kernel))
private theorem p197957 : Nat.Prime 197957 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (409, 1)]) (.cons p2 (.cons p11 (.cons p409 .nil))) (by decide +kernel)
private theorem p2962624463 : Nat.Prime 2962624463 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (1069, 1), (197957, 1)]) (.cons p2 (.cons p7 (.cons p1069 (.cons p197957 .nil)))) (by decide +kernel)
private theorem p17569 : Nat.Prime 17569 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (61, 1)]) (.cons p2 (.cons p3 (.cons p61 .nil))) (by decide +kernel)
private theorem p42157 : Nat.Prime 42157 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1171, 1)]) (.cons p2 (.cons p3 (.cons p1171 .nil))) (by decide +kernel)
private theorem p2962625333 : Nat.Prime 2962625333 :=
  certified_prime (a:=2) (f:=[(2, 2), (17569, 1), (42157, 1)]) (.cons p2 (.cons p17569 (.cons p42157 .nil))) (by decide +kernel)
private theorem row13606 : Covered 13606 13607 :=
  one (certified_pair (j:=13606) (d:=435) p2962624463 p2962625333 (by decide +kernel))
private theorem p2963059751 : Nat.Prime 2963059751 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 3), (7, 1), (41, 1), (61, 1), (677, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p61 (.cons p677 .nil)))))) (by decide +kernel)
private theorem p123460873 : Nat.Prime 123460873 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 1), (23, 1), (191, 1), (1171, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p191 (.cons p1171 .nil))))) (by decide +kernel)
private theorem p740765239 : Nat.Prime 740765239 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (123460873, 1)]) (.cons p2 (.cons p3 (.cons p123460873 .nil))) (by decide +kernel)
private theorem p2963060957 : Nat.Prime 2963060957 :=
  certified_prime (a:=2) (f:=[(2, 2), (740765239, 1)]) (.cons p2 (.cons p740765239 .nil)) (by decide +kernel)
private theorem row13607 : Covered 13607 13608 :=
  one (certified_pair (j:=13607) (d:=603) p2963059751 p2963060957 (by decide +kernel))
private theorem p2963495263 : Nat.Prime 2963495263 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (13, 1), (157, 1), (181, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p157 (.cons p181 (.cons p191 .nil))))))) (by decide +kernel)
private theorem p4273 : Nat.Prime 4273 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p89 .nil))) (by decide +kernel)
private theorem p2963496421 : Nat.Prime 2963496421 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (3853, 1), (4273, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3853 (.cons p4273 .nil))))) (by decide +kernel)
private theorem row13608 : Covered 13608 13609 :=
  one (certified_pair (j:=13608) (d:=579) p2963495263 p2963496421 (by decide +kernel))
private theorem p5448403 : Nat.Prime 5448403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (89, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p89 (.cons p179 .nil))))) (by decide +kernel)
private theorem p2963931233 : Nat.Prime 2963931233 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 1), (5448403, 1)]) (.cons p2 (.cons p17 (.cons p5448403 .nil))) (by decide +kernel)
private theorem p1361 : Nat.Prime 1361 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (17, 1)]) (.cons p2 (.cons p5 (.cons p17 .nil))) (by decide +kernel)
private theorem p22799473 : Nat.Prime 22799473 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (349, 1), (1361, 1)]) (.cons p2 (.cons p3 (.cons p349 (.cons p1361 .nil)))) (by decide +kernel)
private theorem p2963931491 : Nat.Prime 2963931491 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (22799473, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p22799473 .nil)))) (by decide +kernel)
private theorem row13609 : Covered 13609 13610 :=
  one (certified_pair (j:=13609) (d:=129) p2963931233 p2963931491 (by decide +kernel))
private theorem p2797 : Nat.Prime 2797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (233, 1)]) (.cons p2 (.cons p3 (.cons p233 .nil))) (by decide +kernel)
private theorem p40763 : Nat.Prime 40763 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (229, 1)]) (.cons p2 (.cons p89 (.cons p229 .nil))) (by decide +kernel)
private theorem p2964366887 : Nat.Prime 2964366887 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (2797, 1), (40763, 1)]) (.cons p2 (.cons p13 (.cons p2797 (.cons p40763 .nil)))) (by decide +kernel)
private theorem p4781237 : Nat.Prime 4781237 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (53, 1), (1187, 1)]) (.cons p2 (.cons p19 (.cons p53 (.cons p1187 .nil)))) (by decide +kernel)
private theorem p2964366941 : Nat.Prime 2964366941 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (31, 1), (4781237, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p4781237 .nil)))) (by decide +kernel)
private theorem row13610 : Covered 13610 13611 :=
  one (certified_pair (j:=13610) (d:=27) p2964366887 p2964366941 (by decide +kernel))
private theorem p761377 : Nat.Prime 761377 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (11, 1), (103, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p103 .nil))))) (by decide +kernel)
private theorem p2964802039 : Nat.Prime 2964802039 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (11, 1), (59, 1), (761377, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p59 (.cons p761377 .nil))))) (by decide +kernel)
private theorem p88969 : Nat.Prime 88969 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (11, 1), (337, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p337 .nil)))) (by decide +kernel)
private theorem p2964802957 : Nat.Prime 2964802957 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (2777, 1), (88969, 1)]) (.cons p2 (.cons p3 (.cons p2777 (.cons p88969 .nil)))) (by decide +kernel)
private theorem row13611 : Covered 13611 13612 :=
  one (certified_pair (j:=13611) (d:=459) p2964802039 p2964802957 (by decide +kernel))
private theorem p306643 : Nat.Prime 306643 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 3), (149, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p149 .nil)))) (by decide +kernel)
private theorem p2965237811 : Nat.Prime 2965237811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (967, 1), (306643, 1)]) (.cons p2 (.cons p5 (.cons p967 (.cons p306643 .nil)))) (by decide +kernel)
private theorem p72337 : Nat.Prime 72337 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (11, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p137 .nil)))) (by decide +kernel)
private theorem p26475343 : Nat.Prime 26475343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (61, 1), (72337, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p72337 .nil)))) (by decide +kernel)
private theorem p2965238417 : Nat.Prime 2965238417 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (26475343, 1)]) (.cons p2 (.cons p7 (.cons p26475343 .nil))) (by decide +kernel)
private theorem row13612 : Covered 13612 13613 :=
  one (certified_pair (j:=13612) (d:=303) p2965237811 p2965238417 (by decide +kernel))
private theorem p2965673663 : Nat.Prime 2965673663 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (67, 1), (797, 1), (3967, 1)]) (.cons p2 (.cons p7 (.cons p67 (.cons p797 (.cons p3967 .nil))))) (by decide +kernel)
private theorem p2269 : Nat.Prime 2269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p37070923 : Nat.Prime 37070923 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (389, 1), (2269, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p389 (.cons p2269 .nil))))) (by decide +kernel)
private theorem p148283693 : Nat.Prime 148283693 :=
  certified_prime (a:=2) (f:=[(2, 2), (37070923, 1)]) (.cons p2 (.cons p37070923 .nil)) (by decide +kernel)
private theorem p2965673861 : Nat.Prime 2965673861 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (148283693, 1)]) (.cons p2 (.cons p5 (.cons p148283693 .nil))) (by decide +kernel)
private theorem row13613 : Covered 13613 13614 :=
  one (certified_pair (j:=13613) (d:=99) p2965673663 p2965673861 (by decide +kernel))
private theorem p3061 : Nat.Prime 3061 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p49435151 : Nat.Prime 49435151 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 2), (17, 1), (19, 1), (3061, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p19 (.cons p3061 .nil))))) (by decide +kernel)
private theorem p2966109061 : Nat.Prime 2966109061 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (49435151, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p49435151 .nil)))) (by decide +kernel)
private theorem p9973 : Nat.Prime 9973 :=
  certified_prime (a:=11) (f:=[(2, 2), (3, 2), (277, 1)]) (.cons p2 (.cons p3 (.cons p277 .nil))) (by decide +kernel)
private theorem p2966109823 : Nat.Prime 2966109823 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (31, 1), (41, 1), (9973, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p41 (.cons p9973 .nil)))))) (by decide +kernel)
private theorem row13614 : Covered 13614 13615 :=
  one (certified_pair (j:=13614) (d:=381) p2966109061 p2966109823 (by decide +kernel))
private theorem p342241 : Nat.Prime 342241 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (5, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p2966544989 : Nat.Prime 2966544989 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (197, 1), (342241, 1)]) (.cons p2 (.cons p11 (.cons p197 (.cons p342241 .nil)))) (by decide +kernel)
private theorem p3135883 : Nat.Prime 3135883 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (211, 1), (2477, 1)]) (.cons p2 (.cons p3 (.cons p211 (.cons p2477 .nil)))) (by decide +kernel)
private theorem p2966545319 : Nat.Prime 2966545319 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (43, 1), (3135883, 1)]) (.cons p2 (.cons p11 (.cons p43 (.cons p3135883 .nil)))) (by decide +kernel)
private theorem row13615 : Covered 13615 13616 :=
  one (certified_pair (j:=13615) (d:=165) p2966544989 p2966545319 (by decide +kernel))
private theorem p51154837 : Nat.Prime 51154837 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (31, 1), (8089, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p31 (.cons p8089 .nil))))) (by decide +kernel)
private theorem p2966980547 : Nat.Prime 2966980547 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (51154837, 1)]) (.cons p2 (.cons p29 (.cons p51154837 .nil))) (by decide +kernel)
private theorem p2966981249 : Nat.Prime 2966981249 :=
  certified_prime (a:=6) (f:=[(2, 7), (7, 1), (11, 1), (461, 1), (653, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p461 (.cons p653 .nil))))) (by decide +kernel)
private theorem row13616 : Covered 13616 13617 :=
  one (certified_pair (j:=13616) (d:=351) p2966980547 p2966981249 (by decide +kernel))
private theorem p1962577 : Nat.Prime 1962577 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (7, 1), (11, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p59 .nil))))) (by decide +kernel)
private theorem p35326387 : Nat.Prime 35326387 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1962577, 1)]) (.cons p2 (.cons p3 (.cons p1962577 .nil))) (by decide +kernel)
private theorem p2967416509 : Nat.Prime 2967416509 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (35326387, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p35326387 .nil)))) (by decide +kernel)
private theorem p7151 : Nat.Prime 7151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p14303 : Nat.Prime 14303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7151, 1)]) (.cons p2 (.cons p7151 .nil)) (by decide +kernel)
private theorem p1458907 : Nat.Prime 1458907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (14303, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p14303 .nil)))) (by decide +kernel)
private theorem p2967416839 : Nat.Prime 2967416839 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (113, 1), (1458907, 1)]) (.cons p2 (.cons p3 (.cons p113 (.cons p1458907 .nil)))) (by decide +kernel)
private theorem row13617 : Covered 13617 13618 :=
  one (certified_pair (j:=13617) (d:=165) p2967416509 p2967416839 (by decide +kernel))
private theorem p5987 : Nat.Prime 5987 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p41 (.cons p73 .nil))) (by decide +kernel)
private theorem p9533 : Nat.Prime 9533 :=
  certified_prime (a:=2) (f:=[(2, 2), (2383, 1)]) (.cons p2 (.cons p2383 .nil)) (by decide +kernel)
private theorem p2967851693 : Nat.Prime 2967851693 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (5987, 1), (9533, 1)]) (.cons p2 (.cons p13 (.cons p5987 (.cons p9533 .nil)))) (by decide +kernel)
private theorem p39097 : Nat.Prime 39097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p2967853271 : Nat.Prime 2967853271 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7591, 1), (39097, 1)]) (.cons p2 (.cons p5 (.cons p7591 (.cons p39097 .nil)))) (by decide +kernel)
private theorem row13618 : Covered 13618 13619 :=
  one (certified_pair (j:=13618) (d:=789) p2967851693 p2967853271 (by decide +kernel))
private theorem p150217 : Nat.Prime 150217 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (11, 1), (569, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p569 .nil)))) (by decide +kernel)
private theorem p19528211 : Nat.Prime 19528211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (150217, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p150217 .nil)))) (by decide +kernel)
private theorem p2968288073 : Nat.Prime 2968288073 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (19528211, 1)]) (.cons p2 (.cons p19 (.cons p19528211 .nil))) (by decide +kernel)
private theorem p4993 : Nat.Prime 4993 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p2968288571 : Nat.Prime 2968288571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (17, 1), (269, 1), (4993, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p269 (.cons p4993 .nil)))))) (by decide +kernel)
private theorem row13619 : Covered 13619 13620 :=
  one (certified_pair (j:=13619) (d:=249) p2968288073 p2968288571 (by decide +kernel))
private theorem p197441 : Nat.Prime 197441 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (617, 1)]) (.cons p2 (.cons p5 (.cons p617 .nil))) (by decide +kernel)
private theorem p2968722877 : Nat.Prime 2968722877 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (179, 1), (197441, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p179 (.cons p197441 .nil))))) (by decide +kernel)
private theorem p279541 : Nat.Prime 279541 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (1553, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1553 .nil)))) (by decide +kernel)
private theorem p32985839 : Nat.Prime 32985839 :=
  certified_prime (a:=29) (f:=[(2, 1), (59, 1), (279541, 1)]) (.cons p2 (.cons p59 (.cons p279541 .nil))) (by decide +kernel)
private theorem p2968725511 : Nat.Prime 2968725511 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (32985839, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p32985839 .nil)))) (by decide +kernel)
private theorem row13620 : Covered 13620 13621 :=
  one (certified_pair (j:=13620) (d:=1317) p2968722877 p2968725511 (by decide +kernel))
private theorem p1889 : Nat.Prime 1889 :=
  certified_prime (a:=3) (f:=[(2, 5), (59, 1)]) (.cons p2 (.cons p59 .nil)) (by decide +kernel)
private theorem p3779 : Nat.Prime 3779 :=
  certified_prime (a:=2) (f:=[(2, 1), (1889, 1)]) (.cons p2 (.cons p1889 .nil)) (by decide +kernel)
private theorem p7559 : Nat.Prime 7559 :=
  certified_prime (a:=13) (f:=[(2, 1), (3779, 1)]) (.cons p2 (.cons p3779 .nil)) (by decide +kernel)
private theorem p28057 : Nat.Prime 28057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (7, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p167 .nil)))) (by decide +kernel)
private theorem p2969160083 : Nat.Prime 2969160083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (7559, 1), (28057, 1)]) (.cons p2 (.cons p7 (.cons p7559 (.cons p28057 .nil)))) (by decide +kernel)
private theorem p2969160113 : Nat.Prime 2969160113 :=
  certified_prime (a:=3) (f:=[(2, 4), (151, 1), (739, 1), (1663, 1)]) (.cons p2 (.cons p151 (.cons p739 (.cons p1663 .nil)))) (by decide +kernel)
private theorem row13621 : Covered 13621 13622 :=
  one (certified_pair (j:=13621) (d:=15) p2969160083 p2969160113 (by decide +kernel))
private theorem p14249 : Nat.Prime 14249 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (137, 1)]) (.cons p2 (.cons p13 (.cons p137 .nil))) (by decide +kernel)
private theorem p28499 : Nat.Prime 28499 :=
  certified_prime (a:=2) (f:=[(2, 1), (14249, 1)]) (.cons p2 (.cons p14249 .nil)) (by decide +kernel)
private theorem p148479791 : Nat.Prime 148479791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (521, 1), (28499, 1)]) (.cons p2 (.cons p5 (.cons p521 (.cons p28499 .nil)))) (by decide +kernel)
private theorem p2969595821 : Nat.Prime 2969595821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (148479791, 1)]) (.cons p2 (.cons p5 (.cons p148479791 .nil))) (by decide +kernel)
private theorem p1213 : Nat.Prime 1213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p101 .nil))) (by decide +kernel)
private theorem p33083 : Nat.Prime 33083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (139, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p139 .nil)))) (by decide +kernel)
private theorem p2969596247 : Nat.Prime 2969596247 :=
  certified_prime (a:=5) (f:=[(2, 1), (37, 1), (1213, 1), (33083, 1)]) (.cons p2 (.cons p37 (.cons p1213 (.cons p33083 .nil)))) (by decide +kernel)
private theorem row13622 : Covered 13622 13623 :=
  one (certified_pair (j:=13622) (d:=213) p2969595821 p2969596247 (by decide +kernel))
private theorem p123751333 : Nat.Prime 123751333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (19, 1), (239, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p239 (.cons p757 .nil))))) (by decide +kernel)
private theorem p2970031993 : Nat.Prime 2970031993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (123751333, 1)]) (.cons p2 (.cons p3 (.cons p123751333 .nil))) (by decide +kernel)
private theorem p123289 : Nat.Prime 123289 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (11, 1), (467, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p467 .nil)))) (by decide +kernel)
private theorem p2970032011 : Nat.Prime 2970032011 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (73, 1), (123289, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p73 (.cons p123289 .nil)))))) (by decide +kernel)
private theorem row13623 : Covered 13623 13624 :=
  one (certified_pair (j:=13623) (d:=9) p2970031993 p2970032011 (by decide +kernel))
private theorem p60793 : Nat.Prime 60793 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (17, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 .nil)))) (by decide +kernel)
private theorem p2970467567 : Nat.Prime 2970467567 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (2221, 1), (60793, 1)]) (.cons p2 (.cons p11 (.cons p2221 (.cons p60793 .nil)))) (by decide +kernel)
private theorem p4597 : Nat.Prime 4597 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (383, 1)]) (.cons p2 (.cons p3 (.cons p383 .nil))) (by decide +kernel)
private theorem p27583 : Nat.Prime 27583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4597, 1)]) (.cons p2 (.cons p3 (.cons p4597 .nil))) (by decide +kernel)
private theorem p2970468437 : Nat.Prime 2970468437 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (109, 1), (27583, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p109 (.cons p27583 .nil))))) (by decide +kernel)
private theorem row13624 : Covered 13624 13625 :=
  one (certified_pair (j:=13624) (d:=435) p2970467567 p2970468437 (by decide +kernel))
private theorem p503543 : Nat.Prime 503543 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (107, 1), (181, 1)]) (.cons p2 (.cons p13 (.cons p107 (.cons p181 .nil)))) (by decide +kernel)
private theorem p2970903701 : Nat.Prime 2970903701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (59, 1), (503543, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p503543 .nil)))) (by decide +kernel)
private theorem p61637 : Nat.Prime 61637 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (811, 1)]) (.cons p2 (.cons p19 (.cons p811 .nil))) (by decide +kernel)
private theorem p3081851 : Nat.Prime 3081851 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (61637, 1)]) (.cons p2 (.cons p5 (.cons p61637 .nil))) (by decide +kernel)
private theorem p1485452183 : Nat.Prime 1485452183 :=
  certified_prime (a:=5) (f:=[(2, 1), (241, 1), (3081851, 1)]) (.cons p2 (.cons p241 (.cons p3081851 .nil))) (by decide +kernel)
private theorem p2970904367 : Nat.Prime 2970904367 :=
  certified_prime (a:=5) (f:=[(2, 1), (1485452183, 1)]) (.cons p2 (.cons p1485452183 .nil)) (by decide +kernel)
private theorem row13625 : Covered 13625 13626 :=
  one (certified_pair (j:=13625) (d:=333) p2970903701 p2970904367 (by decide +kernel))
private theorem p64499 : Nat.Prime 64499 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (271, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p271 .nil)))) (by decide +kernel)
private theorem p2971339933 : Nat.Prime 2971339933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (349, 1), (64499, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p349 (.cons p64499 .nil))))) (by decide +kernel)
private theorem p15006769 : Nat.Prime 15006769 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (7, 1), (59, 1), (757, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p757 .nil))))) (by decide +kernel)
private theorem p2971340263 : Nat.Prime 2971340263 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (11, 1), (15006769, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p15006769 .nil)))) (by decide +kernel)
private theorem row13626 : Covered 13626 13627 :=
  one (certified_pair (j:=13626) (d:=165) p2971339933 p2971340263 (by decide +kernel))
private theorem p1485887999 : Nat.Prime 1485887999 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (23, 2), (313, 1), (641, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p313 (.cons p641 .nil))))) (by decide +kernel)
private theorem p2971775999 : Nat.Prime 2971775999 :=
  certified_prime (a:=11) (f:=[(2, 1), (1485887999, 1)]) (.cons p2 (.cons p1485887999 .nil)) (by decide +kernel)
private theorem p95617 : Nat.Prime 95617 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p106134871 : Nat.Prime 106134871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (95617, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p95617 .nil))))) (by decide +kernel)
private theorem p2971776389 : Nat.Prime 2971776389 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (106134871, 1)]) (.cons p2 (.cons p7 (.cons p106134871 .nil))) (by decide +kernel)
private theorem row13627 : Covered 13627 13628 :=
  one (certified_pair (j:=13627) (d:=195) p2971775999 p2971776389 (by decide +kernel))
private theorem p49369 : Nat.Prime 49369 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (11, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 .nil)))) (by decide +kernel)
private theorem p8590207 : Nat.Prime 8590207 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (29, 1), (49369, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p49369 .nil)))) (by decide +kernel)
private theorem p2972211623 : Nat.Prime 2972211623 :=
  certified_prime (a:=5) (f:=[(2, 1), (173, 1), (8590207, 1)]) (.cons p2 (.cons p173 (.cons p8590207 .nil))) (by decide +kernel)
private theorem p7433 : Nat.Prime 7433 :=
  certified_prime (a:=3) (f:=[(2, 3), (929, 1)]) (.cons p2 (.cons p929 .nil)) (by decide +kernel)
private theorem p14867 : Nat.Prime 14867 :=
  certified_prime (a:=2) (f:=[(2, 1), (7433, 1)]) (.cons p2 (.cons p7433 .nil)) (by decide +kernel)
private theorem p1248829 : Nat.Prime 1248829 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (14867, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p14867 .nil)))) (by decide +kernel)
private theorem p2972213021 : Nat.Prime 2972213021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (17, 1), (1248829, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p1248829 .nil))))) (by decide +kernel)
private theorem row13628 : Covered 13628 13629 :=
  one (certified_pair (j:=13628) (d:=699) p2972211623 p2972213021 (by decide +kernel))
private theorem p146407 : Nat.Prime 146407 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (1877, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p1877 .nil)))) (by decide +kernel)
private theorem p5270653 : Nat.Prime 5270653 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (146407, 1)]) (.cons p2 (.cons p3 (.cons p146407 .nil))) (by decide +kernel)
private theorem p2972648293 : Nat.Prime 2972648293 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (47, 1), (5270653, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p5270653 .nil)))) (by decide +kernel)
private theorem p69341 : Nat.Prime 69341 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (3467, 1)]) (.cons p2 (.cons p5 (.cons p3467 .nil))) (by decide +kernel)
private theorem p2972648671 : Nat.Prime 2972648671 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (1429, 1), (69341, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1429 (.cons p69341 .nil))))) (by decide +kernel)
private theorem row13629 : Covered 13629 13630 :=
  one (certified_pair (j:=13629) (d:=189) p2972648293 p2972648671 (by decide +kernel))
private theorem p1949 : Nat.Prime 1949 :=
  certified_prime (a:=2) (f:=[(2, 2), (487, 1)]) (.cons p2 (.cons p487 .nil)) (by decide +kernel)
private theorem p1637161 : Nat.Prime 1637161 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (1949, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p1949 .nil))))) (by decide +kernel)
private theorem p2973084377 : Nat.Prime 2973084377 :=
  certified_prime (a:=3) (f:=[(2, 3), (227, 1), (1637161, 1)]) (.cons p2 (.cons p227 (.cons p1637161 .nil))) (by decide +kernel)
private theorem p24677 : Nat.Prime 24677 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (199, 1)]) (.cons p2 (.cons p31 (.cons p199 .nil))) (by decide +kernel)
private theorem p297308497 : Nat.Prime 297308497 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (251, 1), (24677, 1)]) (.cons p2 (.cons p3 (.cons p251 (.cons p24677 .nil)))) (by decide +kernel)
private theorem p2973084971 : Nat.Prime 2973084971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (297308497, 1)]) (.cons p2 (.cons p5 (.cons p297308497 .nil))) (by decide +kernel)
private theorem row13630 : Covered 13630 13631 :=
  one (certified_pair (j:=13630) (d:=297) p2973084377 p2973084971 (by decide +kernel))
private theorem p3299 : Nat.Prime 3299 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (97, 1)]) (.cons p2 (.cons p17 (.cons p97 .nil))) (by decide +kernel)
private theorem p46187 : Nat.Prime 46187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (3299, 1)]) (.cons p2 (.cons p7 (.cons p3299 .nil))) (by decide +kernel)
private theorem p51267571 : Nat.Prime 51267571 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (37, 1), (46187, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p46187 .nil))))) (by decide +kernel)
private theorem p2973519119 : Nat.Prime 2973519119 :=
  certified_prime (a:=7) (f:=[(2, 1), (29, 1), (51267571, 1)]) (.cons p2 (.cons p29 (.cons p51267571 .nil))) (by decide +kernel)
private theorem p138587 : Nat.Prime 138587 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (19, 1), (521, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p521 .nil)))) (by decide +kernel)
private theorem p743380669 : Nat.Prime 743380669 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (149, 1), (138587, 1)]) (.cons p2 (.cons p3 (.cons p149 (.cons p138587 .nil)))) (by decide +kernel)
private theorem p2973522677 : Nat.Prime 2973522677 :=
  certified_prime (a:=2) (f:=[(2, 2), (743380669, 1)]) (.cons p2 (.cons p743380669 .nil)) (by decide +kernel)
private theorem row13631 : Covered 13631 13632 :=
  one (certified_pair (j:=13631) (d:=1779) p2973519119 p2973522677 (by decide +kernel))
private theorem p728911 : Nat.Prime 728911 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (13, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p89 .nil)))))) (by decide +kernel)
private theorem p99131897 : Nat.Prime 99131897 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (728911, 1)]) (.cons p2 (.cons p17 (.cons p728911 .nil))) (by decide +kernel)
private theorem p2973956911 : Nat.Prime 2973956911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (99131897, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p99131897 .nil)))) (by decide +kernel)
private theorem p2985901 : Nat.Prime 2985901 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 2), (37, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p37 (.cons p269 .nil))))) (by decide +kernel)
private theorem p2973957397 : Nat.Prime 2973957397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (83, 1), (2985901, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p2985901 .nil)))) (by decide +kernel)
private theorem row13632 : Covered 13632 13633 :=
  one (certified_pair (j:=13632) (d:=243) p2973956911 p2973957397 (by decide +kernel))
private theorem p280603 : Nat.Prime 280603 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (17, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 (.cons p131 .nil))))) (by decide +kernel)
private theorem p2806031 : Nat.Prime 2806031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (280603, 1)]) (.cons p2 (.cons p5 (.cons p280603 .nil))) (by decide +kernel)
private theorem p5612063 : Nat.Prime 5612063 :=
  certified_prime (a:=5) (f:=[(2, 1), (2806031, 1)]) (.cons p2 (.cons p2806031 .nil)) (by decide +kernel)
private theorem p2974393391 : Nat.Prime 2974393391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (53, 1), (5612063, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p5612063 .nil)))) (by decide +kernel)
private theorem p22549 : Nat.Prime 22549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1879, 1)]) (.cons p2 (.cons p3 (.cons p1879 .nil))) (by decide +kernel)
private theorem p2974393493 : Nat.Prime 2974393493 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (673, 1), (22549, 1)]) (.cons p2 (.cons p7 (.cons p673 (.cons p22549 .nil)))) (by decide +kernel)
private theorem row13633 : Covered 13633 13634 :=
  one (certified_pair (j:=13633) (d:=51) p2974393391 p2974393493 (by decide +kernel))
private theorem p142897 : Nat.Prime 142897 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (13, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p229 .nil)))) (by decide +kernel)
private theorem p2974829747 : Nat.Prime 2974829747 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (1487, 1), (142897, 1)]) (.cons p2 (.cons p7 (.cons p1487 (.cons p142897 .nil)))) (by decide +kernel)
private theorem p185926861 : Nat.Prime 185926861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5, 1), (7, 1), (101, 1), (487, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p101 (.cons p487 .nil)))))) (by decide +kernel)
private theorem p2974829777 : Nat.Prime 2974829777 :=
  certified_prime (a:=3) (f:=[(2, 4), (185926861, 1)]) (.cons p2 (.cons p185926861 .nil)) (by decide +kernel)
private theorem row13634 : Covered 13634 13635 :=
  one (certified_pair (j:=13634) (d:=15) p2974829747 p2974829777 (by decide +kernel))
private theorem p39293 : Nat.Prime 39293 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (47, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p47 .nil)))) (by decide +kernel)
private theorem p2975265961 : Nat.Prime 2975265961 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (631, 1), (39293, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p631 (.cons p39293 .nil))))) (by decide +kernel)
private theorem p223469 : Nat.Prime 223469 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (23, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p347 .nil)))) (by decide +kernel)
private theorem p2975266267 : Nat.Prime 2975266267 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (317, 1), (223469, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p317 (.cons p223469 .nil))))) (by decide +kernel)
private theorem row13635 : Covered 13635 13636 :=
  one (certified_pair (j:=13635) (d:=153) p2975265961 p2975266267 (by decide +kernel))
private theorem p7741 : Nat.Prime 7741 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (43, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p43 .nil)))) (by decide +kernel)
private theorem p743925583 : Nat.Prime 743925583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (281, 1), (7741, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p281 (.cons p7741 .nil))))) (by decide +kernel)
private theorem p2975702333 : Nat.Prime 2975702333 :=
  certified_prime (a:=2) (f:=[(2, 2), (743925583, 1)]) (.cons p2 (.cons p743925583 .nil)) (by decide +kernel)
private theorem p751 : Nat.Prime 751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p4507 : Nat.Prime 4507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (751, 1)]) (.cons p2 (.cons p3 (.cons p751 .nil))) (by decide +kernel)
private theorem p3542503 : Nat.Prime 3542503 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (131, 1), (4507, 1)]) (.cons p2 (.cons p3 (.cons p131 (.cons p4507 .nil)))) (by decide +kernel)
private theorem p21255019 : Nat.Prime 21255019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3542503, 1)]) (.cons p2 (.cons p3 (.cons p3542503 .nil))) (by decide +kernel)
private theorem p1487851331 : Nat.Prime 1487851331 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (21255019, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p21255019 .nil)))) (by decide +kernel)
private theorem p2975702663 : Nat.Prime 2975702663 :=
  certified_prime (a:=5) (f:=[(2, 1), (1487851331, 1)]) (.cons p2 (.cons p1487851331 .nil)) (by decide +kernel)
private theorem row13636 : Covered 13636 13637 :=
  one (certified_pair (j:=13636) (d:=165) p2975702333 p2975702663 (by decide +kernel))
private theorem p2038451 : Nat.Prime 2038451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (59, 1), (691, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p691 .nil)))) (by decide +kernel)
private theorem p2976138461 : Nat.Prime 2976138461 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (73, 1), (2038451, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p2038451 .nil)))) (by decide +kernel)
private theorem p324977 : Nat.Prime 324977 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (1069, 1)]) (.cons p2 (.cons p19 (.cons p1069 .nil))) (by decide +kernel)
private theorem p2976139367 : Nat.Prime 2976139367 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (241, 1), (324977, 1)]) (.cons p2 (.cons p19 (.cons p241 (.cons p324977 .nil)))) (by decide +kernel)
private theorem row13637 : Covered 13637 13638 :=
  one (certified_pair (j:=13637) (d:=453) p2976138461 p2976139367 (by decide +kernel))
private theorem p154067 : Nat.Prime 154067 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (47, 1), (149, 1)]) (.cons p2 (.cons p11 (.cons p47 (.cons p149 .nil)))) (by decide +kernel)
private theorem p2976574441 : Nat.Prime 2976574441 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (23, 1), (154067, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p154067 .nil)))))) (by decide +kernel)
private theorem p1759 : Nat.Prime 1759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (293, 1)]) (.cons p2 (.cons p3 (.cons p293 .nil))) (by decide +kernel)
private theorem p3917 : Nat.Prime 3917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p89 .nil))) (by decide +kernel)
private theorem p31337 : Nat.Prime 31337 :=
  certified_prime (a:=3) (f:=[(2, 3), (3917, 1)]) (.cons p2 (.cons p3917 .nil)) (by decide +kernel)
private theorem p2976576283 : Nat.Prime 2976576283 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (1759, 1), (31337, 1)]) (.cons p2 (.cons p3 (.cons p1759 (.cons p31337 .nil)))) (by decide +kernel)
private theorem row13638 : Covered 13638 13639 :=
  one (certified_pair (j:=13638) (d:=921) p2976574441 p2976576283 (by decide +kernel))
private theorem p42967 : Nat.Prime 42967 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (11, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p31 .nil))))) (by decide +kernel)
private theorem p2977011563 : Nat.Prime 2977011563 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 3), (101, 1), (42967, 1)]) (.cons p2 (.cons p7 (.cons p101 (.cons p42967 .nil)))) (by decide +kernel)
private theorem p2977012121 : Nat.Prime 2977012121 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 2), (43, 1), (53, 1), (113, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p43 (.cons p53 (.cons p113 .nil)))))) (by decide +kernel)
private theorem row13639 : Covered 13639 13640 :=
  one (certified_pair (j:=13639) (d:=279) p2977011563 p2977012121 (by decide +kernel))
private theorem p325333 : Nat.Prime 325333 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (7, 1), (1291, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1291 .nil)))) (by decide +kernel)
private theorem p5205329 : Nat.Prime 5205329 :=
  certified_prime (a:=3) (f:=[(2, 4), (325333, 1)]) (.cons p2 (.cons p325333 .nil)) (by decide +kernel)
private theorem p2977448189 : Nat.Prime 2977448189 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (5205329, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p5205329 .nil)))) (by decide +kernel)
private theorem p2977448519 : Nat.Prime 2977448519 :=
  certified_prime (a:=11) (f:=[(2, 1), (11, 1), (73, 1), (691, 1), (2683, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p691 (.cons p2683 .nil))))) (by decide +kernel)
private theorem row13640 : Covered 13640 13641 :=
  one (certified_pair (j:=13640) (d:=165) p2977448189 p2977448519 (by decide +kernel))
private theorem p6893251 : Nat.Prime 6893251 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 3), (7, 1), (13, 1), (101, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p101 .nil)))))) (by decide +kernel)
private theorem p2977884433 : Nat.Prime 2977884433 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 3), (6893251, 1)]) (.cons p2 (.cons p3 (.cons p6893251 .nil))) (by decide +kernel)
private theorem p3221 : Nat.Prime 3221 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (7, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p23 .nil)))) (by decide +kernel)
private theorem p154087 : Nat.Prime 154087 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (61, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p421 .nil)))) (by decide +kernel)
private theorem p2977885363 : Nat.Prime 2977885363 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (3221, 1), (154087, 1)]) (.cons p2 (.cons p3 (.cons p3221 (.cons p154087 .nil)))) (by decide +kernel)
private theorem row13641 : Covered 13641 13642 :=
  one (certified_pair (j:=13641) (d:=465) p2977884433 p2977885363 (by decide +kernel))
private theorem p1153 : Nat.Prime 1153 :=
  certified_prime (a:=5) (f:=[(2, 7), (3, 2)]) (.cons p2 (.cons p3 .nil)) (by decide +kernel)
private theorem p2978321219 : Nat.Prime 2978321219 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (61, 1), (683, 1), (1153, 1)]) (.cons p2 (.cons p31 (.cons p61 (.cons p683 (.cons p1153 .nil))))) (by decide +kernel)
private theorem p3907 : Nat.Prime 3907 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p2978321729 : Nat.Prime 2978321729 :=
  certified_prime (a:=3) (f:=[(2, 6), (43, 1), (277, 1), (3907, 1)]) (.cons p2 (.cons p43 (.cons p277 (.cons p3907 .nil)))) (by decide +kernel)
private theorem row13642 : Covered 13642 13643 :=
  one (certified_pair (j:=13642) (d:=255) p2978321219 p2978321729 (by decide +kernel))
private theorem p7797793 : Nat.Prime 7797793 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (43, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p43 (.cons p1889 .nil)))) (by decide +kernel)
private theorem p2978756927 : Nat.Prime 2978756927 :=
  certified_prime (a:=5) (f:=[(2, 1), (191, 1), (7797793, 1)]) (.cons p2 (.cons p191 (.cons p7797793 .nil))) (by decide +kernel)
private theorem p15731 : Nat.Prime 15731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 2), (13, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 .nil)))) (by decide +kernel)
private theorem p23669 : Nat.Prime 23669 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (97, 1)]) (.cons p2 (.cons p61 (.cons p97 .nil))) (by decide +kernel)
private theorem p47339 : Nat.Prime 47339 :=
  certified_prime (a:=2) (f:=[(2, 1), (23669, 1)]) (.cons p2 (.cons p23669 .nil)) (by decide +kernel)
private theorem p2978759237 : Nat.Prime 2978759237 :=
  certified_prime (a:=2) (f:=[(2, 2), (15731, 1), (47339, 1)]) (.cons p2 (.cons p15731 (.cons p47339 .nil))) (by decide +kernel)
private theorem row13643 : Covered 13643 13644 :=
  one (certified_pair (j:=13643) (d:=1155) p2978756927 p2978759237 (by decide +kernel))
private theorem p2273 : Nat.Prime 2273 :=
  certified_prime (a:=3) (f:=[(2, 5), (71, 1)]) (.cons p2 (.cons p71 .nil)) (by decide +kernel)
private theorem p4547 : Nat.Prime 4547 :=
  certified_prime (a:=2) (f:=[(2, 1), (2273, 1)]) (.cons p2 (.cons p2273 .nil)) (by decide +kernel)
private theorem p70933201 : Nat.Prime 70933201 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (5, 2), (13, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p4547 .nil))))) (by decide +kernel)
private theorem p2979194443 : Nat.Prime 2979194443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (70933201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p70933201 .nil)))) (by decide +kernel)
private theorem p198613 : Nat.Prime 198613 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (613, 1)]) (.cons p2 (.cons p3 (.cons p613 .nil))) (by decide +kernel)
private theorem p2979195001 : Nat.Prime 2979195001 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 4), (198613, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p198613 .nil)))) (by decide +kernel)
private theorem row13644 : Covered 13644 13645 :=
  one (certified_pair (j:=13644) (d:=279) p2979194443 p2979195001 (by decide +kernel))
private theorem p66751 : Nat.Prime 66751 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 3), (89, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p89 .nil)))) (by decide +kernel)
private theorem p2979631139 : Nat.Prime 2979631139 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (2029, 1), (66751, 1)]) (.cons p2 (.cons p11 (.cons p2029 (.cons p66751 .nil)))) (by decide +kernel)
private theorem p2297 : Nat.Prime 2297 :=
  certified_prime (a:=5) (f:=[(2, 3), (7, 1), (41, 1)]) (.cons p2 (.cons p7 (.cons p41 .nil))) (by decide +kernel)
private theorem p5791 : Nat.Prime 5791 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p193 .nil)))) (by decide +kernel)
private theorem p2979631649 : Nat.Prime 2979631649 :=
  certified_prime (a:=3) (f:=[(2, 5), (7, 1), (2297, 1), (5791, 1)]) (.cons p2 (.cons p7 (.cons p2297 (.cons p5791 .nil)))) (by decide +kernel)
private theorem row13645 : Covered 13645 13646 :=
  one (certified_pair (j:=13645) (d:=255) p2979631139 p2979631649 (by decide +kernel))
private theorem p607681 : Nat.Prime 607681 :=
  certified_prime (a:=22) (f:=[(2, 6), (3, 2), (5, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p211 .nil)))) (by decide +kernel)
private theorem p1490033813 : Nat.Prime 1490033813 :=
  certified_prime (a:=2) (f:=[(2, 2), (613, 1), (607681, 1)]) (.cons p2 (.cons p613 (.cons p607681 .nil))) (by decide +kernel)
private theorem p2980067627 : Nat.Prime 2980067627 :=
  certified_prime (a:=2) (f:=[(2, 1), (1490033813, 1)]) (.cons p2 (.cons p1490033813 .nil)) (by decide +kernel)
private theorem p10313 : Nat.Prime 10313 :=
  certified_prime (a:=3) (f:=[(2, 3), (1289, 1)]) (.cons p2 (.cons p1289 .nil)) (by decide +kernel)
private theorem p123757 : Nat.Prime 123757 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (10313, 1)]) (.cons p2 (.cons p3 (.cons p10313 .nil))) (by decide +kernel)
private theorem p372508571 : Nat.Prime 372508571 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43, 1), (123757, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 (.cons p123757 .nil))))) (by decide +kernel)
private theorem p2980068569 : Nat.Prime 2980068569 :=
  certified_prime (a:=3) (f:=[(2, 3), (372508571, 1)]) (.cons p2 (.cons p372508571 .nil)) (by decide +kernel)
private theorem row13646 : Covered 13646 13647 :=
  one (certified_pair (j:=13646) (d:=471) p2980067627 p2980068569 (by decide +kernel))
private theorem p4549 : Nat.Prime 4549 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (379, 1)]) (.cons p2 (.cons p3 (.cons p379 .nil))) (by decide +kernel)
private theorem p2980504801 : Nat.Prime 2980504801 :=
  certified_prime (a:=17) (f:=[(2, 5), (3, 2), (5, 2), (7, 1), (13, 1), (4549, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p13 (.cons p4549 .nil)))))) (by decide +kernel)
private theorem p1279 : Nat.Prime 1279 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p71 .nil))) (by decide +kernel)
private theorem p6473 : Nat.Prime 6473 :=
  certified_prime (a:=3) (f:=[(2, 3), (809, 1)]) (.cons p2 (.cons p809 .nil)) (by decide +kernel)
private theorem p38839 : Nat.Prime 38839 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (6473, 1)]) (.cons p2 (.cons p3 (.cons p6473 .nil))) (by decide +kernel)
private theorem p496750811 : Nat.Prime 496750811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (1279, 1), (38839, 1)]) (.cons p2 (.cons p5 (.cons p1279 (.cons p38839 .nil)))) (by decide +kernel)
private theorem p2980504867 : Nat.Prime 2980504867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (496750811, 1)]) (.cons p2 (.cons p3 (.cons p496750811 .nil))) (by decide +kernel)
private theorem row13647 : Covered 13647 13648 :=
  one (certified_pair (j:=13647) (d:=33) p2980504801 p2980504867 (by decide +kernel))
private theorem p2729 : Nat.Prime 2729 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p31 .nil))) (by decide +kernel)
private theorem p3413 : Nat.Prime 3413 :=
  certified_prime (a:=2) (f:=[(2, 2), (853, 1)]) (.cons p2 (.cons p853 .nil)) (by decide +kernel)
private theorem p6827 : Nat.Prime 6827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3413, 1)]) (.cons p2 (.cons p3413 .nil)) (by decide +kernel)
private theorem p2980941281 : Nat.Prime 2980941281 :=
  certified_prime (a:=6) (f:=[(2, 5), (5, 1), (2729, 1), (6827, 1)]) (.cons p2 (.cons p5 (.cons p2729 (.cons p6827 .nil)))) (by decide +kernel)
private theorem p212924423 : Nat.Prime 212924423 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (2239, 1), (2797, 1)]) (.cons p2 (.cons p17 (.cons p2239 (.cons p2797 .nil)))) (by decide +kernel)
private theorem p2980941923 : Nat.Prime 2980941923 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (212924423, 1)]) (.cons p2 (.cons p7 (.cons p212924423 .nil))) (by decide +kernel)
private theorem row13648 : Covered 13648 13649 :=
  one (certified_pair (j:=13648) (d:=321) p2980941281 p2980941923 (by decide +kernel))
private theorem p57334187 : Nat.Prime 57334187 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (13, 1), (211, 1), (1493, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p211 (.cons p1493 .nil))))) (by decide +kernel)
private theorem p1490688863 : Nat.Prime 1490688863 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (57334187, 1)]) (.cons p2 (.cons p13 (.cons p57334187 .nil))) (by decide +kernel)
private theorem p2981377727 : Nat.Prime 2981377727 :=
  certified_prime (a:=5) (f:=[(2, 1), (1490688863, 1)]) (.cons p2 (.cons p1490688863 .nil)) (by decide +kernel)
private theorem p122509 : Nat.Prime 122509 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 2), (41, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p83 .nil)))) (by decide +kernel)
private theorem p57334213 : Nat.Prime 57334213 :=
  certified_prime (a:=19) (f:=[(2, 2), (3, 2), (13, 1), (122509, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p122509 .nil)))) (by decide +kernel)
private theorem p2981379077 : Nat.Prime 2981379077 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (57334213, 1)]) (.cons p2 (.cons p13 (.cons p57334213 .nil))) (by decide +kernel)
private theorem row13649 : Covered 13649 13650 :=
  one (certified_pair (j:=13649) (d:=675) p2981377727 p2981379077 (by decide +kernel))
private theorem p3681253 : Nat.Prime 3681253 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 2), (293, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p293 (.cons p349 .nil)))) (by decide +kernel)
private theorem p2981814931 : Nat.Prime 2981814931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (5, 1), (3681253, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3681253 .nil)))) (by decide +kernel)
private theorem p1447 : Nat.Prime 1447 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (241, 1)]) (.cons p2 (.cons p3 (.cons p241 .nil))) (by decide +kernel)
private theorem p6133 : Nat.Prime 6133 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p2981815537 : Nat.Prime 2981815537 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (1447, 1), (6133, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1447 (.cons p6133 .nil))))) (by decide +kernel)
private theorem row13650 : Covered 13650 13651 :=
  one (certified_pair (j:=13650) (d:=303) p2981814931 p2981815537 (by decide +kernel))
private theorem p1527793 : Nat.Prime 1527793 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 1), (4547, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p4547 .nil)))) (by decide +kernel)
private theorem p1491125969 : Nat.Prime 1491125969 :=
  certified_prime (a:=3) (f:=[(2, 4), (61, 1), (1527793, 1)]) (.cons p2 (.cons p61 (.cons p1527793 .nil))) (by decide +kernel)
private theorem p2982251939 : Nat.Prime 2982251939 :=
  certified_prime (a:=2) (f:=[(2, 1), (1491125969, 1)]) (.cons p2 (.cons p1491125969 .nil)) (by decide +kernel)
private theorem p10789 : Nat.Prime 10789 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p31 .nil)))) (by decide +kernel)
private theorem p93195383 : Nat.Prime 93195383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (617, 1), (10789, 1)]) (.cons p2 (.cons p7 (.cons p617 (.cons p10789 .nil)))) (by decide +kernel)
private theorem p2982252257 : Nat.Prime 2982252257 :=
  certified_prime (a:=3) (f:=[(2, 5), (93195383, 1)]) (.cons p2 (.cons p93195383 .nil)) (by decide +kernel)
private theorem row13651 : Covered 13651 13652 :=
  one (certified_pair (j:=13651) (d:=159) p2982251939 p2982252257 (by decide +kernel))
private theorem p196307 : Nat.Prime 196307 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (8923, 1)]) (.cons p2 (.cons p11 (.cons p8923 .nil))) (by decide +kernel)
private theorem p2982688559 : Nat.Prime 2982688559 :=
  certified_prime (a:=7) (f:=[(2, 1), (71, 1), (107, 1), (196307, 1)]) (.cons p2 (.cons p71 (.cons p107 (.cons p196307 .nil)))) (by decide +kernel)
private theorem p394327 : Nat.Prime 394327 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (1153, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1153 .nil)))) (by decide +kernel)
private theorem p2982689429 : Nat.Prime 2982689429 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (61, 1), (394327, 1)]) (.cons p2 (.cons p31 (.cons p61 (.cons p394327 .nil)))) (by decide +kernel)
private theorem row13652 : Covered 13652 13653 :=
  one (certified_pair (j:=13652) (d:=435) p2982688559 p2982689429 (by decide +kernel))
private theorem p29989 : Nat.Prime 29989 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (7, 2), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p2983125787 : Nat.Prime 2983125787 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (281, 1), (29989, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p281 (.cons p29989 .nil))))) (by decide +kernel)
private theorem p15541 : Nat.Prime 15541 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p37 .nil))))) (by decide +kernel)
private theorem p124296919 : Nat.Prime 124296919 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (31, 1), (43, 1), (15541, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p43 (.cons p15541 .nil))))) (by decide +kernel)
private theorem p2983126057 : Nat.Prime 2983126057 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (124296919, 1)]) (.cons p2 (.cons p3 (.cons p124296919 .nil))) (by decide +kernel)
private theorem row13653 : Covered 13653 13654 :=
  one (certified_pair (j:=13653) (d:=135) p2983125787 p2983126057 (by decide +kernel))
private theorem p17851 : Nat.Prime 17851 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 .nil))))) (by decide +kernel)
private theorem p214213 : Nat.Prime 214213 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17851, 1)]) (.cons p2 (.cons p3 (.cons p17851 .nil))) (by decide +kernel)
private theorem p856853 : Nat.Prime 856853 :=
  certified_prime (a:=2) (f:=[(2, 2), (214213, 1)]) (.cons p2 (.cons p214213 .nil)) (by decide +kernel)
private theorem p2983562147 : Nat.Prime 2983562147 :=
  certified_prime (a:=2) (f:=[(2, 1), (1741, 1), (856853, 1)]) (.cons p2 (.cons p1741 (.cons p856853 .nil))) (by decide +kernel)
private theorem p7691 : Nat.Prime 7691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (769, 1)]) (.cons p2 (.cons p5 (.cons p769 .nil))) (by decide +kernel)
private theorem p15383 : Nat.Prime 15383 :=
  certified_prime (a:=5) (f:=[(2, 1), (7691, 1)]) (.cons p2 (.cons p7691 .nil)) (by decide +kernel)
private theorem p2983563617 : Nat.Prime 2983563617 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (19, 1), (29, 1), (15383, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p29 (.cons p15383 .nil))))) (by decide +kernel)
private theorem row13654 : Covered 13654 13655 :=
  one (certified_pair (j:=13654) (d:=735) p2983562147 p2983563617 (by decide +kernel))
private theorem p20261 : Nat.Prime 20261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p1013 .nil))) (by decide +kernel)
private theorem p2983999559 : Nat.Prime 2983999559 :=
  certified_prime (a:=7) (f:=[(2, 1), (211, 1), (349, 1), (20261, 1)]) (.cons p2 (.cons p211 (.cons p349 (.cons p20261 .nil)))) (by decide +kernel)
private theorem p3727 : Nat.Prime 3727 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p2984000189 : Nat.Prime 2984000189 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (89, 1), (173, 1), (3727, 1)]) (.cons p2 (.cons p13 (.cons p89 (.cons p173 (.cons p3727 .nil))))) (by decide +kernel)
private theorem row13655 : Covered 13655 13656 :=
  one (certified_pair (j:=13655) (d:=315) p2983999559 p2984000189 (by decide +kernel))
private theorem p1097 : Nat.Prime 1097 :=
  certified_prime (a:=3) (f:=[(2, 3), (137, 1)]) (.cons p2 (.cons p137 .nil)) (by decide +kernel)
private theorem p62175767 : Nat.Prime 62175767 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (1097, 1), (1667, 1)]) (.cons p2 (.cons p17 (.cons p1097 (.cons p1667 .nil)))) (by decide +kernel)
private theorem p2984436817 : Nat.Prime 2984436817 :=
  certified_prime (a:=5) (f:=[(2, 4), (3, 1), (62175767, 1)]) (.cons p2 (.cons p3 (.cons p62175767 .nil))) (by decide +kernel)
private theorem p497406163 : Nat.Prime 497406163 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (17, 1), (193, 1), (2297, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p193 (.cons p2297 .nil)))))) (by decide +kernel)
private theorem p2984436979 : Nat.Prime 2984436979 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (497406163, 1)]) (.cons p2 (.cons p3 (.cons p497406163 .nil))) (by decide +kernel)
private theorem row13656 : Covered 13656 13657 :=
  one (certified_pair (j:=13656) (d:=81) p2984436817 p2984436979 (by decide +kernel))
private theorem p1283 : Nat.Prime 1283 :=
  certified_prime (a:=2) (f:=[(2, 1), (641, 1)]) (.cons p2 (.cons p641 .nil)) (by decide +kernel)
private theorem p2237 : Nat.Prime 2237 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (43, 1)]) (.cons p2 (.cons p13 (.cons p43 .nil))) (by decide +kernel)
private theorem p149243693 : Nat.Prime 149243693 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (1283, 1), (2237, 1)]) (.cons p2 (.cons p13 (.cons p1283 (.cons p2237 .nil)))) (by decide +kernel)
private theorem p2984873861 : Nat.Prime 2984873861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (149243693, 1)]) (.cons p2 (.cons p5 (.cons p149243693 .nil))) (by decide +kernel)
private theorem p2984874047 : Nat.Prime 2984874047 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (11, 1), (19, 1), (41, 1), (139, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p19 (.cons p41 (.cons p139 (.cons p179 .nil))))))) (by decide +kernel)
private theorem row13657 : Covered 13657 13658 :=
  one (certified_pair (j:=13657) (d:=93) p2984873861 p2984874047 (by decide +kernel))
private theorem p3989 : Nat.Prime 3989 :=
  certified_prime (a:=2) (f:=[(2, 2), (997, 1)]) (.cons p2 (.cons p997 .nil)) (by decide +kernel)
private theorem p414857 : Nat.Prime 414857 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (3989, 1)]) (.cons p2 (.cons p13 (.cons p3989 .nil))) (by decide +kernel)
private theorem p2985310973 : Nat.Prime 2985310973 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (257, 1), (414857, 1)]) (.cons p2 (.cons p7 (.cons p257 (.cons p414857 .nil)))) (by decide +kernel)
private theorem p231599 : Nat.Prime 231599 :=
  certified_prime (a:=7) (f:=[(2, 1), (43, 1), (2693, 1)]) (.cons p2 (.cons p43 (.cons p2693 .nil))) (by decide +kernel)
private theorem p2985311111 : Nat.Prime 2985311111 :=
  certified_prime (a:=23) (f:=[(2, 1), (5, 1), (1289, 1), (231599, 1)]) (.cons p2 (.cons p5 (.cons p1289 (.cons p231599 .nil)))) (by decide +kernel)
private theorem row13658 : Covered 13658 13659 :=
  one (certified_pair (j:=13658) (d:=69) p2985310973 p2985311111 (by decide +kernel))
private theorem p20563 : Nat.Prime 20563 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p149 .nil)))) (by decide +kernel)
private theorem p2985747601 : Nat.Prime 2985747601 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 2), (11, 2), (20563, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p20563 .nil))))) (by decide +kernel)
private theorem p8803 : Nat.Prime 8803 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (163, 1)]) (.cons p2 (.cons p3 (.cons p163 .nil))) (by decide +kernel)
private theorem p2985748723 : Nat.Prime 2985748723 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (11, 1), (571, 1), (8803, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p571 (.cons p8803 .nil))))) (by decide +kernel)
private theorem row13659 : Covered 13659 13660 :=
  one (certified_pair (j:=13659) (d:=561) p2985747601 p2985748723 (by decide +kernel))
private theorem p464993 : Nat.Prime 464993 :=
  certified_prime (a:=3) (f:=[(2, 5), (11, 1), (1321, 1)]) (.cons p2 (.cons p11 (.cons p1321 .nil))) (by decide +kernel)
private theorem p2986185047 : Nat.Prime 2986185047 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (19, 1), (464993, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p464993 .nil)))) (by decide +kernel)
private theorem p25423 : Nat.Prime 25423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (19, 1), (223, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p223 .nil)))) (by decide +kernel)
private theorem p2986185581 : Nat.Prime 2986185581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (839, 1), (25423, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p839 (.cons p25423 .nil))))) (by decide +kernel)
private theorem row13660 : Covered 13660 13661 :=
  one (certified_pair (j:=13660) (d:=267) p2986185047 p2986185581 (by decide +kernel))
private theorem p2141 : Nat.Prime 2141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (107, 1)]) (.cons p2 (.cons p5 (.cons p107 .nil))) (by decide +kernel)
private theorem p2986622207 : Nat.Prime 2986622207 :=
  certified_prime (a:=5) (f:=[(2, 1), (769, 1), (907, 1), (2141, 1)]) (.cons p2 (.cons p769 (.cons p907 (.cons p2141 .nil)))) (by decide +kernel)
private theorem p327337 : Nat.Prime 327337 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (593, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p593 .nil)))) (by decide +kernel)
private theorem p2986622789 : Nat.Prime 2986622789 :=
  certified_prime (a:=2) (f:=[(2, 2), (2281, 1), (327337, 1)]) (.cons p2 (.cons p2281 (.cons p327337 .nil))) (by decide +kernel)
private theorem row13661 : Covered 13661 13662 :=
  one (certified_pair (j:=13661) (d:=291) p2986622207 p2986622789 (by decide +kernel))
private theorem p13455223 : Nat.Prime 13455223 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (11, 1), (239, 1), (853, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p239 (.cons p853 .nil))))) (by decide +kernel)
private theorem p2987059507 : Nat.Prime 2987059507 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (37, 1), (13455223, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p13455223 .nil)))) (by decide +kernel)
private theorem p2987059921 : Nat.Prime 2987059921 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (13, 1), (19, 1), (41, 1), (1229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p19 (.cons p41 (.cons p1229 .nil))))))) (by decide +kernel)
private theorem row13662 : Covered 13662 13663 :=
  one (certified_pair (j:=13662) (d:=207) p2987059507 p2987059921 (by decide +kernel))
private theorem p13399 : Nat.Prime 13399 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 .nil))))) (by decide +kernel)
private theorem p53597 : Nat.Prime 53597 :=
  certified_prime (a:=2) (f:=[(2, 2), (13399, 1)]) (.cons p2 (.cons p13399 .nil)) (by decide +kernel)
private theorem p298749679 : Nat.Prime 298749679 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (929, 1), (53597, 1)]) (.cons p2 (.cons p3 (.cons p929 (.cons p53597 .nil)))) (by decide +kernel)
private theorem p2987496791 : Nat.Prime 2987496791 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (298749679, 1)]) (.cons p2 (.cons p5 (.cons p298749679 .nil))) (by decide +kernel)
private theorem p3124997 : Nat.Prime 3124997 :=
  certified_prime (a:=3) (f:=[(2, 2), (7, 1), (233, 1), (479, 1)]) (.cons p2 (.cons p7 (.cons p233 (.cons p479 .nil)))) (by decide +kernel)
private theorem p2987497133 : Nat.Prime 2987497133 :=
  certified_prime (a:=2) (f:=[(2, 2), (239, 1), (3124997, 1)]) (.cons p2 (.cons p239 (.cons p3124997 .nil))) (by decide +kernel)
private theorem row13663 : Covered 13663 13664 :=
  one (certified_pair (j:=13663) (d:=171) p2987496791 p2987497133 (by decide +kernel))
private theorem p89561 : Nat.Prime 89561 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (2239, 1)]) (.cons p2 (.cons p5 (.cons p2239 .nil))) (by decide +kernel)
private theorem p2987934083 : Nat.Prime 2987934083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2383, 1), (89561, 1)]) (.cons p2 (.cons p7 (.cons p2383 (.cons p89561 .nil)))) (by decide +kernel)
private theorem p21221 : Nat.Prime 21221 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (1061, 1)]) (.cons p2 (.cons p5 (.cons p1061 .nil))) (by decide +kernel)
private theorem p169769 : Nat.Prime 169769 :=
  certified_prime (a:=3) (f:=[(2, 3), (21221, 1)]) (.cons p2 (.cons p21221 .nil)) (by decide +kernel)
private theorem p2987934401 : Nat.Prime 2987934401 :=
  certified_prime (a:=3) (f:=[(2, 6), (5, 2), (11, 1), (169769, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p169769 .nil)))) (by decide +kernel)
private theorem row13664 : Covered 13664 13665 :=
  one (certified_pair (j:=13664) (d:=159) p2987934083 p2987934401 (by decide +kernel))
private theorem p2549 : Nat.Prime 2549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1)]) (.cons p2 (.cons p7 (.cons p13 .nil))) (by decide +kernel)
private theorem p39079 : Nat.Prime 39079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (13, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p167 .nil)))) (by decide +kernel)
private theorem p2988371131 : Nat.Prime 2988371131 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (2549, 1), (39079, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2549 (.cons p39079 .nil))))) (by decide +kernel)
private theorem p31627 : Nat.Prime 31627 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p251 .nil)))) (by decide +kernel)
private theorem p2988371977 : Nat.Prime 2988371977 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (31, 1), (127, 1), (31627, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p127 (.cons p31627 .nil))))) (by decide +kernel)
private theorem row13665 : Covered 13665 13666 :=
  one (certified_pair (j:=13665) (d:=423) p2988371131 p2988371977 (by decide +kernel))
private theorem p27743 : Nat.Prime 27743 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p2988808877 : Nat.Prime 2988808877 :=
  certified_prime (a:=3) (f:=[(2, 2), (23, 1), (1171, 1), (27743, 1)]) (.cons p2 (.cons p23 (.cons p1171 (.cons p27743 .nil)))) (by decide +kernel)
private theorem p8521 : Nat.Prime 8521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 .nil)))) (by decide +kernel)
private theorem p2988808919 : Nat.Prime 2988808919 :=
  certified_prime (a:=13) (f:=[(2, 1), (83, 1), (2113, 1), (8521, 1)]) (.cons p2 (.cons p83 (.cons p2113 (.cons p8521 .nil)))) (by decide +kernel)
private theorem row13666 : Covered 13666 13667 :=
  one (certified_pair (j:=13666) (d:=21) p2988808877 p2988808919 (by decide +kernel))
private theorem p2989246061 : Nat.Prime 2989246061 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (19, 2), (23, 1), (47, 1), (383, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p23 (.cons p47 (.cons p383 .nil)))))) (by decide +kernel)
private theorem p2989246487 : Nat.Prime 2989246487 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (73, 1), (683, 1), (967, 1)]) (.cons p2 (.cons p31 (.cons p73 (.cons p683 (.cons p967 .nil))))) (by decide +kernel)
private theorem row13667 : Covered 13667 13668 :=
  one (certified_pair (j:=13667) (d:=213) p2989246061 p2989246487 (by decide +kernel))
private theorem p243301 : Nat.Prime 243301 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 2), (811, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p811 .nil)))) (by decide +kernel)
private theorem p3892817 : Nat.Prime 3892817 :=
  certified_prime (a:=3) (f:=[(2, 4), (243301, 1)]) (.cons p2 (.cons p243301 .nil)) (by decide +kernel)
private theorem p31142537 : Nat.Prime 31142537 :=
  certified_prime (a:=3) (f:=[(2, 3), (3892817, 1)]) (.cons p2 (.cons p3892817 .nil)) (by decide +kernel)
private theorem p2989683553 : Nat.Prime 2989683553 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (31142537, 1)]) (.cons p2 (.cons p3 (.cons p31142537 .nil))) (by decide +kernel)
private theorem p181523 : Nat.Prime 181523 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (37, 1), (223, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p223 .nil)))) (by decide +kernel)
private theorem p2989683811 : Nat.Prime 2989683811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (61, 1), (181523, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p181523 .nil))))) (by decide +kernel)
private theorem row13668 : Covered 13668 13669 :=
  one (certified_pair (j:=13668) (d:=129) p2989683553 p2989683811 (by decide +kernel))
private theorem p5741 : Nat.Prime 5741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (41, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 .nil)))) (by decide +kernel)
private theorem p183713 : Nat.Prime 183713 :=
  certified_prime (a:=3) (f:=[(2, 5), (5741, 1)]) (.cons p2 (.cons p5741 .nil)) (by decide +kernel)
private theorem p367427 : Nat.Prime 367427 :=
  certified_prime (a:=2) (f:=[(2, 1), (183713, 1)]) (.cons p2 (.cons p183713 .nil)) (by decide +kernel)
private theorem p2990120927 : Nat.Prime 2990120927 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (313, 1), (367427, 1)]) (.cons p2 (.cons p13 (.cons p313 (.cons p367427 .nil)))) (by decide +kernel)
private theorem p2990121317 : Nat.Prime 2990121317 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (811, 1), (1447, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p811 (.cons p1447 .nil))))) (by decide +kernel)
private theorem row13669 : Covered 13669 13670 :=
  one (certified_pair (j:=13669) (d:=195) p2990120927 p2990121317 (by decide +kernel))
private theorem p19391 : Nat.Prime 19391 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p277 .nil)))) (by decide +kernel)
private theorem p3141343 : Nat.Prime 3141343 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (19391, 1)]) (.cons p2 (.cons p3 (.cons p19391 .nil))) (by decide +kernel)
private theorem p2990558537 : Nat.Prime 2990558537 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (3141343, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p3141343 .nil)))) (by decide +kernel)
private theorem p5279 : Nat.Prime 5279 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p580691 : Nat.Prime 580691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (5279, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p5279 .nil)))) (by decide +kernel)
private theorem p2990558651 : Nat.Prime 2990558651 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (103, 1), (580691, 1)]) (.cons p2 (.cons p5 (.cons p103 (.cons p580691 .nil)))) (by decide +kernel)
private theorem row13670 : Covered 13670 13671 :=
  one (certified_pair (j:=13670) (d:=57) p2990558537 p2990558651 (by decide +kernel))
private theorem p3557 : Nat.Prime 3557 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (127, 1)]) (.cons p2 (.cons p7 (.cons p127 .nil))) (by decide +kernel)
private theorem p2990995933 : Nat.Prime 2990995933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (79, 1), (887, 1), (3557, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p887 (.cons p3557 .nil))))) (by decide +kernel)
private theorem p32537 : Nat.Prime 32537 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 2), (83, 1)]) (.cons p2 (.cons p7 (.cons p83 .nil))) (by decide +kernel)
private theorem p2990996263 : Nat.Prime 2990996263 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5107, 1), (32537, 1)]) (.cons p2 (.cons p3 (.cons p5107 (.cons p32537 .nil)))) (by decide +kernel)
private theorem row13671 : Covered 13671 13672 :=
  one (certified_pair (j:=13671) (d:=165) p2990995933 p2990996263 (by decide +kernel))
private theorem p2351 : Nat.Prime 2351 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (47, 1)]) (.cons p2 (.cons p5 (.cons p47 .nil))) (by decide +kernel)
private theorem p4703 : Nat.Prime 4703 :=
  certified_prime (a:=5) (f:=[(2, 1), (2351, 1)]) (.cons p2 (.cons p2351 .nil)) (by decide +kernel)
private theorem p122279 : Nat.Prime 122279 :=
  certified_prime (a:=11) (f:=[(2, 1), (13, 1), (4703, 1)]) (.cons p2 (.cons p13 (.cons p4703 .nil))) (by decide +kernel)
private theorem p2991433457 : Nat.Prime 2991433457 :=
  certified_prime (a:=3) (f:=[(2, 4), (11, 1), (139, 1), (122279, 1)]) (.cons p2 (.cons p11 (.cons p139 (.cons p122279 .nil)))) (by decide +kernel)
private theorem p1409 : Nat.Prime 1409 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1)]) (.cons p2 (.cons p11 .nil)) (by decide +kernel)
private theorem p7321 : Nat.Prime 7321 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2991433811 : Nat.Prime 2991433811 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (29, 1), (1409, 1), (7321, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p1409 (.cons p7321 .nil))))) (by decide +kernel)
private theorem row13672 : Covered 13672 13673 :=
  one (certified_pair (j:=13672) (d:=177) p2991433457 p2991433811 (by decide +kernel))
private theorem p6581 : Nat.Prime 6581 :=
  certified_prime (a:=14) (f:=[(2, 2), (5, 1), (7, 1), (47, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p47 .nil)))) (by decide +kernel)
private theorem p13163 : Nat.Prime 13163 :=
  certified_prime (a:=2) (f:=[(2, 1), (6581, 1)]) (.cons p2 (.cons p6581 .nil)) (by decide +kernel)
private theorem p113647 : Nat.Prime 113647 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (13, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p2991870923 : Nat.Prime 2991870923 :=
  certified_prime (a:=2) (f:=[(2, 1), (13163, 1), (113647, 1)]) (.cons p2 (.cons p13163 (.cons p113647 .nil))) (by decide +kernel)
private theorem p2991871481 : Nat.Prime 2991871481 :=
  certified_prime (a:=30) (f:=[(2, 3), (5, 1), (13, 1), (17, 1), (19, 1), (47, 1), (379, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 (.cons p19 (.cons p47 (.cons p379 .nil))))))) (by decide +kernel)
private theorem row13673 : Covered 13673 13674 :=
  one (certified_pair (j:=13673) (d:=279) p2991870923 p2991871481 (by decide +kernel))
private theorem p2992308547 : Nat.Prime 2992308547 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (59, 1), (1873, 1), (4513, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1873 (.cons p4513 .nil))))) (by decide +kernel)
private theorem p2447 : Nat.Prime 2447 :=
  certified_prime (a:=5) (f:=[(2, 1), (1223, 1)]) (.cons p2 (.cons p1223 .nil)) (by decide +kernel)
private theorem p2992309057 : Nat.Prime 2992309057 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 2), (11, 1), (193, 1), (2447, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p193 (.cons p2447 .nil))))) (by decide +kernel)
private theorem row13674 : Covered 13674 13675 :=
  one (certified_pair (j:=13674) (d:=255) p2992308547 p2992309057 (by decide +kernel))
private theorem p374093287 : Nat.Prime 374093287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (971, 1), (9173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p971 (.cons p9173 .nil))))) (by decide +kernel)
private theorem p1496373149 : Nat.Prime 1496373149 :=
  certified_prime (a:=2) (f:=[(2, 2), (374093287, 1)]) (.cons p2 (.cons p374093287 .nil)) (by decide +kernel)
private theorem p2992746299 : Nat.Prime 2992746299 :=
  certified_prime (a:=2) (f:=[(2, 1), (1496373149, 1)]) (.cons p2 (.cons p1496373149 .nil)) (by decide +kernel)
private theorem p2323561 : Nat.Prime 2323561 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (17, 2), (67, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p67 .nil))))) (by decide +kernel)
private theorem p2992746569 : Nat.Prime 2992746569 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (23, 1), (2323561, 1)]) (.cons p2 (.cons p7 (.cons p23 (.cons p2323561 .nil)))) (by decide +kernel)
private theorem row13675 : Covered 13675 13676 :=
  one (certified_pair (j:=13675) (d:=135) p2992746299 p2992746569 (by decide +kernel))
private theorem p21521 : Nat.Prime 21521 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p2993183723 : Nat.Prime 2993183723 :=
  certified_prime (a:=2) (f:=[(2, 1), (197, 1), (353, 1), (21521, 1)]) (.cons p2 (.cons p197 (.cons p353 (.cons p21521 .nil)))) (by decide +kernel)
private theorem p2993184473 : Nat.Prime 2993184473 :=
  certified_prime (a:=3) (f:=[(2, 3), (47, 1), (109, 1), (199, 1), (367, 1)]) (.cons p2 (.cons p47 (.cons p109 (.cons p199 (.cons p367 .nil))))) (by decide +kernel)
private theorem row13676 : Covered 13676 13677 :=
  one (certified_pair (j:=13676) (d:=375) p2993183723 p2993184473 (by decide +kernel))
private theorem p25639 : Nat.Prime 25639 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (4273, 1)]) (.cons p2 (.cons p3 (.cons p4273 .nil))) (by decide +kernel)
private theorem p256391 : Nat.Prime 256391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (25639, 1)]) (.cons p2 (.cons p5 (.cons p25639 .nil))) (by decide +kernel)
private theorem p2993621317 : Nat.Prime 2993621317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (139, 1), (256391, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p139 (.cons p256391 .nil))))) (by decide +kernel)
private theorem p3257 : Nat.Prime 3257 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (37, 1)]) (.cons p2 (.cons p11 (.cons p37 .nil))) (by decide +kernel)
private theorem p19543 : Nat.Prime 19543 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (3257, 1)]) (.cons p2 (.cons p3 (.cons p3257 .nil))) (by decide +kernel)
private theorem p117259 : Nat.Prime 117259 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (19543, 1)]) (.cons p2 (.cons p3 (.cons p19543 .nil))) (by decide +kernel)
private theorem p2993622271 : Nat.Prime 2993622271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (37, 1), (117259, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p37 (.cons p117259 .nil)))))) (by decide +kernel)
private theorem row13677 : Covered 13677 13678 :=
  one (certified_pair (j:=13677) (d:=477) p2993621317 p2993622271 (by decide +kernel))
private theorem p6683167 : Nat.Prime 6683167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (29, 1), (31, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 (.cons p31 (.cons p59 .nil)))))) (by decide +kernel)
private theorem p26732669 : Nat.Prime 26732669 :=
  certified_prime (a:=2) (f:=[(2, 2), (6683167, 1)]) (.cons p2 (.cons p6683167 .nil)) (by decide +kernel)
private theorem p213861353 : Nat.Prime 213861353 :=
  certified_prime (a:=3) (f:=[(2, 3), (26732669, 1)]) (.cons p2 (.cons p26732669 .nil)) (by decide +kernel)
private theorem p2994058943 : Nat.Prime 2994058943 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (213861353, 1)]) (.cons p2 (.cons p7 (.cons p213861353 .nil))) (by decide +kernel)
private theorem p564917 : Nat.Prime 564917 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (37, 1), (347, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p347 .nil)))) (by decide +kernel)
private theorem p2994060101 : Nat.Prime 2994060101 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (53, 1), (564917, 1)]) (.cons p2 (.cons p5 (.cons p53 (.cons p564917 .nil)))) (by decide +kernel)
private theorem row13678 : Covered 13678 13679 :=
  one (certified_pair (j:=13678) (d:=579) p2994058943 p2994060101 (by decide +kernel))
private theorem p8779 : Nat.Prime 8779 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (7, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p35117 : Nat.Prime 35117 :=
  certified_prime (a:=2) (f:=[(2, 2), (8779, 1)]) (.cons p2 (.cons p8779 .nil)) (by decide +kernel)
private theorem p7163869 : Nat.Prime 7163869 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (17, 1), (35117, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p35117 .nil)))) (by decide +kernel)
private theorem p2994497243 : Nat.Prime 2994497243 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (7163869, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p7163869 .nil)))) (by decide +kernel)
private theorem p2994497321 : Nat.Prime 2994497321 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (37, 1), (41, 1), (61, 1), (809, 1)]) (.cons p2 (.cons p5 (.cons p37 (.cons p41 (.cons p61 (.cons p809 .nil)))))) (by decide +kernel)
private theorem row13679 : Covered 13679 13680 :=
  one (certified_pair (j:=13679) (d:=39) p2994497243 p2994497321 (by decide +kernel))
private theorem p5843 : Nat.Prime 5843 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (127, 1)]) (.cons p2 (.cons p23 (.cons p127 .nil))) (by decide +kernel)
private theorem p249577903 : Nat.Prime 249577903 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (113, 1), (5843, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p113 (.cons p5843 .nil))))) (by decide +kernel)
private theorem p2994934837 : Nat.Prime 2994934837 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (249577903, 1)]) (.cons p2 (.cons p3 (.cons p249577903 .nil))) (by decide +kernel)
private theorem p3697451 : Nat.Prime 3697451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (73, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p73 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p2994935311 : Nat.Prime 2994935311 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (3697451, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3697451 .nil)))) (by decide +kernel)
private theorem row13680 : Covered 13680 13681 :=
  one (certified_pair (j:=13680) (d:=237) p2994934837 p2994935311 (by decide +kernel))
private theorem p340693 : Nat.Prime 340693 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (11, 1), (29, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p89 .nil))))) (by decide +kernel)
private theorem p1497686429 : Nat.Prime 1497686429 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (157, 1), (340693, 1)]) (.cons p2 (.cons p7 (.cons p157 (.cons p340693 .nil)))) (by decide +kernel)
private theorem p2995372859 : Nat.Prime 2995372859 :=
  certified_prime (a:=2) (f:=[(2, 1), (1497686429, 1)]) (.cons p2 (.cons p1497686429 .nil)) (by decide +kernel)
private theorem p22024801 : Nat.Prime 22024801 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 2), (5, 2), (7, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p19 (.cons p23 .nil)))))) (by decide +kernel)
private theorem p2995372937 : Nat.Prime 2995372937 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (22024801, 1)]) (.cons p2 (.cons p17 (.cons p22024801 .nil))) (by decide +kernel)
private theorem row13681 : Covered 13681 13682 :=
  one (certified_pair (j:=13681) (d:=39) p2995372859 p2995372937 (by decide +kernel))
private theorem p35507 : Nat.Prime 35507 :=
  certified_prime (a:=2) (f:=[(2, 1), (41, 1), (433, 1)]) (.cons p2 (.cons p41 (.cons p433 .nil))) (by decide +kernel)
private theorem p213043 : Nat.Prime 213043 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (35507, 1)]) (.cons p2 (.cons p3 (.cons p35507 .nil))) (by decide +kernel)
private theorem p2995810667 : Nat.Prime 2995810667 :=
  certified_prime (a:=2) (f:=[(2, 1), (79, 1), (89, 1), (213043, 1)]) (.cons p2 (.cons p79 (.cons p89 (.cons p213043 .nil)))) (by decide +kernel)
private theorem p2995810841 : Nat.Prime 2995810841 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (11, 1), (1231, 1), (5531, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p1231 (.cons p5531 .nil))))) (by decide +kernel)
private theorem row13682 : Covered 13682 13683 :=
  one (certified_pair (j:=13682) (d:=87) p2995810667 p2995810841 (by decide +kernel))
private theorem p108089 : Nat.Prime 108089 :=
  certified_prime (a:=6) (f:=[(2, 3), (59, 1), (229, 1)]) (.cons p2 (.cons p59 (.cons p229 .nil))) (by decide +kernel)
private theorem p216179 : Nat.Prime 216179 :=
  certified_prime (a:=2) (f:=[(2, 1), (108089, 1)]) (.cons p2 (.cons p108089 .nil)) (by decide +kernel)
private theorem p432359 : Nat.Prime 432359 :=
  certified_prime (a:=7) (f:=[(2, 1), (216179, 1)]) (.cons p2 (.cons p216179 .nil)) (by decide +kernel)
private theorem p2996247871 : Nat.Prime 2996247871 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (7, 1), (11, 1), (432359, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p11 (.cons p432359 .nil)))))) (by decide +kernel)
private theorem p33637 : Nat.Prime 33637 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2803, 1)]) (.cons p2 (.cons p3 (.cons p2803 .nil))) (by decide +kernel)
private theorem p2996249413 : Nat.Prime 2996249413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (571, 1), (33637, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p571 (.cons p33637 .nil))))) (by decide +kernel)
private theorem row13683 : Covered 13683 13684 :=
  one (certified_pair (j:=13683) (d:=771) p2996247871 p2996249413 (by decide +kernel))
private theorem p1993 : Nat.Prime 1993 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p83 .nil))) (by decide +kernel)
private theorem p11959 : Nat.Prime 11959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1993, 1)]) (.cons p2 (.cons p3 (.cons p1993 .nil))) (by decide +kernel)
private theorem p17627567 : Nat.Prime 17627567 :=
  certified_prime (a:=10) (f:=[(2, 1), (11, 1), (67, 1), (11959, 1)]) (.cons p2 (.cons p11 (.cons p67 (.cons p11959 .nil)))) (by decide +kernel)
private theorem p2996686391 : Nat.Prime 2996686391 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (17, 1), (17627567, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p17627567 .nil)))) (by decide +kernel)
private theorem p3499 : Nat.Prime 3499 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p53 .nil)))) (by decide +kernel)
private theorem p944731 : Nat.Prime 944731 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 3), (5, 1), (3499, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p3499 .nil)))) (by decide +kernel)
private theorem p2996686733 : Nat.Prime 2996686733 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (61, 1), (944731, 1)]) (.cons p2 (.cons p13 (.cons p61 (.cons p944731 .nil)))) (by decide +kernel)
private theorem row13684 : Covered 13684 13685 :=
  one (certified_pair (j:=13684) (d:=171) p2996686391 p2996686733 (by decide +kernel))
private theorem p35381 : Nat.Prime 35381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p61 .nil)))) (by decide +kernel)
private theorem p2997124511 : Nat.Prime 2997124511 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (43, 1), (197, 1), (35381, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p197 (.cons p35381 .nil))))) (by decide +kernel)
private theorem p883 : Nat.Prime 883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 2)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p2997124517 : Nat.Prime 2997124517 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 2), (883, 2)]) (.cons p2 (.cons p31 (.cons p883 .nil))) (by decide +kernel)
private theorem row13685 : Covered 13685 13686 :=
  one (certified_pair (j:=13685) (d:=3) p2997124511 p2997124517 (by decide +kernel))
private theorem p8764801 : Nat.Prime 8764801 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (5, 2), (11, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p83 .nil))))) (by decide +kernel)
private theorem p2997561943 : Nat.Prime 2997561943 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (8764801, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p8764801 .nil)))) (by decide +kernel)
private theorem p28001 : Nat.Prime 28001 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 3), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p2997563053 : Nat.Prime 2997563053 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (811, 1), (28001, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p811 (.cons p28001 .nil))))) (by decide +kernel)
private theorem row13686 : Covered 13686 13687 :=
  one (certified_pair (j:=13686) (d:=555) p2997561943 p2997563053 (by decide +kernel))
private theorem p214142849 : Nat.Prime 214142849 :=
  certified_prime (a:=3) (f:=[(2, 7), (661, 1), (2531, 1)]) (.cons p2 (.cons p661 (.cons p2531 .nil))) (by decide +kernel)
private theorem p2997999887 : Nat.Prime 2997999887 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (214142849, 1)]) (.cons p2 (.cons p7 (.cons p214142849 .nil))) (by decide +kernel)
private theorem p1094161 : Nat.Prime 1094161 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (47, 1), (97, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p97 .nil))))) (by decide +kernel)
private theorem p2998001141 : Nat.Prime 2998001141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (137, 1), (1094161, 1)]) (.cons p2 (.cons p5 (.cons p137 (.cons p1094161 .nil)))) (by decide +kernel)
private theorem row13687 : Covered 13687 13688 :=
  one (certified_pair (j:=13687) (d:=627) p2997999887 p2998001141 (by decide +kernel))
private theorem p1287989 : Nat.Prime 1287989 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (17, 1), (31, 1), (47, 1)]) (.cons p2 (.cons p13 (.cons p17 (.cons p31 (.cons p47 .nil))))) (by decide +kernel)
private theorem p749609599 : Nat.Prime 749609599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (97, 1), (1287989, 1)]) (.cons p2 (.cons p3 (.cons p97 (.cons p1287989 .nil)))) (by decide +kernel)
private theorem p2998438397 : Nat.Prime 2998438397 :=
  certified_prime (a:=2) (f:=[(2, 2), (749609599, 1)]) (.cons p2 (.cons p749609599 .nil)) (by decide +kernel)
private theorem p6113 : Nat.Prime 6113 :=
  certified_prime (a:=3) (f:=[(2, 5), (191, 1)]) (.cons p2 (.cons p191 .nil)) (by decide +kernel)
private theorem p245251 : Nat.Prime 245251 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 3), (109, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p109 .nil)))) (by decide +kernel)
private theorem p2998438727 : Nat.Prime 2998438727 :=
  certified_prime (a:=5) (f:=[(2, 1), (6113, 1), (245251, 1)]) (.cons p2 (.cons p6113 (.cons p245251 .nil))) (by decide +kernel)
private theorem row13688 : Covered 13688 13689 :=
  one (certified_pair (j:=13688) (d:=165) p2998438397 p2998438727 (by decide +kernel))
private theorem p16033 : Nat.Prime 16033 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (167, 1)]) (.cons p2 (.cons p3 (.cons p167 .nil))) (by decide +kernel)
private theorem p2998876453 : Nat.Prime 2998876453 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (11, 1), (13, 1), (109, 1), (16033, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p109 (.cons p16033 .nil)))))) (by decide +kernel)
private theorem p2126863 : Nat.Prime 2126863 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (173, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p173 (.cons p683 .nil)))) (by decide +kernel)
private theorem p2998876831 : Nat.Prime 2998876831 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (47, 1), (2126863, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p47 (.cons p2126863 .nil))))) (by decide +kernel)
private theorem row13689 : Covered 13689 13690 :=
  one (certified_pair (j:=13689) (d:=189) p2998876453 p2998876831 (by decide +kernel))
private theorem p7489 : Nat.Prime 7489 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p25031 : Nat.Prime 25031 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (2503, 1)]) (.cons p2 (.cons p5 (.cons p2503 .nil))) (by decide +kernel)
private theorem p1499657273 : Nat.Prime 1499657273 :=
  certified_prime (a:=3) (f:=[(2, 3), (7489, 1), (25031, 1)]) (.cons p2 (.cons p7489 (.cons p25031 .nil))) (by decide +kernel)
private theorem p2999314547 : Nat.Prime 2999314547 :=
  certified_prime (a:=2) (f:=[(2, 1), (1499657273, 1)]) (.cons p2 (.cons p1499657273 .nil)) (by decide +kernel)
private theorem p9372859 : Nat.Prime 9372859 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (29, 1), (59, 1), (83, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p29 (.cons p59 (.cons p83 .nil)))))) (by decide +kernel)
private theorem p37491437 : Nat.Prime 37491437 :=
  certified_prime (a:=2) (f:=[(2, 2), (9372859, 1)]) (.cons p2 (.cons p9372859 .nil)) (by decide +kernel)
private theorem p2999314961 : Nat.Prime 2999314961 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (37491437, 1)]) (.cons p2 (.cons p5 (.cons p37491437 .nil))) (by decide +kernel)
private theorem row13690 : Covered 13690 13691 :=
  one (certified_pair (j:=13690) (d:=207) p2999314547 p2999314961 (by decide +kernel))
private theorem p29717 : Nat.Prime 29717 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (19, 1), (23, 1)]) (.cons p2 (.cons p17 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p374969107 : Nat.Prime 374969107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (701, 1), (29717, 1)]) (.cons p2 (.cons p3 (.cons p701 (.cons p29717 .nil)))) (by decide +kernel)
private theorem p1499876429 : Nat.Prime 1499876429 :=
  certified_prime (a:=2) (f:=[(2, 2), (374969107, 1)]) (.cons p2 (.cons p374969107 .nil)) (by decide +kernel)
private theorem p2999752859 : Nat.Prime 2999752859 :=
  certified_prime (a:=2) (f:=[(2, 1), (1499876429, 1)]) (.cons p2 (.cons p1499876429 .nil)) (by decide +kernel)
private theorem p72937 : Nat.Prime 72937 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (1013, 1)]) (.cons p2 (.cons p3 (.cons p1013 .nil))) (by decide +kernel)
private theorem p2999752937 : Nat.Prime 2999752937 :=
  certified_prime (a:=3) (f:=[(2, 3), (53, 1), (97, 1), (72937, 1)]) (.cons p2 (.cons p53 (.cons p97 (.cons p72937 .nil)))) (by decide +kernel)
private theorem row13691 : Covered 13691 13692 :=
  one (certified_pair (j:=13691) (d:=39) p2999752859 p2999752937 (by decide +kernel))
private theorem p7541 : Nat.Prime 7541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (29, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p29 .nil)))) (by decide +kernel)
private theorem p15083 : Nat.Prime 15083 :=
  certified_prime (a:=2) (f:=[(2, 1), (7541, 1)]) (.cons p2 (.cons p7541 .nil)) (by decide +kernel)
private theorem p4464569 : Nat.Prime 4464569 :=
  certified_prime (a:=3) (f:=[(2, 3), (37, 1), (15083, 1)]) (.cons p2 (.cons p37 (.cons p15083 .nil))) (by decide +kernel)
private theorem p8929139 : Nat.Prime 8929139 :=
  certified_prime (a:=2) (f:=[(2, 1), (4464569, 1)]) (.cons p2 (.cons p4464569 .nil)) (by decide +kernel)
private theorem p125007947 : Nat.Prime 125007947 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (8929139, 1)]) (.cons p2 (.cons p7 (.cons p8929139 .nil))) (by decide +kernel)
private theorem p3000190729 : Nat.Prime 3000190729 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (125007947, 1)]) (.cons p2 (.cons p3 (.cons p125007947 .nil))) (by decide +kernel)
private theorem p403577 : Nat.Prime 403577 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (827, 1)]) (.cons p2 (.cons p61 (.cons p827 .nil))) (by decide +kernel)
private theorem p3000191419 : Nat.Prime 3000191419 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (7, 1), (59, 1), (403577, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 (.cons p403577 .nil))))) (by decide +kernel)
private theorem row13692 : Covered 13692 13693 :=
  one (certified_pair (j:=13692) (d:=345) p3000190729 p3000191419 (by decide +kernel))
private theorem p761 : Nat.Prime 761 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (19, 1)]) (.cons p2 (.cons p5 (.cons p19 .nil))) (by decide +kernel)
private theorem p9133 : Nat.Prime 9133 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (761, 1)]) (.cons p2 (.cons p3 (.cons p761 .nil))) (by decide +kernel)
private theorem p11452783 : Nat.Prime 11452783 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (19, 1), (9133, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p19 (.cons p9133 .nil))))) (by decide +kernel)
private theorem p3000629147 : Nat.Prime 3000629147 :=
  certified_prime (a:=2) (f:=[(2, 1), (131, 1), (11452783, 1)]) (.cons p2 (.cons p131 (.cons p11452783 .nil))) (by decide +kernel)
private theorem p139021 : Nat.Prime 139021 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p331 .nil))))) (by decide +kernel)
private theorem p19740983 : Nat.Prime 19740983 :=
  certified_prime (a:=5) (f:=[(2, 1), (71, 1), (139021, 1)]) (.cons p2 (.cons p71 (.cons p139021 .nil))) (by decide +kernel)
private theorem p3000629417 : Nat.Prime 3000629417 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (19740983, 1)]) (.cons p2 (.cons p19 (.cons p19740983 .nil))) (by decide +kernel)
private theorem row13693 : Covered 13693 13694 :=
  one (certified_pair (j:=13693) (d:=135) p3000629147 p3000629417 (by decide +kernel))
private theorem p3001066973 : Nat.Prime 3001066973 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (31, 1), (383, 1), (2179, 1)]) (.cons p2 (.cons p29 (.cons p31 (.cons p383 (.cons p2179 .nil))))) (by decide +kernel)
private theorem p299807 : Nat.Prime 299807 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 2), (887, 1)]) (.cons p2 (.cons p13 (.cons p887 .nil))) (by decide +kernel)
private theorem p3001068071 : Nat.Prime 3001068071 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (7, 1), (11, 1), (13, 1), (299807, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p299807 .nil)))))) (by decide +kernel)
private theorem row13694 : Covered 13694 13695 :=
  one (certified_pair (j:=13694) (d:=549) p3001066973 p3001068071 (by decide +kernel))
private theorem p822781 : Nat.Prime 822781 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 2), (5, 1), (7, 1), (653, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p653 .nil))))) (by decide +kernel)
private theorem p13164497 : Nat.Prime 13164497 :=
  certified_prime (a:=3) (f:=[(2, 4), (822781, 1)]) (.cons p2 (.cons p822781 .nil)) (by decide +kernel)
private theorem p3001505317 : Nat.Prime 3001505317 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (19, 1), (13164497, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p13164497 .nil)))) (by decide +kernel)
private theorem p49801 : Nat.Prime 49801 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 2), (83, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p83 .nil)))) (by decide +kernel)
private theorem p3001506271 : Nat.Prime 3001506271 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (7, 2), (41, 1), (49801, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p49801 .nil)))))) (by decide +kernel)
private theorem row13695 : Covered 13695 13696 :=
  one (certified_pair (j:=13695) (d:=477) p3001505317 p3001506271 (by decide +kernel))
private theorem p53606141 : Nat.Prime 53606141 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (7, 1), (463, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p463 (.cons p827 .nil))))) (by decide +kernel)
private theorem p3001943897 : Nat.Prime 3001943897 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (53606141, 1)]) (.cons p2 (.cons p7 (.cons p53606141 .nil))) (by decide +kernel)
private theorem p2220373 : Nat.Prime 2220373 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 4), (7, 1), (11, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p89 .nil))))) (by decide +kernel)
private theorem p1500972149 : Nat.Prime 1500972149 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 2), (2220373, 1)]) (.cons p2 (.cons p13 (.cons p2220373 .nil))) (by decide +kernel)
private theorem p3001944299 : Nat.Prime 3001944299 :=
  certified_prime (a:=2) (f:=[(2, 1), (1500972149, 1)]) (.cons p2 (.cons p1500972149 .nil)) (by decide +kernel)
private theorem row13696 : Covered 13696 13697 :=
  one (certified_pair (j:=13696) (d:=201) p3001943897 p3001944299 (by decide +kernel))
private theorem p13249 : Nat.Prime 13249 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 2), (23, 1)]) (.cons p2 (.cons p3 (.cons p23 .nil))) (by decide +kernel)
private theorem p3002382389 : Nat.Prime 3002382389 :=
  certified_prime (a:=2) (f:=[(2, 2), (181, 1), (313, 1), (13249, 1)]) (.cons p2 (.cons p181 (.cons p313 (.cons p13249 .nil)))) (by decide +kernel)
private theorem p1666139 : Nat.Prime 1666139 :=
  certified_prime (a:=2) (f:=[(2, 1), (251, 1), (3319, 1)]) (.cons p2 (.cons p251 (.cons p3319 .nil))) (by decide +kernel)
private theorem p3002382479 : Nat.Prime 3002382479 :=
  certified_prime (a:=13) (f:=[(2, 1), (17, 1), (53, 1), (1666139, 1)]) (.cons p2 (.cons p17 (.cons p53 (.cons p1666139 .nil)))) (by decide +kernel)
private theorem row13697 : Covered 13697 13698 :=
  one (certified_pair (j:=13697) (d:=45) p3002382389 p3002382479 (by decide +kernel))
private theorem p32917 : Nat.Prime 32917 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p166823357 : Nat.Prime 166823357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (181, 1), (32917, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p32917 .nil)))) (by decide +kernel)
private theorem p3002820427 : Nat.Prime 3002820427 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (166823357, 1)]) (.cons p2 (.cons p3 (.cons p166823357 .nil))) (by decide +kernel)
private theorem p3002821177 : Nat.Prime 3002821177 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (71, 1), (269, 1), (6551, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p269 (.cons p6551 .nil))))) (by decide +kernel)
private theorem row13698 : Covered 13698 13699 :=
  one (certified_pair (j:=13698) (d:=375) p3002820427 p3002821177 (by decide +kernel))
private theorem p750814759 : Nat.Prime 750814759 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 4), (17, 1), (227, 1), (1201, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p227 (.cons p1201 .nil))))) (by decide +kernel)
private theorem p3003259037 : Nat.Prime 3003259037 :=
  certified_prime (a:=2) (f:=[(2, 2), (750814759, 1)]) (.cons p2 (.cons p750814759 .nil)) (by decide +kernel)
private theorem p34283 : Nat.Prime 34283 :=
  certified_prime (a:=2) (f:=[(2, 1), (61, 1), (281, 1)]) (.cons p2 (.cons p61 (.cons p281 .nil))) (by decide +kernel)
private theorem p43801 : Nat.Prime 43801 :=
  certified_prime (a:=31) (f:=[(2, 3), (3, 1), (5, 2), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3003259367 : Nat.Prime 3003259367 :=
  certified_prime (a:=5) (f:=[(2, 1), (34283, 1), (43801, 1)]) (.cons p2 (.cons p34283 (.cons p43801 .nil))) (by decide +kernel)
private theorem row13699 : Covered 13699 13700 :=
  one (certified_pair (j:=13699) (d:=165) p3003259037 p3003259367 (by decide +kernel))
private theorem p1031489 : Nat.Prime 1031489 :=
  certified_prime (a:=3) (f:=[(2, 6), (71, 1), (227, 1)]) (.cons p2 (.cons p71 (.cons p227 .nil))) (by decide +kernel)
private theorem p2062979 : Nat.Prime 2062979 :=
  certified_prime (a:=2) (f:=[(2, 1), (1031489, 1)]) (.cons p2 (.cons p1031489 .nil)) (by decide +kernel)
private theorem p16503833 : Nat.Prime 16503833 :=
  certified_prime (a:=3) (f:=[(2, 3), (2062979, 1)]) (.cons p2 (.cons p2062979 .nil)) (by decide +kernel)
private theorem p3003697607 : Nat.Prime 3003697607 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (13, 1), (16503833, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p16503833 .nil)))) (by decide +kernel)
private theorem p4801 : Nat.Prime 4801 :=
  certified_prime (a:=7) (f:=[(2, 6), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p15641 : Nat.Prime 15641 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (17, 1), (23, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p23 .nil)))) (by decide +kernel)
private theorem p150184883 : Nat.Prime 150184883 :=
  certified_prime (a:=2) (f:=[(2, 1), (4801, 1), (15641, 1)]) (.cons p2 (.cons p4801 (.cons p15641 .nil))) (by decide +kernel)
private theorem p3003697661 : Nat.Prime 3003697661 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (150184883, 1)]) (.cons p2 (.cons p5 (.cons p150184883 .nil))) (by decide +kernel)
private theorem row13700 : Covered 13700 13701 :=
  one (certified_pair (j:=13700) (d:=27) p3003697607 p3003697661 (by decide +kernel))
private theorem p29347 : Nat.Prime 29347 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (67, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3004135003 : Nat.Prime 3004135003 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (11, 2), (47, 1), (29347, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p47 (.cons p29347 .nil))))) (by decide +kernel)
private theorem p11969 : Nat.Prime 11969 :=
  certified_prime (a:=3) (f:=[(2, 6), (11, 1), (17, 1)]) (.cons p2 (.cons p11 (.cons p17 .nil))) (by decide +kernel)
private theorem p215443 : Nat.Prime 215443 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (11969, 1)]) (.cons p2 (.cons p3 (.cons p11969 .nil))) (by decide +kernel)
private theorem p3004137193 : Nat.Prime 3004137193 :=
  certified_prime (a:=10) (f:=[(2, 3), (3, 1), (7, 1), (83, 1), (215443, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p83 (.cons p215443 .nil))))) (by decide +kernel)
private theorem row13701 : Covered 13701 13702 :=
  one (certified_pair (j:=13701) (d:=1095) p3004135003 p3004137193 (by decide +kernel))
private theorem p128819 : Nat.Prime 128819 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (2221, 1)]) (.cons p2 (.cons p29 (.cons p2221 .nil))) (by decide +kernel)
private theorem p3004574357 : Nat.Prime 3004574357 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3), (17, 1), (128819, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p128819 .nil)))) (by decide +kernel)
private theorem p4111 : Nat.Prime 4111 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 .nil)))) (by decide +kernel)
private theorem p320659 : Nat.Prime 320659 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (4111, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p4111 .nil)))) (by decide +kernel)
private theorem p3004574831 : Nat.Prime 3004574831 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (937, 1), (320659, 1)]) (.cons p2 (.cons p5 (.cons p937 (.cons p320659 .nil)))) (by decide +kernel)
private theorem row13702 : Covered 13702 13703 :=
  one (certified_pair (j:=13702) (d:=237) p3004574357 p3004574831 (by decide +kernel))
private theorem p9767 : Nat.Prime 9767 :=
  certified_prime (a:=5) (f:=[(2, 1), (19, 1), (257, 1)]) (.cons p2 (.cons p19 (.cons p257 .nil))) (by decide +kernel)
private theorem p3005012891 : Nat.Prime 3005012891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (2797, 1), (9767, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p2797 (.cons p9767 .nil))))) (by decide +kernel)
private theorem p34147879 : Nat.Prime 34147879 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (991, 1), (5743, 1)]) (.cons p2 (.cons p3 (.cons p991 (.cons p5743 .nil)))) (by decide +kernel)
private theorem p3005013353 : Nat.Prime 3005013353 :=
  certified_prime (a:=3) (f:=[(2, 3), (11, 1), (34147879, 1)]) (.cons p2 (.cons p11 (.cons p34147879 .nil))) (by decide +kernel)
private theorem row13703 : Covered 13703 13704 :=
  one (certified_pair (j:=13703) (d:=231) p3005012891 p3005013353 (by decide +kernel))
private theorem p13914127 : Nat.Prime 13914127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (17, 1), (23, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p659 .nil))))) (by decide +kernel)
private theorem p3005451433 : Nat.Prime 3005451433 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 3), (13914127, 1)]) (.cons p2 (.cons p3 (.cons p13914127 .nil))) (by decide +kernel)
private theorem p453311 : Nat.Prime 453311 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (11, 1), (13, 1), (317, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p13 (.cons p317 .nil))))) (by decide +kernel)
private theorem p3005451931 : Nat.Prime 3005451931 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (17, 1), (453311, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p17 (.cons p453311 .nil)))))) (by decide +kernel)
private theorem row13704 : Covered 13704 13705 :=
  one (certified_pair (j:=13704) (d:=249) p3005451433 p3005451931 (by decide +kernel))
private theorem p83641 : Nat.Prime 83641 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (5, 1), (17, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p41 .nil))))) (by decide +kernel)
private theorem p3005890259 : Nat.Prime 3005890259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (17, 1), (151, 1), (83641, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p151 (.cons p83641 .nil))))) (by decide +kernel)
private theorem p274661 : Nat.Prime 274661 :=
  certified_prime (a:=10) (f:=[(2, 2), (5, 1), (31, 1), (443, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p443 .nil)))) (by decide +kernel)
private theorem p9887797 : Nat.Prime 9887797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (274661, 1)]) (.cons p2 (.cons p3 (.cons p274661 .nil))) (by decide +kernel)
private theorem p3005890289 : Nat.Prime 3005890289 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (9887797, 1)]) (.cons p2 (.cons p19 (.cons p9887797 .nil))) (by decide +kernel)
private theorem row13705 : Covered 13705 13706 :=
  one (certified_pair (j:=13705) (d:=15) p3005890259 p3005890289 (by decide +kernel))
private theorem p55681 : Nat.Prime 55681 :=
  certified_prime (a:=11) (f:=[(2, 7), (3, 1), (5, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3006328553 : Nat.Prime 3006328553 :=
  certified_prime (a:=3) (f:=[(2, 3), (17, 1), (397, 1), (55681, 1)]) (.cons p2 (.cons p17 (.cons p397 (.cons p55681 .nil)))) (by decide +kernel)
private theorem p30676829 : Nat.Prime 30676829 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (71, 1), (1187, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p71 (.cons p1187 .nil))))) (by decide +kernel)
private theorem p3006329243 : Nat.Prime 3006329243 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (30676829, 1)]) (.cons p2 (.cons p7 (.cons p30676829 .nil))) (by decide +kernel)
private theorem row13706 : Covered 13706 13707 :=
  one (certified_pair (j:=13706) (d:=345) p3006328553 p3006329243 (by decide +kernel))
private theorem p7867 : Nat.Prime 7867 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (23, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 .nil)))) (by decide +kernel)
private theorem p20045117 : Nat.Prime 20045117 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (13, 1), (7867, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p7867 .nil)))) (by decide +kernel)
private theorem p3006767551 : Nat.Prime 3006767551 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (20045117, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p20045117 .nil)))) (by decide +kernel)
private theorem p3006767557 : Nat.Prime 3006767557 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 2), (19, 2), (37, 2)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19 (.cons p37 .nil))))) (by decide +kernel)
private theorem row13707 : Covered 13707 13708 :=
  one (certified_pair (j:=13707) (d:=3) p3006767551 p3006767557 (by decide +kernel))
private theorem p13109 : Nat.Prime 13109 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (113, 1)]) (.cons p2 (.cons p29 (.cons p113 .nil))) (by decide +kernel)
private theorem p3007204601 : Nat.Prime 3007204601 :=
  certified_prime (a:=12) (f:=[(2, 3), (5, 2), (31, 1), (37, 1), (13109, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p37 (.cons p13109 .nil))))) (by decide +kernel)
private theorem p6271 : Nat.Prime 6271 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (19, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p19 .nil))))) (by decide +kernel)
private theorem p34253 : Nat.Prime 34253 :=
  certified_prime (a:=2) (f:=[(2, 2), (8563, 1)]) (.cons p2 (.cons p8563 .nil)) (by decide +kernel)
private theorem p3007207883 : Nat.Prime 3007207883 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (6271, 1), (34253, 1)]) (.cons p2 (.cons p7 (.cons p6271 (.cons p34253 .nil)))) (by decide +kernel)
private theorem row13708 : Covered 13708 13709 :=
  one (certified_pair (j:=13708) (d:=1641) p3007204601 p3007207883 (by decide +kernel))
private theorem p14897 : Nat.Prime 14897 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 2), (19, 1)]) (.cons p2 (.cons p7 (.cons p19 .nil))) (by decide +kernel)
private theorem p25237 : Nat.Prime 25237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (701, 1)]) (.cons p2 (.cons p3 (.cons p701 .nil))) (by decide +kernel)
private theorem p3007644713 : Nat.Prime 3007644713 :=
  certified_prime (a:=3) (f:=[(2, 3), (14897, 1), (25237, 1)]) (.cons p2 (.cons p14897 (.cons p25237 .nil))) (by decide +kernel)
private theorem p300764521 : Nat.Prime 300764521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (7, 1), (41, 2), (71, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p41 (.cons p71 .nil)))))) (by decide +kernel)
private theorem p3007645211 : Nat.Prime 3007645211 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (300764521, 1)]) (.cons p2 (.cons p5 (.cons p300764521 .nil))) (by decide +kernel)
private theorem row13709 : Covered 13709 13710 :=
  one (certified_pair (j:=13709) (d:=249) p3007644713 p3007645211 (by decide +kernel))
private theorem p23189 : Nat.Prime 23189 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (17, 1), (31, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p463781 : Nat.Prime 463781 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (23189, 1)]) (.cons p2 (.cons p5 (.cons p23189 .nil))) (by decide +kernel)
private theorem p3008083567 : Nat.Prime 3008083567 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (47, 1), (463781, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p47 (.cons p463781 .nil))))) (by decide +kernel)
private theorem p16711577 : Nat.Prime 16711577 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (457, 1), (653, 1)]) (.cons p2 (.cons p7 (.cons p457 (.cons p653 .nil)))) (by decide +kernel)
private theorem p3008083861 : Nat.Prime 3008083861 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (5, 1), (16711577, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16711577 .nil)))) (by decide +kernel)
private theorem row13710 : Covered 13710 13711 :=
  one (certified_pair (j:=13710) (d:=147) p3008083567 p3008083861 (by decide +kernel))
private theorem p13037 : Nat.Prime 13037 :=
  certified_prime (a:=2) (f:=[(2, 2), (3259, 1)]) (.cons p2 (.cons p3259 .nil)) (by decide +kernel)
private theorem p3008522417 : Nat.Prime 3008522417 :=
  certified_prime (a:=3) (f:=[(2, 4), (13037, 1), (14423, 1)]) (.cons p2 (.cons p13037 (.cons p14423 .nil))) (by decide +kernel)
private theorem p390413 : Nat.Prime 390413 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (19, 1), (467, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p467 .nil)))) (by decide +kernel)
private theorem p3008522579 : Nat.Prime 3008522579 :=
  certified_prime (a:=2) (f:=[(2, 1), (3853, 1), (390413, 1)]) (.cons p2 (.cons p3853 (.cons p390413 .nil))) (by decide +kernel)
private theorem row13711 : Covered 13711 13712 :=
  one (certified_pair (j:=13711) (d:=81) p3008522417 p3008522579 (by decide +kernel))
private theorem p5861 : Nat.Prime 5861 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (293, 1)]) (.cons p2 (.cons p5 (.cons p293 .nil))) (by decide +kernel)
private theorem p46889 : Nat.Prime 46889 :=
  certified_prime (a:=3) (f:=[(2, 3), (5861, 1)]) (.cons p2 (.cons p5861 .nil)) (by decide +kernel)
private theorem p3008960909 : Nat.Prime 3008960909 :=
  certified_prime (a:=2) (f:=[(2, 2), (61, 1), (263, 1), (46889, 1)]) (.cons p2 (.cons p61 (.cons p263 (.cons p46889 .nil)))) (by decide +kernel)
private theorem p171529 : Nat.Prime 171529 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (1021, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1021 .nil)))) (by decide +kernel)
private theorem p3008961719 : Nat.Prime 3008961719 :=
  certified_prime (a:=11) (f:=[(2, 1), (7, 2), (179, 1), (171529, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p171529 .nil)))) (by decide +kernel)
private theorem row13712 : Covered 13712 13713 :=
  one (certified_pair (j:=13712) (d:=405) p3008960909 p3008961719 (by decide +kernel))
private theorem p2801 : Nat.Prime 2801 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 2), (7, 1)]) (.cons p2 (.cons p5 (.cons p7 .nil))) (by decide +kernel)
private theorem p8527 : Nat.Prime 8527 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p29 .nil)))) (by decide +kernel)
private theorem p3009400003 : Nat.Prime 3009400003 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (2801, 1), (8527, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p2801 (.cons p8527 .nil))))) (by decide +kernel)
private theorem p3009400321 : Nat.Prime 3009400321 :=
  certified_prime (a:=13) (f:=[(2, 9), (3, 1), (5, 1), (71, 1), (5519, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p71 (.cons p5519 .nil))))) (by decide +kernel)
private theorem row13713 : Covered 13713 13714 :=
  one (certified_pair (j:=13713) (d:=159) p3009400003 p3009400321 (by decide +kernel))
private theorem p169913 : Nat.Prime 169913 :=
  certified_prime (a:=3) (f:=[(2, 3), (67, 1), (317, 1)]) (.cons p2 (.cons p67 (.cons p317 .nil))) (by decide +kernel)
private theorem p3009838883 : Nat.Prime 3009838883 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (521, 1), (169913, 1)]) (.cons p2 (.cons p17 (.cons p521 (.cons p169913 .nil)))) (by decide +kernel)
private theorem p8287 : Nat.Prime 8287 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1381, 1)]) (.cons p2 (.cons p3 (.cons p1381 .nil))) (by decide +kernel)
private theorem p3762299 : Nat.Prime 3762299 :=
  certified_prime (a:=2) (f:=[(2, 1), (227, 1), (8287, 1)]) (.cons p2 (.cons p227 (.cons p8287 .nil))) (by decide +kernel)
private theorem p3009839201 : Nat.Prime 3009839201 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 2), (3762299, 1)]) (.cons p2 (.cons p5 (.cons p3762299 .nil))) (by decide +kernel)
private theorem row13714 : Covered 13714 13715 :=
  one (certified_pair (j:=13714) (d:=159) p3009838883 p3009839201 (by decide +kernel))
private theorem p1801 : Nat.Prime 1801 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p208931 : Nat.Prime 208931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (17, 1), (1229, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p1229 .nil)))) (by decide +kernel)
private theorem p3010277849 : Nat.Prime 3010277849 :=
  certified_prime (a:=3) (f:=[(2, 3), (1801, 1), (208931, 1)]) (.cons p2 (.cons p1801 (.cons p208931 .nil))) (by decide +kernel)
private theorem p27431 : Nat.Prime 27431 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (13, 1), (211, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p211 .nil)))) (by decide +kernel)
private theorem p25510831 : Nat.Prime 25510831 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (31, 1), (27431, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p27431 .nil))))) (by decide +kernel)
private theorem p3010278059 : Nat.Prime 3010278059 :=
  certified_prime (a:=2) (f:=[(2, 1), (59, 1), (25510831, 1)]) (.cons p2 (.cons p59 (.cons p25510831 .nil))) (by decide +kernel)
private theorem row13715 : Covered 13715 13716 :=
  one (certified_pair (j:=13715) (d:=105) p3010277849 p3010278059 (by decide +kernel))
private theorem p1175143 : Nat.Prime 1175143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (41, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p41 (.cons p281 .nil))))) (by decide +kernel)
private theorem p3010716367 : Nat.Prime 3010716367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (61, 1), (1175143, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p61 (.cons p1175143 .nil))))) (by decide +kernel)
private theorem p34033 : Nat.Prime 34033 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (709, 1)]) (.cons p2 (.cons p3 (.cons p709 .nil))) (by decide +kernel)
private theorem p136133 : Nat.Prime 136133 :=
  certified_prime (a:=2) (f:=[(2, 2), (34033, 1)]) (.cons p2 (.cons p34033 .nil)) (by decide +kernel)
private theorem p3010717429 : Nat.Prime 3010717429 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (19, 1), (97, 1), (136133, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p97 (.cons p136133 .nil))))) (by decide +kernel)
private theorem row13716 : Covered 13716 13717 :=
  one (certified_pair (j:=13716) (d:=531) p3010716367 p3010717429 (by decide +kernel))
private theorem p11827 : Nat.Prime 11827 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (73, 1)]) (.cons p2 (.cons p3 (.cons p73 .nil))) (by decide +kernel)
private theorem p2247131 : Nat.Prime 2247131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (11827, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p11827 .nil)))) (by decide +kernel)
private theorem p3011155541 : Nat.Prime 3011155541 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (67, 1), (2247131, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p2247131 .nil)))) (by decide +kernel)
private theorem p4157 : Nat.Prime 4157 :=
  certified_prime (a:=2) (f:=[(2, 2), (1039, 1)]) (.cons p2 (.cons p1039 .nil)) (by decide +kernel)
private theorem p3011156207 : Nat.Prime 3011156207 :=
  certified_prime (a:=5) (f:=[(2, 1), (587, 1), (617, 1), (4157, 1)]) (.cons p2 (.cons p587 (.cons p617 (.cons p4157 .nil)))) (by decide +kernel)
private theorem row13717 : Covered 13717 13718 :=
  one (certified_pair (j:=13717) (d:=333) p3011155541 p3011156207 (by decide +kernel))
private theorem p11159 : Nat.Prime 11159 :=
  certified_prime (a:=7) (f:=[(2, 1), (7, 1), (797, 1)]) (.cons p2 (.cons p7 (.cons p797 .nil))) (by decide +kernel)
private theorem p870403 : Nat.Prime 870403 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (13, 1), (11159, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p11159 .nil)))) (by decide +kernel)
private theorem p3011594381 : Nat.Prime 3011594381 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (173, 1), (870403, 1)]) (.cons p2 (.cons p5 (.cons p173 (.cons p870403 .nil)))) (by decide +kernel)
private theorem p1091 : Nat.Prime 1091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (109, 1)]) (.cons p2 (.cons p5 (.cons p109 .nil))) (by decide +kernel)
private theorem p34913 : Nat.Prime 34913 :=
  certified_prime (a:=3) (f:=[(2, 5), (1091, 1)]) (.cons p2 (.cons p1091 .nil)) (by decide +kernel)
private theorem p1505797691 : Nat.Prime 1505797691 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (19, 1), (227, 1), (34913, 1)]) (.cons p2 (.cons p5 (.cons p19 (.cons p227 (.cons p34913 .nil))))) (by decide +kernel)
private theorem p3011595383 : Nat.Prime 3011595383 :=
  certified_prime (a:=5) (f:=[(2, 1), (1505797691, 1)]) (.cons p2 (.cons p1505797691 .nil)) (by decide +kernel)
private theorem row13718 : Covered 13718 13719 :=
  one (certified_pair (j:=13718) (d:=501) p3011594381 p3011595383 (by decide +kernel))
private theorem p3012033883 : Nat.Prime 3012033883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 2), (13, 1), (337, 1), (947, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p337 (.cons p947 .nil)))))) (by decide +kernel)
private theorem p22193 : Nat.Prime 22193 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (73, 1)]) (.cons p2 (.cons p19 (.cons p73 .nil))) (by decide +kernel)
private theorem p3012033961 : Nat.Prime 3012033961 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (5, 1), (13, 1), (29, 1), (22193, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p29 (.cons p22193 .nil)))))) (by decide +kernel)
private theorem row13719 : Covered 13719 13720 :=
  one (certified_pair (j:=13719) (d:=39) p3012033883 p3012033961 (by decide +kernel))
private theorem p1850413 : Nat.Prime 1850413 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (41, 1), (3761, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3761 .nil)))) (by decide +kernel)
private theorem p1506236183 : Nat.Prime 1506236183 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (37, 1), (1850413, 1)]) (.cons p2 (.cons p11 (.cons p37 (.cons p1850413 .nil)))) (by decide +kernel)
private theorem p3012472367 : Nat.Prime 3012472367 :=
  certified_prime (a:=5) (f:=[(2, 1), (1506236183, 1)]) (.cons p2 (.cons p1506236183 .nil)) (by decide +kernel)
private theorem p7237 : Nat.Prime 7237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (67, 1)]) (.cons p2 (.cons p3 (.cons p67 .nil))) (by decide +kernel)
private theorem p3012473621 : Nat.Prime 3012473621 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (13, 1), (1601, 1), (7237, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p1601 (.cons p7237 .nil))))) (by decide +kernel)
private theorem row13720 : Covered 13720 13721 :=
  one (certified_pair (j:=13720) (d:=627) p3012472367 p3012473621 (by decide +kernel))
private theorem p2143 : Nat.Prime 2143 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p17 .nil)))) (by decide +kernel)
private theorem p368597 : Nat.Prime 368597 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (2143, 1)]) (.cons p2 (.cons p43 (.cons p2143 .nil))) (by decide +kernel)
private theorem p3012911879 : Nat.Prime 3012911879 :=
  certified_prime (a:=29) (f:=[(2, 1), (61, 1), (67, 1), (368597, 1)]) (.cons p2 (.cons p61 (.cons p67 (.cons p368597 .nil)))) (by decide +kernel)
private theorem p753228079 : Nat.Prime 753228079 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (17, 1), (29, 1), (149, 1), (1709, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p29 (.cons p149 (.cons p1709 .nil)))))) (by decide +kernel)
private theorem p3012912317 : Nat.Prime 3012912317 :=
  certified_prime (a:=2) (f:=[(2, 2), (753228079, 1)]) (.cons p2 (.cons p753228079 .nil)) (by decide +kernel)
private theorem row13721 : Covered 13721 13722 :=
  one (certified_pair (j:=13721) (d:=219) p3012911879 p3012912317 (by decide +kernel))
private theorem p3013351147 : Nat.Prime 3013351147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 5), (13, 1), (53, 1), (8999, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p53 (.cons p8999 .nil))))) (by decide +kernel)
private theorem p2371 : Nat.Prime 2371 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (79, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p79 .nil)))) (by decide +kernel)
private theorem p3013351321 : Nat.Prime 3013351321 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (17, 1), (89, 1), (2371, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p17 (.cons p89 (.cons p2371 .nil))))))) (by decide +kernel)
private theorem row13722 : Covered 13722 13723 :=
  one (certified_pair (j:=13722) (d:=87) p3013351147 p3013351321 (by decide +kernel))
private theorem p16981 : Nat.Prime 16981 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p283 .nil)))) (by decide +kernel)
private theorem p1528291 : Nat.Prime 1528291 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (5, 1), (16981, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p16981 .nil)))) (by decide +kernel)
private theorem p3013789853 : Nat.Prime 3013789853 :=
  certified_prime (a:=3) (f:=[(2, 2), (17, 1), (29, 1), (1528291, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p1528291 .nil)))) (by decide +kernel)
private theorem p46153 : Nat.Prime 46153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (641, 1)]) (.cons p2 (.cons p3 (.cons p641 .nil))) (by decide +kernel)
private theorem p60275819 : Nat.Prime 60275819 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1), (46153, 1)]) (.cons p2 (.cons p653 (.cons p46153 .nil))) (by decide +kernel)
private theorem p3013790951 : Nat.Prime 3013790951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (60275819, 1)]) (.cons p2 (.cons p5 (.cons p60275819 .nil))) (by decide +kernel)
private theorem row13723 : Covered 13723 13724 :=
  one (certified_pair (j:=13723) (d:=549) p3013789853 p3013790951 (by decide +kernel))
private theorem p4793 : Nat.Prime 4793 :=
  certified_prime (a:=3) (f:=[(2, 3), (599, 1)]) (.cons p2 (.cons p599 .nil)) (by decide +kernel)
private theorem p9587 : Nat.Prime 9587 :=
  certified_prime (a:=2) (f:=[(2, 1), (4793, 1)]) (.cons p2 (.cons p4793 .nil)) (by decide +kernel)
private theorem p39301 : Nat.Prime 39301 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 1), (5, 2), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p131 .nil)))) (by decide +kernel)
private theorem p3014229497 : Nat.Prime 3014229497 :=
  certified_prime (a:=3) (f:=[(2, 3), (9587, 1), (39301, 1)]) (.cons p2 (.cons p9587 (.cons p39301 .nil))) (by decide +kernel)
private theorem p21481 : Nat.Prime 21481 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p179 .nil)))) (by decide +kernel)
private theorem p214811 : Nat.Prime 214811 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (21481, 1)]) (.cons p2 (.cons p5 (.cons p21481 .nil))) (by decide +kernel)
private theorem p1718489 : Nat.Prime 1718489 :=
  certified_prime (a:=3) (f:=[(2, 3), (214811, 1)]) (.cons p2 (.cons p214811 .nil)) (by decide +kernel)
private theorem p3014229707 : Nat.Prime 3014229707 :=
  certified_prime (a:=2) (f:=[(2, 1), (877, 1), (1718489, 1)]) (.cons p2 (.cons p877 (.cons p1718489 .nil))) (by decide +kernel)
private theorem row13724 : Covered 13724 13725 :=
  one (certified_pair (j:=13724) (d:=105) p3014229497 p3014229707 (by decide +kernel))
private theorem p3014668561 : Nat.Prime 3014668561 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (5, 1), (137, 1), (277, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p137 (.cons p277 (.cons p331 .nil)))))) (by decide +kernel)
private theorem p167481617 : Nat.Prime 167481617 :=
  certified_prime (a:=3) (f:=[(2, 4), (71, 1), (379, 1), (389, 1)]) (.cons p2 (.cons p71 (.cons p379 (.cons p389 .nil)))) (by decide +kernel)
private theorem p3014669107 : Nat.Prime 3014669107 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (167481617, 1)]) (.cons p2 (.cons p3 (.cons p167481617 .nil))) (by decide +kernel)
private theorem row13725 : Covered 13725 13726 :=
  one (certified_pair (j:=13725) (d:=273) p3014668561 p3014669107 (by decide +kernel))
private theorem p100183 : Nat.Prime 100183 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (59, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p283 .nil)))) (by decide +kernel)
private theorem p7213177 : Nat.Prime 7213177 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (100183, 1)]) (.cons p2 (.cons p3 (.cons p100183 .nil))) (by decide +kernel)
private theorem p3015107987 : Nat.Prime 3015107987 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (19, 1), (7213177, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p7213177 .nil)))) (by decide +kernel)
private theorem p26920609 : Nat.Prime 26920609 :=
  certified_prime (a:=19) (f:=[(2, 5), (3, 1), (11, 1), (13, 1), (37, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p13 (.cons p37 (.cons p53 .nil)))))) (by decide +kernel)
private theorem p3015108209 : Nat.Prime 3015108209 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (26920609, 1)]) (.cons p2 (.cons p7 (.cons p26920609 .nil))) (by decide +kernel)
private theorem row13726 : Covered 13726 13727 :=
  one (certified_pair (j:=13726) (d:=111) p3015107987 p3015108209 (by decide +kernel))
private theorem p10103 : Nat.Prime 10103 :=
  certified_prime (a:=5) (f:=[(2, 1), (5051, 1)]) (.cons p2 (.cons p5051 .nil)) (by decide +kernel)
private theorem p1050713 : Nat.Prime 1050713 :=
  certified_prime (a:=3) (f:=[(2, 3), (13, 1), (10103, 1)]) (.cons p2 (.cons p13 (.cons p10103 .nil))) (by decide +kernel)
private theorem p3015546311 : Nat.Prime 3015546311 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (41, 1), (1050713, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p41 (.cons p1050713 .nil))))) (by decide +kernel)
private theorem p26183 : Nat.Prime 26183 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (19, 1), (53, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p53 .nil)))) (by decide +kernel)
private theorem p28793 : Nat.Prime 28793 :=
  certified_prime (a:=3) (f:=[(2, 3), (59, 1), (61, 1)]) (.cons p2 (.cons p59 (.cons p61 .nil))) (by decide +kernel)
private theorem p3015548477 : Nat.Prime 3015548477 :=
  certified_prime (a:=2) (f:=[(2, 2), (26183, 1), (28793, 1)]) (.cons p2 (.cons p26183 (.cons p28793 .nil))) (by decide +kernel)
private theorem row13727 : Covered 13727 13728 :=
  one (certified_pair (j:=13727) (d:=1083) p3015546311 p3015548477 (by decide +kernel))
private theorem p1549 : Nat.Prime 1549 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (43, 1)]) (.cons p2 (.cons p3 (.cons p43 .nil))) (by decide +kernel)
private theorem p1699 : Nat.Prime 1699 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (283, 1)]) (.cons p2 (.cons p3 (.cons p283 .nil))) (by decide +kernel)
private theorem p3015986647 : Nat.Prime 3015986647 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (191, 1), (1549, 1), (1699, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p1549 (.cons p1699 .nil))))) (by decide +kernel)
private theorem p5737 : Nat.Prime 5737 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (239, 1)]) (.cons p2 (.cons p3 (.cons p239 .nil))) (by decide +kernel)
private theorem p3015986797 : Nat.Prime 3015986797 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (17, 1), (859, 1), (5737, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p859 (.cons p5737 .nil))))) (by decide +kernel)
private theorem row13728 : Covered 13728 13729 :=
  one (certified_pair (j:=13728) (d:=75) p3015986647 p3015986797 (by decide +kernel))
private theorem p3701 : Nat.Prime 3701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (37, 1)]) (.cons p2 (.cons p5 (.cons p37 .nil))) (by decide +kernel)
private theorem p140639 : Nat.Prime 140639 :=
  certified_prime (a:=7) (f:=[(2, 1), (19, 1), (3701, 1)]) (.cons p2 (.cons p19 (.cons p3701 .nil))) (by decide +kernel)
private theorem p215458949 : Nat.Prime 215458949 :=
  certified_prime (a:=2) (f:=[(2, 2), (383, 1), (140639, 1)]) (.cons p2 (.cons p383 (.cons p140639 .nil))) (by decide +kernel)
private theorem p3016425287 : Nat.Prime 3016425287 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (215458949, 1)]) (.cons p2 (.cons p7 (.cons p215458949 .nil))) (by decide +kernel)
private theorem p1373 : Nat.Prime 1373 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 3)]) (.cons p2 (.cons p7 .nil)) (by decide +kernel)
private theorem p3789481 : Nat.Prime 3789481 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 1), (5, 1), (23, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p1373 .nil))))) (by decide +kernel)
private theorem p3016426877 : Nat.Prime 3016426877 :=
  certified_prime (a:=2) (f:=[(2, 2), (199, 1), (3789481, 1)]) (.cons p2 (.cons p199 (.cons p3789481 .nil))) (by decide +kernel)
private theorem row13729 : Covered 13729 13730 :=
  one (certified_pair (j:=13729) (d:=795) p3016425287 p3016426877 (by decide +kernel))
private theorem p2081 : Nat.Prime 2081 :=
  certified_prime (a:=3) (f:=[(2, 5), (5, 1), (13, 1)]) (.cons p2 (.cons p5 (.cons p13 .nil))) (by decide +kernel)
private theorem p16649 : Nat.Prime 16649 :=
  certified_prime (a:=3) (f:=[(2, 3), (2081, 1)]) (.cons p2 (.cons p2081 .nil)) (by decide +kernel)
private theorem p1508432699 : Nat.Prime 1508432699 :=
  certified_prime (a:=2) (f:=[(2, 1), (89, 1), (509, 1), (16649, 1)]) (.cons p2 (.cons p89 (.cons p509 (.cons p16649 .nil)))) (by decide +kernel)
private theorem p3016865399 : Nat.Prime 3016865399 :=
  certified_prime (a:=7) (f:=[(2, 1), (1508432699, 1)]) (.cons p2 (.cons p1508432699 .nil)) (by decide +kernel)
private theorem p85931 : Nat.Prime 85931 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (661, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p661 .nil)))) (by decide +kernel)
private theorem p3016865549 : Nat.Prime 3016865549 :=
  certified_prime (a:=2) (f:=[(2, 2), (67, 1), (131, 1), (85931, 1)]) (.cons p2 (.cons p67 (.cons p131 (.cons p85931 .nil)))) (by decide +kernel)
private theorem row13730 : Covered 13730 13731 :=
  one (certified_pair (j:=13730) (d:=75) p3016865399 p3016865549 (by decide +kernel))
private theorem p5028841 : Nat.Prime 5028841 :=
  certified_prime (a:=14) (f:=[(2, 3), (3, 2), (5, 1), (61, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p61 (.cons p229 .nil))))) (by decide +kernel)
private theorem p502884101 : Nat.Prime 502884101 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 2), (5028841, 1)]) (.cons p2 (.cons p5 (.cons p5028841 .nil))) (by decide +kernel)
private theorem p3017304607 : Nat.Prime 3017304607 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (502884101, 1)]) (.cons p2 (.cons p3 (.cons p502884101 .nil))) (by decide +kernel)
private theorem p80513 : Nat.Prime 80513 :=
  certified_prime (a:=3) (f:=[(2, 7), (17, 1), (37, 1)]) (.cons p2 (.cons p17 (.cons p37 .nil))) (by decide +kernel)
private theorem p3017305189 : Nat.Prime 3017305189 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 3), (347, 1), (80513, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p80513 .nil)))) (by decide +kernel)
private theorem row13731 : Covered 13731 13732 :=
  one (certified_pair (j:=13731) (d:=291) p3017304607 p3017305189 (by decide +kernel))
private theorem p1249 : Nat.Prime 1249 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p13 .nil))) (by decide +kernel)
private theorem p10551553 : Nat.Prime 10551553 :=
  certified_prime (a:=7) (f:=[(2, 8), (3, 1), (11, 1), (1249, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p1249 .nil)))) (by decide +kernel)
private theorem p3017744159 : Nat.Prime 3017744159 :=
  certified_prime (a:=22) (f:=[(2, 1), (11, 1), (13, 1), (10551553, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p10551553 .nil)))) (by decide +kernel)
private theorem p8290507 : Nat.Prime 8290507 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 2), (163, 1), (173, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p163 (.cons p173 .nil))))) (by decide +kernel)
private theorem p3017744549 : Nat.Prime 3017744549 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (8290507, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p8290507 .nil)))) (by decide +kernel)
private theorem row13732 : Covered 13732 13733 :=
  one (certified_pair (j:=13732) (d:=195) p3017744159 p3017744549 (by decide +kernel))
private theorem p1423 : Nat.Prime 1423 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (79, 1)]) (.cons p2 (.cons p3 (.cons p79 .nil))) (by decide +kernel)
private theorem p6036367 : Nat.Prime 6036367 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (101, 1), (1423, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p101 (.cons p1423 .nil))))) (by decide +kernel)
private theorem p60363671 : Nat.Prime 60363671 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (6036367, 1)]) (.cons p2 (.cons p5 (.cons p6036367 .nil))) (by decide +kernel)
private theorem p3018183551 : Nat.Prime 3018183551 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (60363671, 1)]) (.cons p2 (.cons p5 (.cons p60363671 .nil))) (by decide +kernel)
private theorem p2239009 : Nat.Prime 2239009 :=
  certified_prime (a:=13) (f:=[(2, 5), (3, 1), (83, 1), (281, 1)]) (.cons p2 (.cons p3 (.cons p83 (.cons p281 .nil)))) (by decide +kernel)
private theorem p3018184133 : Nat.Prime 3018184133 :=
  certified_prime (a:=2) (f:=[(2, 2), (337, 1), (2239009, 1)]) (.cons p2 (.cons p337 (.cons p2239009 .nil))) (by decide +kernel)
private theorem row13733 : Covered 13733 13734 :=
  one (certified_pair (j:=13733) (d:=291) p3018183551 p3018184133 (by decide +kernel))
private theorem p14081 : Nat.Prime 14081 :=
  certified_prime (a:=3) (f:=[(2, 8), (5, 1), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p28163 : Nat.Prime 28163 :=
  certified_prime (a:=2) (f:=[(2, 1), (14081, 1)]) (.cons p2 (.cons p14081 .nil)) (by decide +kernel)
private theorem p3018622993 : Nat.Prime 3018622993 :=
  certified_prime (a:=23) (f:=[(2, 4), (3, 1), (7, 1), (11, 1), (29, 1), (28163, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p29 (.cons p28163 .nil)))))) (by decide +kernel)
private theorem p59929 : Nat.Prime 59929 :=
  certified_prime (a:=19) (f:=[(2, 3), (3, 1), (11, 1), (227, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p227 .nil)))) (by decide +kernel)
private theorem p3018623731 : Nat.Prime 3018623731 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (5, 1), (23, 1), (73, 1), (59929, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p73 (.cons p59929 .nil)))))) (by decide +kernel)
private theorem row13734 : Covered 13734 13735 :=
  one (certified_pair (j:=13734) (d:=369) p3018622993 p3018623731 (by decide +kernel))
private theorem p61483 : Nat.Prime 61483 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (10247, 1)]) (.cons p2 (.cons p3 (.cons p10247 .nil))) (by decide +kernel)
private theorem p2213389 : Nat.Prime 2213389 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (61483, 1)]) (.cons p2 (.cons p3 (.cons p61483 .nil))) (by decide +kernel)
private theorem p48694559 : Nat.Prime 48694559 :=
  certified_prime (a:=7) (f:=[(2, 1), (11, 1), (2213389, 1)]) (.cons p2 (.cons p11 (.cons p2213389 .nil))) (by decide +kernel)
private theorem p3019062659 : Nat.Prime 3019062659 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (48694559, 1)]) (.cons p2 (.cons p31 (.cons p48694559 .nil))) (by decide +kernel)
private theorem p3019063169 : Nat.Prime 3019063169 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (23, 1), (53, 1), (1759, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p53 (.cons p1759 .nil))))) (by decide +kernel)
private theorem row13735 : Covered 13735 13736 :=
  one (certified_pair (j:=13735) (d:=255) p3019062659 p3019063169 (by decide +kernel))
private theorem p309629 : Nat.Prime 309629 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (31, 1), (227, 1)]) (.cons p2 (.cons p11 (.cons p31 (.cons p227 .nil)))) (by decide +kernel)
private theorem p3019502009 : Nat.Prime 3019502009 :=
  certified_prime (a:=3) (f:=[(2, 3), (23, 1), (53, 1), (309629, 1)]) (.cons p2 (.cons p23 (.cons p53 (.cons p309629 .nil)))) (by decide +kernel)
private theorem p8237 : Nat.Prime 8237 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (71, 1)]) (.cons p2 (.cons p29 (.cons p71 .nil))) (by decide +kernel)
private theorem p183289 : Nat.Prime 183289 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (7, 1), (1091, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1091 .nil)))) (by decide +kernel)
private theorem p3019502987 : Nat.Prime 3019502987 :=
  certified_prime (a:=2) (f:=[(2, 1), (8237, 1), (183289, 1)]) (.cons p2 (.cons p8237 (.cons p183289 .nil))) (by decide +kernel)
private theorem row13736 : Covered 13736 13737 :=
  one (certified_pair (j:=13736) (d:=489) p3019502009 p3019502987 (by decide +kernel))
private theorem p35951689 : Nat.Prime 35951689 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 4), (109, 1), (509, 1)]) (.cons p2 (.cons p3 (.cons p109 (.cons p509 .nil)))) (by decide +kernel)
private theorem p3019941877 : Nat.Prime 3019941877 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (35951689, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p35951689 .nil)))) (by decide +kernel)
private theorem p1118497 : Nat.Prime 1118497 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (61, 1), (191, 1)]) (.cons p2 (.cons p3 (.cons p61 (.cons p191 .nil)))) (by decide +kernel)
private theorem p6710983 : Nat.Prime 6710983 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1118497, 1)]) (.cons p2 (.cons p3 (.cons p1118497 .nil))) (by decide +kernel)
private theorem p3019942351 : Nat.Prime 3019942351 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (6710983, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6710983 .nil)))) (by decide +kernel)
private theorem row13737 : Covered 13737 13738 :=
  one (certified_pair (j:=13737) (d:=237) p3019941877 p3019942351 (by decide +kernel))
private theorem p1087 : Nat.Prime 1087 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p181 .nil))) (by decide +kernel)
private theorem p3020381681 : Nat.Prime 3020381681 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (47, 1), (739, 1), (1087, 1)]) (.cons p2 (.cons p5 (.cons p47 (.cons p739 (.cons p1087 .nil))))) (by decide +kernel)
private theorem p777247 : Nat.Prime 777247 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (281, 1), (461, 1)]) (.cons p2 (.cons p3 (.cons p281 (.cons p461 .nil)))) (by decide +kernel)
private theorem p3020381843 : Nat.Prime 3020381843 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (67, 1), (777247, 1)]) (.cons p2 (.cons p29 (.cons p67 (.cons p777247 .nil)))) (by decide +kernel)
private theorem row13738 : Covered 13738 13739 :=
  one (certified_pair (j:=13738) (d:=81) p3020381681 p3020381843 (by decide +kernel))
private theorem p3020821277 : Nat.Prime 3020821277 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (79, 1), (463, 1), (1877, 1)]) (.cons p2 (.cons p11 (.cons p79 (.cons p463 (.cons p1877 .nil))))) (by decide +kernel)
private theorem p34259 : Nat.Prime 34259 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (2447, 1)]) (.cons p2 (.cons p7 (.cons p2447 .nil))) (by decide +kernel)
private theorem p137310073 : Nat.Prime 137310073 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (167, 1), (34259, 1)]) (.cons p2 (.cons p3 (.cons p167 (.cons p34259 .nil)))) (by decide +kernel)
private theorem p3020821607 : Nat.Prime 3020821607 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (137310073, 1)]) (.cons p2 (.cons p11 (.cons p137310073 .nil))) (by decide +kernel)
private theorem row13739 : Covered 13739 13740 :=
  one (certified_pair (j:=13739) (d:=165) p3020821277 p3020821607 (by decide +kernel))
private theorem p3021261127 : Nat.Prime 3021261127 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (13, 1), (269, 1), (311, 1), (463, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p269 (.cons p311 (.cons p463 .nil)))))) (by decide +kernel)
private theorem p248051 : Nat.Prime 248051 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 2), (11, 2), (41, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p41 .nil)))) (by decide +kernel)
private theorem p3021261181 : Nat.Prime 3021261181 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (5, 1), (7, 1), (29, 1), (248051, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p29 (.cons p248051 .nil)))))) (by decide +kernel)
private theorem row13740 : Covered 13740 13741 :=
  one (certified_pair (j:=13740) (d:=27) p3021261127 p3021261181 (by decide +kernel))
private theorem p326741 : Nat.Prime 326741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (17, 1), (31, 2)]) (.cons p2 (.cons p5 (.cons p17 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3021700769 : Nat.Prime 3021700769 :=
  certified_prime (a:=3) (f:=[(2, 5), (17, 2), (326741, 1)]) (.cons p2 (.cons p17 (.cons p326741 .nil))) (by decide +kernel)
private theorem p3021701027 : Nat.Prime 3021701027 :=
  certified_prime (a:=2) (f:=[(2, 1), (193, 1), (461, 1), (16981, 1)]) (.cons p2 (.cons p193 (.cons p461 (.cons p16981 .nil)))) (by decide +kernel)
private theorem row13741 : Covered 13741 13742 :=
  one (certified_pair (j:=13741) (d:=129) p3021700769 p3021701027 (by decide +kernel))
private theorem p16301 : Nat.Prime 16301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (163, 1)]) (.cons p2 (.cons p5 (.cons p163 .nil))) (by decide +kernel)
private theorem p11587 : Nat.Prime 11587 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (1931, 1)]) (.cons p2 (.cons p3 (.cons p1931 .nil))) (by decide +kernel)
private theorem p46349 : Nat.Prime 46349 :=
  certified_prime (a:=2) (f:=[(2, 2), (11587, 1)]) (.cons p2 (.cons p11587 .nil)) (by decide +kernel)
private theorem p3022140197 : Nat.Prime 3022140197 :=
  certified_prime (a:=2) (f:=[(2, 2), (16301, 1), (46349, 1)]) (.cons p2 (.cons p16301 (.cons p46349 .nil))) (by decide +kernel)
private theorem p1233527 : Nat.Prime 1233527 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (41, 1), (307, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p307 .nil)))) (by decide +kernel)
private theorem p3022141151 : Nat.Prime 3022141151 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (7, 2), (1233527, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p1233527 .nil)))) (by decide +kernel)
private theorem row13742 : Covered 13742 13743 :=
  one (certified_pair (j:=13742) (d:=477) p3022140197 p3022141151 (by decide +kernel))
private theorem p12594083 : Nat.Prime 12594083 :=
  certified_prime (a:=2) (f:=[(2, 1), (127, 1), (179, 1), (277, 1)]) (.cons p2 (.cons p127 (.cons p179 (.cons p277 .nil)))) (by decide +kernel)
private theorem p251881661 : Nat.Prime 251881661 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (12594083, 1)]) (.cons p2 (.cons p5 (.cons p12594083 .nil))) (by decide +kernel)
private theorem p3022579933 : Nat.Prime 3022579933 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (251881661, 1)]) (.cons p2 (.cons p3 (.cons p251881661 .nil))) (by decide +kernel)
private theorem p59723 : Nat.Prime 59723 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (2297, 1)]) (.cons p2 (.cons p13 (.cons p2297 .nil))) (by decide +kernel)
private theorem p3022581031 : Nat.Prime 3022581031 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (241, 1), (59723, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p241 (.cons p59723 .nil)))))) (by decide +kernel)
private theorem row13743 : Covered 13743 13744 :=
  one (certified_pair (j:=13743) (d:=549) p3022579933 p3022581031 (by decide +kernel))
private theorem p2026153 : Nat.Prime 2026153 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (107, 1), (263, 1)]) (.cons p2 (.cons p3 (.cons p107 (.cons p263 .nil)))) (by decide +kernel)
private theorem p3023020277 : Nat.Prime 3023020277 :=
  certified_prime (a:=2) (f:=[(2, 2), (373, 1), (2026153, 1)]) (.cons p2 (.cons p373 (.cons p2026153 .nil))) (by decide +kernel)
private theorem p15199 : Nat.Prime 15199 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (17, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p149 .nil)))) (by decide +kernel)
private theorem p48758393 : Nat.Prime 48758393 :=
  certified_prime (a:=3) (f:=[(2, 3), (401, 1), (15199, 1)]) (.cons p2 (.cons p401 (.cons p15199 .nil))) (by decide +kernel)
private theorem p3023020367 : Nat.Prime 3023020367 :=
  certified_prime (a:=5) (f:=[(2, 1), (31, 1), (48758393, 1)]) (.cons p2 (.cons p31 (.cons p48758393 .nil))) (by decide +kernel)
private theorem row13744 : Covered 13744 13745 :=
  one (certified_pair (j:=13744) (d:=45) p3023020277 p3023020367 (by decide +kernel))
private theorem p1523 : Nat.Prime 1523 :=
  certified_prime (a:=2) (f:=[(2, 1), (761, 1)]) (.cons p2 (.cons p761 .nil)) (by decide +kernel)
private theorem p8638457 : Nat.Prime 8638457 :=
  certified_prime (a:=3) (f:=[(2, 3), (709, 1), (1523, 1)]) (.cons p2 (.cons p709 (.cons p1523 .nil))) (by decide +kernel)
private theorem p3023459951 : Nat.Prime 3023459951 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 2), (7, 1), (8638457, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p8638457 .nil)))) (by decide +kernel)
private theorem p3300721 : Nat.Prime 3300721 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 1), (5, 1), (17, 1), (809, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p809 .nil))))) (by decide +kernel)
private theorem p3023460437 : Nat.Prime 3023460437 :=
  certified_prime (a:=2) (f:=[(2, 2), (229, 1), (3300721, 1)]) (.cons p2 (.cons p229 (.cons p3300721 .nil))) (by decide +kernel)
private theorem row13745 : Covered 13745 13746 :=
  one (certified_pair (j:=13745) (d:=243) p3023459951 p3023460437 (by decide +kernel))
private theorem p556273 : Nat.Prime 556273 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 2), (3863, 1)]) (.cons p2 (.cons p3 (.cons p3863 .nil))) (by decide +kernel)
private theorem p3023900029 : Nat.Prime 3023900029 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (151, 1), (556273, 1)]) (.cons p2 (.cons p3 (.cons p151 (.cons p556273 .nil)))) (by decide +kernel)
private theorem p3023900167 : Nat.Prime 3023900167 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (7, 1), (6961, 1), (10343, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p6961 (.cons p10343 .nil))))) (by decide +kernel)
private theorem row13746 : Covered 13746 13747 :=
  one (certified_pair (j:=13746) (d:=69) p3023900029 p3023900167 (by decide +kernel))
private theorem p282913 : Nat.Prime 282913 :=
  certified_prime (a:=5) (f:=[(2, 5), (3, 1), (7, 1), (421, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p421 .nil)))) (by decide +kernel)
private theorem p3024339971 : Nat.Prime 3024339971 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1069, 1), (282913, 1)]) (.cons p2 (.cons p5 (.cons p1069 (.cons p282913 .nil)))) (by decide +kernel)
private theorem p89839 : Nat.Prime 89839 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p3024340097 : Nat.Prime 3024340097 :=
  certified_prime (a:=3) (f:=[(2, 7), (263, 1), (89839, 1)]) (.cons p2 (.cons p263 (.cons p89839 .nil))) (by decide +kernel)
private theorem row13747 : Covered 13747 13748 :=
  one (certified_pair (j:=13747) (d:=63) p3024339971 p3024340097 (by decide +kernel))
private theorem p3024779951 : Nat.Prime 3024779951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (211, 1), (409, 1), (701, 1)]) (.cons p2 (.cons p5 (.cons p211 (.cons p409 (.cons p701 .nil))))) (by decide +kernel)
private theorem p596839 : Nat.Prime 596839 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (11, 1), (9043, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p9043 .nil)))) (by decide +kernel)
private theorem p3024780053 : Nat.Prime 3024780053 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (181, 1), (596839, 1)]) (.cons p2 (.cons p7 (.cons p181 (.cons p596839 .nil)))) (by decide +kernel)
private theorem row13748 : Covered 13748 13749 :=
  one (certified_pair (j:=13748) (d:=51) p3024779951 p3024780053 (by decide +kernel))
private theorem p168067777 : Nat.Prime 168067777 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (191, 1), (4583, 1)]) (.cons p2 (.cons p3 (.cons p191 (.cons p4583 .nil)))) (by decide +kernel)
private theorem p3025219987 : Nat.Prime 3025219987 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (168067777, 1)]) (.cons p2 (.cons p3 (.cons p168067777 .nil))) (by decide +kernel)
private theorem p3025220017 : Nat.Prime 3025220017 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (7, 2), (13, 1), (163, 1), (607, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 (.cons p163 (.cons p607 .nil)))))) (by decide +kernel)
private theorem row13749 : Covered 13749 13750 :=
  one (certified_pair (j:=13749) (d:=15) p3025219987 p3025220017 (by decide +kernel))
private theorem p11071 : Nat.Prime 11071 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (5, 1), (41, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p41 .nil)))) (by decide +kernel)
private theorem p1512830009 : Nat.Prime 1512830009 :=
  certified_prime (a:=3) (f:=[(2, 3), (19, 1), (29, 1), (31, 1), (11071, 1)]) (.cons p2 (.cons p19 (.cons p29 (.cons p31 (.cons p11071 .nil))))) (by decide +kernel)
private theorem p3025660019 : Nat.Prime 3025660019 :=
  certified_prime (a:=2) (f:=[(2, 1), (1512830009, 1)]) (.cons p2 (.cons p1512830009 .nil)) (by decide +kernel)
private theorem p1009 : Nat.Prime 1009 :=
  certified_prime (a:=11) (f:=[(2, 4), (3, 2), (7, 1)]) (.cons p2 (.cons p3 (.cons p7 .nil))) (by decide +kernel)
private theorem p187417 : Nat.Prime 187417 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 2), (19, 1), (137, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 .nil)))) (by decide +kernel)
private theorem p3025660049 : Nat.Prime 3025660049 :=
  certified_prime (a:=3) (f:=[(2, 4), (1009, 1), (187417, 1)]) (.cons p2 (.cons p1009 (.cons p187417 .nil))) (by decide +kernel)
private theorem row13750 : Covered 13750 13751 :=
  one (certified_pair (j:=13750) (d:=15) p3025660019 p3025660049 (by decide +kernel))
private theorem p3026099567 : Nat.Prime 3026099567 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 2), (137, 1), (263, 1), (857, 1)]) (.cons p2 (.cons p7 (.cons p137 (.cons p263 (.cons p857 .nil))))) (by decide +kernel)
private theorem p32911 : Nat.Prime 32911 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (1097, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p1097 .nil)))) (by decide +kernel)
private theorem p3026100629 : Nat.Prime 3026100629 :=
  certified_prime (a:=2) (f:=[(2, 2), (127, 1), (181, 1), (32911, 1)]) (.cons p2 (.cons p127 (.cons p181 (.cons p32911 .nil)))) (by decide +kernel)
private theorem row13751 : Covered 13751 13752 :=
  one (certified_pair (j:=13751) (d:=531) p3026099567 p3026100629 (by decide +kernel))
private theorem p3067 : Nat.Prime 3067 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (7, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p73 .nil)))) (by decide +kernel)
private theorem p41117 : Nat.Prime 41117 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (541, 1)]) (.cons p2 (.cons p19 (.cons p541 .nil))) (by decide +kernel)
private theorem p252211679 : Nat.Prime 252211679 :=
  certified_prime (a:=11) (f:=[(2, 1), (3067, 1), (41117, 1)]) (.cons p2 (.cons p3067 (.cons p41117 .nil))) (by decide +kernel)
private theorem p3026540149 : Nat.Prime 3026540149 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (252211679, 1)]) (.cons p2 (.cons p3 (.cons p252211679 .nil))) (by decide +kernel)
private theorem p21931451 : Nat.Prime 21931451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (433, 1), (1013, 1)]) (.cons p2 (.cons p5 (.cons p433 (.cons p1013 .nil)))) (by decide +kernel)
private theorem p3026540239 : Nat.Prime 3026540239 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (21931451, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p21931451 .nil)))) (by decide +kernel)
private theorem row13752 : Covered 13752 13753 :=
  one (certified_pair (j:=13752) (d:=45) p3026540149 p3026540239 (by decide +kernel))
private theorem p3026980091 : Nat.Prime 3026980091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (23, 1), (163, 1), (263, 1), (307, 1)]) (.cons p2 (.cons p5 (.cons p23 (.cons p163 (.cons p263 (.cons p307 .nil)))))) (by decide +kernel)
private theorem p10567 : Nat.Prime 10567 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (587, 1)]) (.cons p2 (.cons p3 (.cons p587 .nil))) (by decide +kernel)
private theorem p3026980553 : Nat.Prime 3026980553 :=
  certified_prime (a:=3) (f:=[(2, 3), (61, 1), (587, 1), (10567, 1)]) (.cons p2 (.cons p61 (.cons p587 (.cons p10567 .nil)))) (by decide +kernel)
private theorem row13753 : Covered 13753 13754 :=
  one (certified_pair (j:=13753) (d:=231) p3026980091 p3026980553 (by decide +kernel))
private theorem p12041 : Nat.Prime 12041 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (7, 1), (43, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43 .nil)))) (by decide +kernel)
private theorem p17959 : Nat.Prime 17959 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (41, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p73 .nil)))) (by decide +kernel)
private theorem p3027420467 : Nat.Prime 3027420467 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (12041, 1), (17959, 1)]) (.cons p2 (.cons p7 (.cons p12041 (.cons p17959 .nil)))) (by decide +kernel)
private theorem p34019 : Nat.Prime 34019 :=
  certified_prime (a:=2) (f:=[(2, 1), (73, 1), (233, 1)]) (.cons p2 (.cons p73 (.cons p233 .nil))) (by decide +kernel)
private theorem p1837027 : Nat.Prime 1837027 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 3), (34019, 1)]) (.cons p2 (.cons p3 (.cons p34019 .nil))) (by decide +kernel)
private theorem p3027420497 : Nat.Prime 3027420497 :=
  certified_prime (a:=3) (f:=[(2, 4), (103, 1), (1837027, 1)]) (.cons p2 (.cons p103 (.cons p1837027 .nil))) (by decide +kernel)
private theorem row13754 : Covered 13754 13755 :=
  one (certified_pair (j:=13754) (d:=15) p3027420467 p3027420497 (by decide +kernel))
private theorem p1783 : Nat.Prime 1783 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 4), (11, 1)]) (.cons p2 (.cons p3 (.cons p11 .nil))) (by decide +kernel)
private theorem p552731 : Nat.Prime 552731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (31, 1), (1783, 1)]) (.cons p2 (.cons p5 (.cons p31 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p3027860419 : Nat.Prime 3027860419 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (83, 1), (552731, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p83 (.cons p552731 .nil))))) (by decide +kernel)
private theorem p15149 : Nat.Prime 15149 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (541, 1)]) (.cons p2 (.cons p7 (.cons p541 .nil))) (by decide +kernel)
private theorem p3027860929 : Nat.Prime 3027860929 :=
  certified_prime (a:=13) (f:=[(2, 6), (3, 2), (347, 1), (15149, 1)]) (.cons p2 (.cons p3 (.cons p347 (.cons p15149 .nil)))) (by decide +kernel)
private theorem row13755 : Covered 13755 13756 :=
  one (certified_pair (j:=13755) (d:=255) p3027860419 p3027860929 (by decide +kernel))
private theorem p1307 : Nat.Prime 1307 :=
  certified_prime (a:=2) (f:=[(2, 1), (653, 1)]) (.cons p2 (.cons p653 .nil)) (by decide +kernel)
private theorem p3028300703 : Nat.Prime 3028300703 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (359, 1), (461, 1), (1307, 1)]) (.cons p2 (.cons p7 (.cons p359 (.cons p461 (.cons p1307 .nil))))) (by decide +kernel)
private theorem p1999 : Nat.Prime 1999 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p3028301093 : Nat.Prime 3028301093 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (31, 1), (643, 1), (1999, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p643 (.cons p1999 .nil))))) (by decide +kernel)
private theorem row13756 : Covered 13756 13757 :=
  one (certified_pair (j:=13756) (d:=195) p3028300703 p3028301093 (by decide +kernel))
private theorem p2207 : Nat.Prime 2207 :=
  certified_prime (a:=5) (f:=[(2, 1), (1103, 1)]) (.cons p2 (.cons p1103 .nil)) (by decide +kernel)
private theorem p3028741139 : Nat.Prime 3028741139 :=
  certified_prime (a:=2) (f:=[(2, 1), (263, 1), (2207, 1), (2609, 1)]) (.cons p2 (.cons p263 (.cons p2207 (.cons p2609 .nil)))) (by decide +kernel)
private theorem p7759 : Nat.Prime 7759 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (431, 1)]) (.cons p2 (.cons p3 (.cons p431 .nil))) (by decide +kernel)
private theorem p3028741169 : Nat.Prime 3028741169 :=
  certified_prime (a:=3) (f:=[(2, 4), (31, 1), (787, 1), (7759, 1)]) (.cons p2 (.cons p31 (.cons p787 (.cons p7759 .nil)))) (by decide +kernel)
private theorem row13757 : Covered 13757 13758 :=
  one (certified_pair (j:=13757) (d:=15) p3028741139 p3028741169 (by decide +kernel))
private theorem p3029180677 : Nat.Prime 3029180677 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (37, 1), (911, 1), (7489, 1)]) (.cons p2 (.cons p3 (.cons p37 (.cons p911 (.cons p7489 .nil))))) (by decide +kernel)
private theorem p541699 : Nat.Prime 541699 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (137, 1), (659, 1)]) (.cons p2 (.cons p3 (.cons p137 (.cons p659 .nil)))) (by decide +kernel)
private theorem p2166797 : Nat.Prime 2166797 :=
  certified_prime (a:=2) (f:=[(2, 2), (541699, 1)]) (.cons p2 (.cons p541699 .nil)) (by decide +kernel)
private theorem p3029182207 : Nat.Prime 3029182207 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (233, 1), (2166797, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p2166797 .nil)))) (by decide +kernel)
private theorem row13758 : Covered 13758 13759 :=
  one (certified_pair (j:=13758) (d:=765) p3029180677 p3029182207 (by decide +kernel))
private theorem p501593 : Nat.Prime 501593 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 2), (53, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p151481087 : Nat.Prime 151481087 :=
  certified_prime (a:=5) (f:=[(2, 1), (151, 1), (501593, 1)]) (.cons p2 (.cons p151 (.cons p501593 .nil))) (by decide +kernel)
private theorem p3029621741 : Nat.Prime 3029621741 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (151481087, 1)]) (.cons p2 (.cons p5 (.cons p151481087 .nil))) (by decide +kernel)
private theorem p3029621783 : Nat.Prime 3029621783 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (17, 1), (19, 1), (617, 1), (691, 1)]) (.cons p2 (.cons p11 (.cons p17 (.cons p19 (.cons p617 (.cons p691 .nil)))))) (by decide +kernel)
private theorem row13759 : Covered 13759 13760 :=
  one (certified_pair (j:=13759) (d:=21) p3029621741 p3029621783 (by decide +kernel))
private theorem p378757693 : Nat.Prime 378757693 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (1993, 1), (5279, 1)]) (.cons p2 (.cons p3 (.cons p1993 (.cons p5279 .nil)))) (by decide +kernel)
private theorem p1515030773 : Nat.Prime 1515030773 :=
  certified_prime (a:=2) (f:=[(2, 2), (378757693, 1)]) (.cons p2 (.cons p378757693 .nil)) (by decide +kernel)
private theorem p3030061547 : Nat.Prime 3030061547 :=
  certified_prime (a:=2) (f:=[(2, 1), (1515030773, 1)]) (.cons p2 (.cons p1515030773 .nil)) (by decide +kernel)
private theorem p42131 : Nat.Prime 42131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (383, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p383 .nil)))) (by decide +kernel)
private theorem p2612123 : Nat.Prime 2612123 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (42131, 1)]) (.cons p2 (.cons p31 (.cons p42131 .nil))) (by decide +kernel)
private theorem p3030062681 : Nat.Prime 3030062681 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 1), (29, 1), (2612123, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p2612123 .nil)))) (by decide +kernel)
private theorem row13760 : Covered 13760 13761 :=
  one (certified_pair (j:=13760) (d:=567) p3030061547 p3030062681 (by decide +kernel))
private theorem p8017201 : Nat.Prime 8017201 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 2), (5, 2), (17, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 (.cons p131 .nil))))) (by decide +kernel)
private theorem p3030501979 : Nat.Prime 3030501979 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (7, 1), (8017201, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p8017201 .nil)))) (by decide +kernel)
private theorem p145139 : Nat.Prime 145139 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 2), (1481, 1)]) (.cons p2 (.cons p7 (.cons p1481 .nil))) (by decide +kernel)
private theorem p4354171 : Nat.Prime 4354171 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (145139, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p145139 .nil)))) (by decide +kernel)
private theorem p3030503017 : Nat.Prime 3030503017 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (29, 1), (4354171, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p4354171 .nil)))) (by decide +kernel)
private theorem row13761 : Covered 13761 13762 :=
  one (certified_pair (j:=13761) (d:=519) p3030501979 p3030503017 (by decide +kernel))
private theorem p290209 : Nat.Prime 290209 :=
  certified_prime (a:=11) (f:=[(2, 5), (3, 1), (3023, 1)]) (.cons p2 (.cons p3 (.cons p3023 .nil))) (by decide +kernel)
private theorem p3030942797 : Nat.Prime 3030942797 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (373, 1), (290209, 1)]) (.cons p2 (.cons p7 (.cons p373 (.cons p290209 .nil)))) (by decide +kernel)
private theorem p1268177 : Nat.Prime 1268177 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (13, 2), (67, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p67 .nil)))) (by decide +kernel)
private theorem p3030943031 : Nat.Prime 3030943031 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (239, 1), (1268177, 1)]) (.cons p2 (.cons p5 (.cons p239 (.cons p1268177 .nil)))) (by decide +kernel)
private theorem row13762 : Covered 13762 13763 :=
  one (certified_pair (j:=13762) (d:=117) p3030942797 p3030943031 (by decide +kernel))
private theorem p18307 : Nat.Prime 18307 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 4), (113, 1)]) (.cons p2 (.cons p3 (.cons p113 .nil))) (by decide +kernel)
private theorem p82793 : Nat.Prime 82793 :=
  certified_prime (a:=3) (f:=[(2, 3), (79, 1), (131, 1)]) (.cons p2 (.cons p79 (.cons p131 .nil))) (by decide +kernel)
private theorem p3031382903 : Nat.Prime 3031382903 :=
  certified_prime (a:=5) (f:=[(2, 1), (18307, 1), (82793, 1)]) (.cons p2 (.cons p18307 (.cons p82793 .nil))) (by decide +kernel)
private theorem p120293 : Nat.Prime 120293 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p17 (.cons p29 (.cons p61 .nil)))) (by decide +kernel)
private theorem p15156919 : Nat.Prime 15156919 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (120293, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p120293 .nil)))) (by decide +kernel)
private theorem p151569191 : Nat.Prime 151569191 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (15156919, 1)]) (.cons p2 (.cons p5 (.cons p15156919 .nil))) (by decide +kernel)
private theorem p3031383821 : Nat.Prime 3031383821 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (151569191, 1)]) (.cons p2 (.cons p5 (.cons p151569191 .nil))) (by decide +kernel)
private theorem row13763 : Covered 13763 13764 :=
  one (certified_pair (j:=13763) (d:=459) p3031382903 p3031383821 (by decide +kernel))
private theorem p1760641 : Nat.Prime 1760641 :=
  certified_prime (a:=31) (f:=[(2, 7), (3, 1), (5, 1), (7, 1), (131, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 .nil))))) (by decide +kernel)
private theorem p3031823803 : Nat.Prime 3031823803 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (7, 1), (41, 1), (1760641, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p41 (.cons p1760641 .nil))))) (by decide +kernel)
private theorem p8421733 : Nat.Prime 8421733 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 4), (11, 1), (17, 1), (139, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p139 .nil))))) (by decide +kernel)
private theorem p3031823881 : Nat.Prime 3031823881 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 2), (5, 1), (8421733, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p8421733 .nil)))) (by decide +kernel)
private theorem row13764 : Covered 13764 13765 :=
  one (certified_pair (j:=13764) (d:=39) p3031823803 p3031823881 (by decide +kernel))
private theorem p3539 : Nat.Prime 3539 :=
  certified_prime (a:=2) (f:=[(2, 1), (29, 1), (61, 1)]) (.cons p2 (.cons p29 (.cons p61 .nil))) (by decide +kernel)
private theorem p63703 : Nat.Prime 63703 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (3539, 1)]) (.cons p2 (.cons p3 (.cons p3539 .nil))) (by decide +kernel)
private theorem p2165903 : Nat.Prime 2165903 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (63703, 1)]) (.cons p2 (.cons p17 (.cons p63703 .nil))) (by decide +kernel)
private theorem p3032264201 : Nat.Prime 3032264201 :=
  certified_prime (a:=6) (f:=[(2, 3), (5, 2), (7, 1), (2165903, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p2165903 .nil)))) (by decide +kernel)
private theorem p12611 : Nat.Prime 12611 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (13, 1), (97, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p97 .nil)))) (by decide +kernel)
private theorem p6679 : Nat.Prime 6679 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 2), (7, 1), (53, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 .nil)))) (by decide +kernel)
private theorem p120223 : Nat.Prime 120223 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (6679, 1)]) (.cons p2 (.cons p3 (.cons p6679 .nil))) (by decide +kernel)
private theorem p3032264507 : Nat.Prime 3032264507 :=
  certified_prime (a:=2) (f:=[(2, 1), (12611, 1), (120223, 1)]) (.cons p2 (.cons p12611 (.cons p120223 .nil))) (by decide +kernel)
private theorem row13765 : Covered 13765 13766 :=
  one (certified_pair (j:=13765) (d:=153) p3032264201 p3032264507 (by decide +kernel))
private theorem p20771951 : Nat.Prime 20771951 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (233, 1), (1783, 1)]) (.cons p2 (.cons p5 (.cons p233 (.cons p1783 .nil)))) (by decide +kernel)
private theorem p3032704847 : Nat.Prime 3032704847 :=
  certified_prime (a:=5) (f:=[(2, 1), (73, 1), (20771951, 1)]) (.cons p2 (.cons p73 (.cons p20771951 .nil))) (by decide +kernel)
private theorem p8331607 : Nat.Prime 8331607 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (277, 1), (557, 1)]) (.cons p2 (.cons p3 (.cons p277 (.cons p557 .nil)))) (by decide +kernel)
private theorem p3032704949 : Nat.Prime 3032704949 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (13, 1), (8331607, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p8331607 .nil)))) (by decide +kernel)
private theorem row13766 : Covered 13766 13767 :=
  one (certified_pair (j:=13766) (d:=51) p3032704847 p3032704949 (by decide +kernel))
private theorem p120277 : Nat.Prime 120277 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (13, 1), (257, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p257 .nil)))) (by decide +kernel)
private theorem p3033145387 : Nat.Prime 3033145387 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 3), (467, 1), (120277, 1)]) (.cons p2 (.cons p3 (.cons p467 (.cons p120277 .nil)))) (by decide +kernel)
private theorem p3033145561 : Nat.Prime 3033145561 :=
  certified_prime (a:=21) (f:=[(2, 3), (3, 1), (5, 1), (19, 1), (41, 1), (71, 1), (457, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p19 (.cons p41 (.cons p71 (.cons p457 .nil))))))) (by decide +kernel)
private theorem row13767 : Covered 13767 13768 :=
  one (certified_pair (j:=13767) (d:=87) p3033145387 p3033145561 (by decide +kernel))
private theorem p3083 : Nat.Prime 3083 :=
  certified_prime (a:=2) (f:=[(2, 1), (23, 1), (67, 1)]) (.cons p2 (.cons p23 (.cons p67 .nil))) (by decide +kernel)
private theorem p3033585677 : Nat.Prime 3033585677 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (19, 1), (107, 1), (3083, 1)]) (.cons p2 (.cons p11 (.cons p19 (.cons p107 (.cons p3083 .nil))))) (by decide +kernel)
private theorem p20533 : Nat.Prime 20533 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (29, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3033586487 : Nat.Prime 3033586487 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (173, 1), (20533, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p173 (.cons p20533 .nil))))) (by decide +kernel)
private theorem row13768 : Covered 13768 13769 :=
  one (certified_pair (j:=13768) (d:=405) p3033585677 p3033586487 (by decide +kernel))
private theorem p10657 : Nat.Prime 10657 :=
  certified_prime (a:=7) (f:=[(2, 5), (3, 2), (37, 1)]) (.cons p2 (.cons p3 (.cons p37 .nil))) (by decide +kernel)
private theorem p3034026587 : Nat.Prime 3034026587 :=
  certified_prime (a:=2) (f:=[(2, 1), (283, 1), (503, 1), (10657, 1)]) (.cons p2 (.cons p283 (.cons p503 (.cons p10657 .nil)))) (by decide +kernel)
private theorem p2843 : Nat.Prime 2843 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 2), (29, 1)]) (.cons p2 (.cons p7 (.cons p29 .nil))) (by decide +kernel)
private theorem p3034026857 : Nat.Prime 3034026857 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (17, 1), (19, 1), (59, 1), (2843, 1)]) (.cons p2 (.cons p7 (.cons p17 (.cons p19 (.cons p59 (.cons p2843 .nil)))))) (by decide +kernel)
private theorem row13769 : Covered 13769 13770 :=
  one (certified_pair (j:=13769) (d:=135) p3034026587 p3034026857 (by decide +kernel))
private theorem p161683 : Nat.Prime 161683 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (26947, 1)]) (.cons p2 (.cons p3 (.cons p26947 .nil))) (by decide +kernel)
private theorem p5497223 : Nat.Prime 5497223 :=
  certified_prime (a:=5) (f:=[(2, 1), (17, 1), (161683, 1)]) (.cons p2 (.cons p17 (.cons p161683 .nil))) (by decide +kernel)
private theorem p3034467097 : Nat.Prime 3034467097 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (23, 1), (5497223, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p5497223 .nil)))) (by decide +kernel)
private theorem p116531 : Nat.Prime 116531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (43, 1), (271, 1)]) (.cons p2 (.cons p5 (.cons p43 (.cons p271 .nil)))) (by decide +kernel)
private theorem p7224923 : Nat.Prime 7224923 :=
  certified_prime (a:=2) (f:=[(2, 1), (31, 1), (116531, 1)]) (.cons p2 (.cons p31 (.cons p116531 .nil))) (by decide +kernel)
private theorem p101148923 : Nat.Prime 101148923 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (7224923, 1)]) (.cons p2 (.cons p7 (.cons p7224923 .nil))) (by decide +kernel)
private theorem p3034467691 : Nat.Prime 3034467691 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (101148923, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p101148923 .nil)))) (by decide +kernel)
private theorem row13770 : Covered 13770 13771 :=
  one (certified_pair (j:=13770) (d:=297) p3034467097 p3034467691 (by decide +kernel))
private theorem p173741 : Nat.Prime 173741 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (7, 1), (17, 1), (73, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p17 (.cons p73 .nil))))) (by decide +kernel)
private theorem p3034907789 : Nat.Prime 3034907789 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (397, 1), (173741, 1)]) (.cons p2 (.cons p11 (.cons p397 (.cons p173741 .nil)))) (by decide +kernel)
private theorem p77291 : Nat.Prime 77291 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (59, 1), (131, 1)]) (.cons p2 (.cons p5 (.cons p59 (.cons p131 .nil)))) (by decide +kernel)
private theorem p3034908407 : Nat.Prime 3034908407 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (677, 1), (77291, 1)]) (.cons p2 (.cons p29 (.cons p677 (.cons p77291 .nil)))) (by decide +kernel)
private theorem row13771 : Covered 13771 13772 :=
  one (certified_pair (j:=13771) (d:=309) p3034907789 p3034908407 (by decide +kernel))
private theorem p564401 : Nat.Prime 564401 :=
  certified_prime (a:=6) (f:=[(2, 4), (5, 2), (17, 1), (83, 1)]) (.cons p2 (.cons p5 (.cons p17 (.cons p83 .nil)))) (by decide +kernel)
private theorem p3035348579 : Nat.Prime 3035348579 :=
  certified_prime (a:=2) (f:=[(2, 1), (2689, 1), (564401, 1)]) (.cons p2 (.cons p2689 (.cons p564401 .nil))) (by decide +kernel)
private theorem p4253 : Nat.Prime 4253 :=
  certified_prime (a:=2) (f:=[(2, 2), (1063, 1)]) (.cons p2 (.cons p1063 .nil)) (by decide +kernel)
private theorem p22303 : Nat.Prime 22303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 3), (7, 1), (59, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p59 .nil)))) (by decide +kernel)
private theorem p3035349089 : Nat.Prime 3035349089 :=
  certified_prime (a:=3) (f:=[(2, 5), (4253, 1), (22303, 1)]) (.cons p2 (.cons p4253 (.cons p22303 .nil))) (by decide +kernel)
private theorem row13772 : Covered 13772 13773 :=
  one (certified_pair (j:=13772) (d:=255) p3035348579 p3035349089 (by decide +kernel))
private theorem p168654947 : Nat.Prime 168654947 :=
  certified_prime (a:=2) (f:=[(2, 1), (67, 1), (137, 1), (9187, 1)]) (.cons p2 (.cons p67 (.cons p137 (.cons p9187 .nil)))) (by decide +kernel)
private theorem p3035789047 : Nat.Prime 3035789047 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (168654947, 1)]) (.cons p2 (.cons p3 (.cons p168654947 .nil))) (by decide +kernel)
private theorem p2341 : Nat.Prime 2341 :=
  certified_prime (a:=7) (f:=[(2, 2), (3, 2), (5, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 .nil)))) (by decide +kernel)
private theorem p36140359 : Nat.Prime 36140359 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (31, 1), (83, 1), (2341, 1)]) (.cons p2 (.cons p3 (.cons p31 (.cons p83 (.cons p2341 .nil))))) (by decide +kernel)
private theorem p3035790157 : Nat.Prime 3035790157 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7, 1), (36140359, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p36140359 .nil)))) (by decide +kernel)
private theorem row13773 : Covered 13773 13774 :=
  one (certified_pair (j:=13773) (d:=555) p3035789047 p3035790157 (by decide +kernel))
private theorem p13781 : Nat.Prime 13781 :=
  certified_prime (a:=7) (f:=[(2, 2), (5, 1), (13, 1), (53, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p53 .nil)))) (by decide +kernel)
private theorem p75905749 : Nat.Prime 75905749 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 4), (17, 1), (13781, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p13781 .nil)))) (by decide +kernel)
private theorem p3036229961 : Nat.Prime 3036229961 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 1), (75905749, 1)]) (.cons p2 (.cons p5 (.cons p75905749 .nil))) (by decide +kernel)
private theorem p3278867 : Nat.Prime 3278867 :=
  certified_prime (a:=2) (f:=[(2, 1), (37, 1), (59, 1), (751, 1)]) (.cons p2 (.cons p37 (.cons p59 (.cons p751 .nil)))) (by decide +kernel)
private theorem p3036230843 : Nat.Prime 3036230843 :=
  certified_prime (a:=2) (f:=[(2, 1), (463, 1), (3278867, 1)]) (.cons p2 (.cons p463 (.cons p3278867 .nil))) (by decide +kernel)
private theorem row13774 : Covered 13774 13775 :=
  one (certified_pair (j:=13774) (d:=441) p3036229961 p3036230843 (by decide +kernel))
private theorem p13451 : Nat.Prime 13451 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p3036670859 : Nat.Prime 3036670859 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (19, 1), (457, 1), (13451, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p457 (.cons p13451 .nil))))) (by decide +kernel)
private theorem p12569 : Nat.Prime 12569 :=
  certified_prime (a:=3) (f:=[(2, 3), (1571, 1)]) (.cons p2 (.cons p1571 .nil)) (by decide +kernel)
private theorem p2513801 : Nat.Prime 2513801 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 2), (12569, 1)]) (.cons p2 (.cons p5 (.cons p12569 .nil))) (by decide +kernel)
private theorem p3036671609 : Nat.Prime 3036671609 :=
  certified_prime (a:=3) (f:=[(2, 3), (151, 1), (2513801, 1)]) (.cons p2 (.cons p151 (.cons p2513801 .nil))) (by decide +kernel)
private theorem row13775 : Covered 13775 13776 :=
  one (certified_pair (j:=13775) (d:=375) p3036670859 p3036671609 (by decide +kernel))
private theorem p128213 : Nat.Prime 128213 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (19, 1), (241, 1)]) (.cons p2 (.cons p7 (.cons p19 (.cons p241 .nil)))) (by decide +kernel)
private theorem p1794983 : Nat.Prime 1794983 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (128213, 1)]) (.cons p2 (.cons p7 (.cons p128213 .nil))) (by decide +kernel)
private theorem p3037111237 : Nat.Prime 3037111237 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (47, 1), (1794983, 1)]) (.cons p2 (.cons p3 (.cons p47 (.cons p1794983 .nil)))) (by decide +kernel)
private theorem p5431 : Nat.Prime 5431 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (181, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p181 .nil)))) (by decide +kernel)
private theorem p3037112959 : Nat.Prime 3037112959 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (37, 1), (229, 1), (5431, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p37 (.cons p229 (.cons p5431 .nil)))))) (by decide +kernel)
private theorem row13776 : Covered 13776 13777 :=
  one (certified_pair (j:=13776) (d:=861) p3037111237 p3037112959 (by decide +kernel))
private theorem p38629 : Nat.Prime 38629 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 2), (29, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p37 .nil)))) (by decide +kernel)
private theorem p9829 : Nat.Prime 9829 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 3), (7, 1), (13, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p13 .nil)))) (by decide +kernel)
private theorem p39317 : Nat.Prime 39317 :=
  certified_prime (a:=2) (f:=[(2, 2), (9829, 1)]) (.cons p2 (.cons p9829 .nil)) (by decide +kernel)
private theorem p3037552787 : Nat.Prime 3037552787 :=
  certified_prime (a:=2) (f:=[(2, 1), (38629, 1), (39317, 1)]) (.cons p2 (.cons p38629 (.cons p39317 .nil))) (by decide +kernel)
private theorem p40609 : Nat.Prime 40609 :=
  certified_prime (a:=22) (f:=[(2, 5), (3, 3), (47, 1)]) (.cons p2 (.cons p3 (.cons p47 .nil))) (by decide +kernel)
private theorem p3037553201 : Nat.Prime 3037553201 :=
  certified_prime (a:=13) (f:=[(2, 4), (5, 2), (11, 1), (17, 1), (40609, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p17 (.cons p40609 .nil))))) (by decide +kernel)
private theorem row13777 : Covered 13777 13778 :=
  one (certified_pair (j:=13777) (d:=207) p3037552787 p3037553201 (by decide +kernel))
private theorem p108499777 : Nat.Prime 108499777 :=
  certified_prime (a:=5) (f:=[(2, 6), (3, 1), (7, 1), (11, 1), (41, 1), (179, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p11 (.cons p41 (.cons p179 .nil)))))) (by decide +kernel)
private theorem p3037993757 : Nat.Prime 3037993757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (108499777, 1)]) (.cons p2 (.cons p7 (.cons p108499777 .nil))) (by decide +kernel)
private theorem p43969 : Nat.Prime 43969 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (229, 1)]) (.cons p2 (.cons p3 (.cons p229 .nil))) (by decide +kernel)
private theorem p3037994087 : Nat.Prime 3037994087 :=
  certified_prime (a:=5) (f:=[(2, 1), (179, 1), (193, 1), (43969, 1)]) (.cons p2 (.cons p179 (.cons p193 (.cons p43969 .nil)))) (by decide +kernel)
private theorem row13778 : Covered 13778 13779 :=
  one (certified_pair (j:=13778) (d:=165) p3037993757 p3037994087 (by decide +kernel))
private theorem p7043 : Nat.Prime 7043 :=
  certified_prime (a:=2) (f:=[(2, 1), (7, 1), (503, 1)]) (.cons p2 (.cons p7 (.cons p503 .nil))) (by decide +kernel)
private theorem p35951 : Nat.Prime 35951 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 2), (719, 1)]) (.cons p2 (.cons p5 (.cons p719 .nil))) (by decide +kernel)
private theorem p3038434717 : Nat.Prime 3038434717 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (7043, 1), (35951, 1)]) (.cons p2 (.cons p3 (.cons p7043 (.cons p35951 .nil)))) (by decide +kernel)
private theorem p64849 : Nat.Prime 64849 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (193, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p193 .nil)))) (by decide +kernel)
private theorem p3038435047 : Nat.Prime 3038435047 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (19, 1), (137, 1), (64849, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p137 (.cons p64849 .nil))))) (by decide +kernel)
private theorem row13779 : Covered 13779 13780 :=
  one (certified_pair (j:=13779) (d:=165) p3038434717 p3038435047 (by decide +kernel))
private theorem p3038875841 : Nat.Prime 3038875841 :=
  certified_prime (a:=6) (f:=[(2, 6), (5, 1), (7, 1), (11, 1), (13, 1), (53, 1), (179, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p11 (.cons p13 (.cons p53 (.cons p179 .nil))))))) (by decide +kernel)
private theorem p6983 : Nat.Prime 6983 :=
  certified_prime (a:=5) (f:=[(2, 1), (3491, 1)]) (.cons p2 (.cons p3491 .nil)) (by decide +kernel)
private theorem p3038875907 : Nat.Prime 3038875907 :=
  certified_prime (a:=2) (f:=[(2, 1), (11, 1), (131, 1), (151, 1), (6983, 1)]) (.cons p2 (.cons p11 (.cons p131 (.cons p151 (.cons p6983 .nil))))) (by decide +kernel)
private theorem row13780 : Covered 13780 13781 :=
  one (certified_pair (j:=13780) (d:=33) p3038875841 p3038875907 (by decide +kernel))
private theorem p5466397 : Nat.Prime 5466397 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (67, 1), (523, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p67 (.cons p523 .nil))))) (by decide +kernel)
private theorem p3039316733 : Nat.Prime 3039316733 :=
  certified_prime (a:=2) (f:=[(2, 2), (139, 1), (5466397, 1)]) (.cons p2 (.cons p139 (.cons p5466397 .nil))) (by decide +kernel)
private theorem p2916811 : Nat.Prime 2916811 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 4), (5, 1), (13, 1), (277, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p277 .nil))))) (by decide +kernel)
private theorem p3039317063 : Nat.Prime 3039317063 :=
  certified_prime (a:=5) (f:=[(2, 1), (521, 1), (2916811, 1)]) (.cons p2 (.cons p521 (.cons p2916811 .nil))) (by decide +kernel)
private theorem row13781 : Covered 13781 13782 :=
  one (certified_pair (j:=13781) (d:=165) p3039316733 p3039317063 (by decide +kernel))
private theorem p31177 : Nat.Prime 31177 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (433, 1)]) (.cons p2 (.cons p3 (.cons p433 .nil))) (by decide +kernel)
private theorem p7794251 : Nat.Prime 7794251 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 3), (31177, 1)]) (.cons p2 (.cons p5 (.cons p31177 .nil))) (by decide +kernel)
private theorem p3039757891 : Nat.Prime 3039757891 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (7794251, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p7794251 .nil))))) (by decide +kernel)
private theorem p3019 : Nat.Prime 3019 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p36229 : Nat.Prime 36229 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (3019, 1)]) (.cons p2 (.cons p3 (.cons p3019 .nil))) (by decide +kernel)
private theorem p3039758017 : Nat.Prime 3039758017 :=
  certified_prime (a:=10) (f:=[(2, 6), (3, 1), (19, 1), (23, 1), (36229, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p23 (.cons p36229 .nil))))) (by decide +kernel)
private theorem row13782 : Covered 13782 13783 :=
  one (certified_pair (j:=13782) (d:=63) p3039757891 p3039758017 (by decide +kernel))
private theorem p2393857 : Nat.Prime 2393857 :=
  certified_prime (a:=5) (f:=[(2, 8), (3, 2), (1039, 1)]) (.cons p2 (.cons p3 (.cons p1039 .nil))) (by decide +kernel)
private theorem p3040198391 : Nat.Prime 3040198391 :=
  certified_prime (a:=29) (f:=[(2, 1), (5, 1), (127, 1), (2393857, 1)]) (.cons p2 (.cons p5 (.cons p127 (.cons p2393857 .nil)))) (by decide +kernel)
private theorem p2089 : Nat.Prime 2089 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 2), (29, 1)]) (.cons p2 (.cons p3 (.cons p29 .nil))) (by decide +kernel)
private theorem p1090459 : Nat.Prime 1090459 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (29, 1), (2089, 1)]) (.cons p2 (.cons p3 (.cons p29 (.cons p2089 .nil)))) (by decide +kernel)
private theorem p3040199693 : Nat.Prime 3040199693 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (41, 1), (1090459, 1)]) (.cons p2 (.cons p17 (.cons p41 (.cons p1090459 .nil)))) (by decide +kernel)
private theorem row13783 : Covered 13783 13784 :=
  one (certified_pair (j:=13783) (d:=651) p3040198391 p3040199693 (by decide +kernel))
private theorem p3040640021 : Nat.Prime 3040640021 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (11, 1), (23, 1), (37, 1), (109, 1), (149, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p37 (.cons p109 (.cons p149 .nil))))))) (by decide +kernel)
private theorem p10091 : Nat.Prime 10091 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (1009, 1)]) (.cons p2 (.cons p5 (.cons p1009 .nil))) (by decide +kernel)
private theorem p21523 : Nat.Prime 21523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (17, 1), (211, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p211 .nil)))) (by decide +kernel)
private theorem p3040640303 : Nat.Prime 3040640303 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (10091, 1), (21523, 1)]) (.cons p2 (.cons p7 (.cons p10091 (.cons p21523 .nil)))) (by decide +kernel)
private theorem row13784 : Covered 13784 13785 :=
  one (certified_pair (j:=13784) (d:=141) p3040640021 p3040640303 (by decide +kernel))
private theorem p120049 : Nat.Prime 120049 :=
  certified_prime (a:=7) (f:=[(2, 4), (3, 1), (41, 1), (61, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p61 .nil)))) (by decide +kernel)
private theorem p3041081269 : Nat.Prime 3041081269 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (2111, 1), (120049, 1)]) (.cons p2 (.cons p3 (.cons p2111 (.cons p120049 .nil)))) (by decide +kernel)
private theorem p7253 : Nat.Prime 7253 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 2), (37, 1)]) (.cons p2 (.cons p7 (.cons p37 .nil))) (by decide +kernel)
private theorem p3041081359 : Nat.Prime 3041081359 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (67, 1), (149, 1), (7253, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p67 (.cons p149 (.cons p7253 .nil)))))) (by decide +kernel)
private theorem row13785 : Covered 13785 13786 :=
  one (certified_pair (j:=13785) (d:=45) p3041081269 p3041081359 (by decide +kernel))
private theorem p6819557 : Nat.Prime 6819557 :=
  certified_prime (a:=2) (f:=[(2, 2), (19, 1), (61, 1), (1471, 1)]) (.cons p2 (.cons p19 (.cons p61 (.cons p1471 .nil)))) (by decide +kernel)
private theorem p3041522423 : Nat.Prime 3041522423 :=
  certified_prime (a:=5) (f:=[(2, 1), (223, 1), (6819557, 1)]) (.cons p2 (.cons p223 (.cons p6819557 .nil))) (by decide +kernel)
private theorem p8640689 : Nat.Prime 8640689 :=
  certified_prime (a:=3) (f:=[(2, 4), (7, 1), (179, 1), (431, 1)]) (.cons p2 (.cons p7 (.cons p179 (.cons p431 .nil)))) (by decide +kernel)
private theorem p69125513 : Nat.Prime 69125513 :=
  certified_prime (a:=3) (f:=[(2, 3), (8640689, 1)]) (.cons p2 (.cons p8640689 .nil)) (by decide +kernel)
private theorem p3041522573 : Nat.Prime 3041522573 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (69125513, 1)]) (.cons p2 (.cons p11 (.cons p69125513 .nil))) (by decide +kernel)
private theorem row13786 : Covered 13786 13787 :=
  one (certified_pair (j:=13786) (d:=75) p3041522423 p3041522573 (by decide +kernel))
private theorem p3041963537 : Nat.Prime 3041963537 :=
  certified_prime (a:=3) (f:=[(2, 4), (19, 1), (31, 1), (59, 1), (5471, 1)]) (.cons p2 (.cons p19 (.cons p31 (.cons p59 (.cons p5471 .nil))))) (by decide +kernel)
private theorem p3041963891 : Nat.Prime 3041963891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (59, 1), (103, 1), (7151, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p59 (.cons p103 (.cons p7151 .nil)))))) (by decide +kernel)
private theorem row13787 : Covered 13787 13788 :=
  one (certified_pair (j:=13787) (d:=177) p3041963537 p3041963891 (by decide +kernel))
private theorem p24107 : Nat.Prime 24107 :=
  certified_prime (a:=2) (f:=[(2, 1), (17, 1), (709, 1)]) (.cons p2 (.cons p17 (.cons p709 .nil))) (by decide +kernel)
private theorem p626783 : Nat.Prime 626783 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (24107, 1)]) (.cons p2 (.cons p13 (.cons p24107 .nil))) (by decide +kernel)
private theorem p3042404683 : Nat.Prime 3042404683 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 1), (809, 1), (626783, 1)]) (.cons p2 (.cons p3 (.cons p809 (.cons p626783 .nil)))) (by decide +kernel)
private theorem p12073 : Nat.Prime 12073 :=
  certified_prime (a:=7) (f:=[(2, 3), (3, 1), (503, 1)]) (.cons p2 (.cons p3 (.cons p503 .nil))) (by decide +kernel)
private theorem p362191 : Nat.Prime 362191 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (12073, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p12073 .nil)))) (by decide +kernel)
private theorem p3621911 : Nat.Prime 3621911 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (362191, 1)]) (.cons p2 (.cons p5 (.cons p362191 .nil))) (by decide +kernel)
private theorem p3042405241 : Nat.Prime 3042405241 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 1), (5, 1), (7, 1), (3621911, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p3621911 .nil))))) (by decide +kernel)
private theorem row13788 : Covered 13788 13789 :=
  one (certified_pair (j:=13788) (d:=279) p3042404683 p3042405241 (by decide +kernel))
private theorem p127103 : Nat.Prime 127103 :=
  certified_prime (a:=5) (f:=[(2, 1), (103, 1), (617, 1)]) (.cons p2 (.cons p103 (.cons p617 .nil))) (by decide +kernel)
private theorem p43469227 : Nat.Prime 43469227 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (19, 1), (127103, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p127103 .nil)))) (by decide +kernel)
private theorem p3042845891 : Nat.Prime 3042845891 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (43469227, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p43469227 .nil)))) (by decide +kernel)
private theorem p77687 : Nat.Prime 77687 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (31, 1), (179, 1)]) (.cons p2 (.cons p7 (.cons p31 (.cons p179 .nil)))) (by decide +kernel)
private theorem p1398367 : Nat.Prime 1398367 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (77687, 1)]) (.cons p2 (.cons p3 (.cons p77687 .nil))) (by decide +kernel)
private theorem p3042846593 : Nat.Prime 3042846593 :=
  certified_prime (a:=3) (f:=[(2, 7), (17, 1), (1398367, 1)]) (.cons p2 (.cons p17 (.cons p1398367 .nil))) (by decide +kernel)
private theorem row13789 : Covered 13789 13790 :=
  one (certified_pair (j:=13789) (d:=351) p3042845891 p3042846593 (by decide +kernel))
private theorem p3043287431 : Nat.Prime 3043287431 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (647, 2), (727, 1)]) (.cons p2 (.cons p5 (.cons p647 (.cons p727 .nil)))) (by decide +kernel)
private theorem p12373 : Nat.Prime 12373 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (1031, 1)]) (.cons p2 (.cons p3 (.cons p1031 .nil))) (by decide +kernel)
private theorem p123731 : Nat.Prime 123731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (12373, 1)]) (.cons p2 (.cons p5 (.cons p12373 .nil))) (by decide +kernel)
private theorem p3043287677 : Nat.Prime 3043287677 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (43, 1), (123731, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p43 (.cons p123731 .nil))))) (by decide +kernel)
private theorem row13790 : Covered 13790 13791 :=
  one (certified_pair (j:=13790) (d:=123) p3043287431 p3043287677 (by decide +kernel))
private theorem p4099 : Nat.Prime 4099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (683, 1)]) (.cons p2 (.cons p3 (.cons p683 .nil))) (by decide +kernel)
private theorem p13751 : Nat.Prime 13751 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 4), (11, 1)]) (.cons p2 (.cons p5 (.cons p11 .nil))) (by decide +kernel)
private theorem p3043728847 : Nat.Prime 3043728847 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (4099, 1), (13751, 1)]) (.cons p2 (.cons p3 (.cons p4099 (.cons p13751 .nil)))) (by decide +kernel)
private theorem p1083949 : Nat.Prime 1083949 :=
  certified_prime (a:=10) (f:=[(2, 2), (3, 1), (59, 1), (1531, 1)]) (.cons p2 (.cons p3 (.cons p59 (.cons p1531 .nil)))) (by decide +kernel)
private theorem p19511083 : Nat.Prime 19511083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 2), (1083949, 1)]) (.cons p2 (.cons p3 (.cons p1083949 .nil))) (by decide +kernel)
private theorem p3043728949 : Nat.Prime 3043728949 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (13, 1), (19511083, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p19511083 .nil)))) (by decide +kernel)
private theorem row13791 : Covered 13791 13792 :=
  one (certified_pair (j:=13791) (d:=51) p3043728847 p3043728949 (by decide +kernel))
private theorem p21121 : Nat.Prime 21121 :=
  certified_prime (a:=19) (f:=[(2, 7), (3, 1), (5, 1), (11, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 .nil)))) (by decide +kernel)
private theorem p3044169731 : Nat.Prime 3044169731 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (7, 1), (29, 1), (71, 1), (21121, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p29 (.cons p71 (.cons p21121 .nil)))))) (by decide +kernel)
private theorem p47565169 : Nat.Prime 47565169 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (53, 1), (2671, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p53 (.cons p2671 .nil))))) (by decide +kernel)
private theorem p3044170817 : Nat.Prime 3044170817 :=
  certified_prime (a:=3) (f:=[(2, 6), (47565169, 1)]) (.cons p2 (.cons p47565169 .nil)) (by decide +kernel)
private theorem row13792 : Covered 13792 13793 :=
  one (certified_pair (j:=13792) (d:=543) p3044169731 p3044170817 (by decide +kernel))
private theorem p304461163 : Nat.Prime 304461163 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (41, 1), (613, 1), (673, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p613 (.cons p673 .nil))))) (by decide +kernel)
private theorem p3044611631 : Nat.Prime 3044611631 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (304461163, 1)]) (.cons p2 (.cons p5 (.cons p304461163 .nil))) (by decide +kernel)
private theorem p590041 : Nat.Prime 590041 :=
  certified_prime (a:=23) (f:=[(2, 3), (3, 2), (5, 1), (11, 1), (149, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p149 .nil))))) (by decide +kernel)
private theorem p17701231 : Nat.Prime 17701231 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (590041, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p590041 .nil)))) (by decide +kernel)
private theorem p3044611733 : Nat.Prime 3044611733 :=
  certified_prime (a:=2) (f:=[(2, 2), (43, 1), (17701231, 1)]) (.cons p2 (.cons p43 (.cons p17701231 .nil))) (by decide +kernel)
private theorem row13793 : Covered 13793 13794 :=
  one (certified_pair (j:=13793) (d:=51) p3044611631 p3044611733 (by decide +kernel))
private theorem p7477 : Nat.Prime 7477 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (7, 1), (89, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p89 .nil)))) (by decide +kernel)
private theorem p3045053113 : Nat.Prime 3045053113 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (71, 1), (239, 1), (7477, 1)]) (.cons p2 (.cons p3 (.cons p71 (.cons p239 (.cons p7477 .nil))))) (by decide +kernel)
private theorem p3045053131 : Nat.Prime 3045053131 :=
  certified_prime (a:=12) (f:=[(2, 1), (3, 1), (5, 1), (7, 1), (59, 1), (179, 1), (1373, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p59 (.cons p179 (.cons p1373 .nil))))))) (by decide +kernel)
private theorem row13794 : Covered 13794 13795 :=
  one (certified_pair (j:=13794) (d:=9) p3045053113 p3045053131 (by decide +kernel))
private theorem p5261 : Nat.Prime 5261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (263, 1)]) (.cons p2 (.cons p5 (.cons p263 .nil))) (by decide +kernel)
private theorem p568189 : Nat.Prime 568189 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 3), (5261, 1)]) (.cons p2 (.cons p3 (.cons p5261 .nil))) (by decide +kernel)
private theorem p2272757 : Nat.Prime 2272757 :=
  certified_prime (a:=2) (f:=[(2, 2), (568189, 1)]) (.cons p2 (.cons p568189 .nil)) (by decide +kernel)
private theorem p3045494381 : Nat.Prime 3045494381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (67, 1), (2272757, 1)]) (.cons p2 (.cons p5 (.cons p67 (.cons p2272757 .nil)))) (by decide +kernel)
private theorem p9601 : Nat.Prime 9601 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 1), (5, 2)]) (.cons p2 (.cons p3 (.cons p5 .nil))) (by decide +kernel)
private theorem p3045494807 : Nat.Prime 3045494807 :=
  certified_prime (a:=5) (f:=[(2, 1), (199, 1), (797, 1), (9601, 1)]) (.cons p2 (.cons p199 (.cons p797 (.cons p9601 .nil)))) (by decide +kernel)
private theorem row13795 : Covered 13795 13796 :=
  one (certified_pair (j:=13795) (d:=213) p3045494381 p3045494807 (by decide +kernel))
private theorem p3623 : Nat.Prime 3623 :=
  certified_prime (a:=5) (f:=[(2, 1), (1811, 1)]) (.cons p2 (.cons p1811 .nil)) (by decide +kernel)
private theorem p420361 : Nat.Prime 420361 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 1), (5, 1), (31, 1), (113, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p31 (.cons p113 .nil))))) (by decide +kernel)
private theorem p3045935807 : Nat.Prime 3045935807 :=
  certified_prime (a:=5) (f:=[(2, 1), (3623, 1), (420361, 1)]) (.cons p2 (.cons p3623 (.cons p420361 .nil))) (by decide +kernel)
private theorem p86209 : Nat.Prime 86209 :=
  certified_prime (a:=11) (f:=[(2, 6), (3, 1), (449, 1)]) (.cons p2 (.cons p3 (.cons p449 .nil))) (by decide +kernel)
private theorem p3045936389 : Nat.Prime 3045936389 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 2), (73, 1), (86209, 1)]) (.cons p2 (.cons p11 (.cons p73 (.cons p86209 .nil)))) (by decide +kernel)
private theorem row13796 : Covered 13796 13797 :=
  one (certified_pair (j:=13796) (d:=291) p3045935807 p3045936389 (by decide +kernel))
private theorem p3046377601 : Nat.Prime 3046377601 :=
  certified_prime (a:=13) (f:=[(2, 7), (3, 4), (5, 2), (7, 1), (23, 1), (73, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p23 (.cons p73 .nil)))))) (by decide +kernel)
private theorem p1873541 : Nat.Prime 1873541 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (113, 1), (829, 1)]) (.cons p2 (.cons p5 (.cons p113 (.cons p829 .nil)))) (by decide +kernel)
private theorem p3046377667 : Nat.Prime 3046377667 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (271, 1), (1873541, 1)]) (.cons p2 (.cons p3 (.cons p271 (.cons p1873541 .nil)))) (by decide +kernel)
private theorem row13797 : Covered 13797 13798 :=
  one (certified_pair (j:=13797) (d:=33) p3046377601 p3046377667 (by decide +kernel))
private theorem p3046817573 : Nat.Prime 3046817573 :=
  certified_prime (a:=2) (f:=[(2, 2), (53, 1), (617, 1), (23293, 1)]) (.cons p2 (.cons p53 (.cons p617 (.cons p23293 .nil)))) (by decide +kernel)
private theorem p21701 : Nat.Prime 21701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (31, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p8463391 : Nat.Prime 8463391 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 1), (13, 1), (21701, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p13 (.cons p21701 .nil))))) (by decide +kernel)
private theorem p50780347 : Nat.Prime 50780347 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (8463391, 1)]) (.cons p2 (.cons p3 (.cons p8463391 .nil))) (by decide +kernel)
private theorem p304682083 : Nat.Prime 304682083 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (50780347, 1)]) (.cons p2 (.cons p3 (.cons p50780347 .nil))) (by decide +kernel)
private theorem p3046820831 : Nat.Prime 3046820831 :=
  certified_prime (a:=13) (f:=[(2, 1), (5, 1), (304682083, 1)]) (.cons p2 (.cons p5 (.cons p304682083 .nil))) (by decide +kernel)
private theorem row13798 : Covered 13798 13799 :=
  one (certified_pair (j:=13798) (d:=1629) p3046817573 p3046820831 (by decide +kernel))
private theorem p5381 : Nat.Prime 5381 :=
  certified_prime (a:=3) (f:=[(2, 2), (5, 1), (269, 1)]) (.cons p2 (.cons p5 (.cons p269 .nil))) (by decide +kernel)
private theorem p3047260301 : Nat.Prime 3047260301 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (7, 1), (809, 1), (5381, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p809 (.cons p5381 .nil))))) (by decide +kernel)
private theorem p72727 : Nat.Prime 72727 :=
  certified_prime (a:=7) (f:=[(2, 1), (3, 1), (17, 1), (23, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p17 (.cons p23 (.cons p31 .nil))))) (by decide +kernel)
private theorem p1523630651 : Nat.Prime 1523630651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (419, 1), (72727, 1)]) (.cons p2 (.cons p5 (.cons p419 (.cons p72727 .nil)))) (by decide +kernel)
private theorem p3047261303 : Nat.Prime 3047261303 :=
  certified_prime (a:=5) (f:=[(2, 1), (1523630651, 1)]) (.cons p2 (.cons p1523630651 .nil)) (by decide +kernel)
private theorem row13799 : Covered 13799 13800 :=
  one (certified_pair (j:=13799) (d:=501) p3047260301 p3047261303 (by decide +kernel))
private theorem p143651 : Nat.Prime 143651 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 2), (13, 2), (17, 1)]) (.cons p2 (.cons p5 (.cons p13 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1149209 : Nat.Prime 1149209 :=
  certified_prime (a:=3) (f:=[(2, 3), (143651, 1)]) (.cons p2 (.cons p143651 .nil)) (by decide +kernel)
private theorem p3047702269 : Nat.Prime 3047702269 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (13, 1), (17, 1), (1149209, 1)]) (.cons p2 (.cons p3 (.cons p13 (.cons p17 (.cons p1149209 .nil))))) (by decide +kernel)
private theorem p232259 : Nat.Prime 232259 :=
  certified_prime (a:=2) (f:=[(2, 1), (13, 1), (8933, 1)]) (.cons p2 (.cons p13 (.cons p8933 .nil))) (by decide +kernel)
private theorem p3047702599 : Nat.Prime 3047702599 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 8), (232259, 1)]) (.cons p2 (.cons p3 (.cons p232259 .nil))) (by decide +kernel)
private theorem row13800 : Covered 13800 13801 :=
  one (certified_pair (j:=13800) (d:=165) p3047702269 p3047702599 (by decide +kernel))
private theorem p19433 : Nat.Prime 19433 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (347, 1)]) (.cons p2 (.cons p7 (.cons p347 .nil))) (by decide +kernel)
private theorem p78427 : Nat.Prime 78427 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (4357, 1)]) (.cons p2 (.cons p3 (.cons p4357 .nil))) (by decide +kernel)
private theorem p3048143783 : Nat.Prime 3048143783 :=
  certified_prime (a:=5) (f:=[(2, 1), (19433, 1), (78427, 1)]) (.cons p2 (.cons p19433 (.cons p78427 .nil))) (by decide +kernel)
private theorem p26277107 : Nat.Prime 26277107 :=
  certified_prime (a:=2) (f:=[(2, 1), (97, 1), (135449, 1)]) (.cons p2 (.cons p97 (.cons p135449 .nil))) (by decide +kernel)
private theorem p3048144413 : Nat.Prime 3048144413 :=
  certified_prime (a:=2) (f:=[(2, 2), (29, 1), (26277107, 1)]) (.cons p2 (.cons p29 (.cons p26277107 .nil))) (by decide +kernel)
private theorem row13801 : Covered 13801 13802 :=
  one (certified_pair (j:=13801) (d:=315) p3048143783 p3048144413 (by decide +kernel))
private theorem p87277 : Nat.Prime 87277 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (7, 1), (1039, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p1039 .nil)))) (by decide +kernel)
private theorem p3048585611 : Nat.Prime 3048585611 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (7, 1), (499, 1), (87277, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p499 (.cons p87277 .nil))))) (by decide +kernel)
private theorem p6247 : Nat.Prime 6247 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (347, 1)]) (.cons p2 (.cons p3 (.cons p347 .nil))) (by decide +kernel)
private theorem p61001 : Nat.Prime 61001 :=
  certified_prime (a:=3) (f:=[(2, 3), (5, 3), (61, 1)]) (.cons p2 (.cons p5 (.cons p61 .nil))) (by decide +kernel)
private theorem p3048585977 : Nat.Prime 3048585977 :=
  certified_prime (a:=3) (f:=[(2, 3), (6247, 1), (61001, 1)]) (.cons p2 (.cons p6247 (.cons p61001 .nil))) (by decide +kernel)
private theorem row13802 : Covered 13802 13803 :=
  one (certified_pair (j:=13802) (d:=183) p3048585611 p3048585977 (by decide +kernel))
private theorem p27143 : Nat.Prime 27143 :=
  certified_prime (a:=5) (f:=[(2, 1), (41, 1), (331, 1)]) (.cons p2 (.cons p41 (.cons p331 .nil))) (by decide +kernel)
private theorem p508171247 : Nat.Prime 508171247 :=
  certified_prime (a:=5) (f:=[(2, 1), (11, 1), (23, 1), (37, 1), (27143, 1)]) (.cons p2 (.cons p11 (.cons p23 (.cons p37 (.cons p27143 .nil))))) (by decide +kernel)
private theorem p3049027483 : Nat.Prime 3049027483 :=
  certified_prime (a:=13) (f:=[(2, 1), (3, 1), (508171247, 1)]) (.cons p2 (.cons p3 (.cons p508171247 .nil))) (by decide +kernel)
private theorem p3049027561 : Nat.Prime 3049027561 :=
  certified_prime (a:=11) (f:=[(2, 3), (3, 2), (5, 1), (401, 1), (21121, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p401 (.cons p21121 .nil))))) (by decide +kernel)
private theorem row13803 : Covered 13803 13804 :=
  one (certified_pair (j:=13803) (d:=39) p3049027483 p3049027561 (by decide +kernel))
private theorem p381183617 : Nat.Prime 381183617 :=
  certified_prime (a:=3) (f:=[(2, 7), (11, 1), (97, 1), (2791, 1)]) (.cons p2 (.cons p11 (.cons p97 (.cons p2791 .nil)))) (by decide +kernel)
private theorem p3049468937 : Nat.Prime 3049468937 :=
  certified_prime (a:=3) (f:=[(2, 3), (381183617, 1)]) (.cons p2 (.cons p381183617 .nil)) (by decide +kernel)
private theorem p3049469627 : Nat.Prime 3049469627 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 3), (37, 1), (317, 1), (379, 1)]) (.cons p2 (.cons p7 (.cons p37 (.cons p317 (.cons p379 .nil))))) (by decide +kernel)
private theorem row13804 : Covered 13804 13805 :=
  one (certified_pair (j:=13804) (d:=345) p3049468937 p3049469627 (by decide +kernel))
private theorem p12671 : Nat.Prime 12671 :=
  certified_prime (a:=14) (f:=[(2, 1), (5, 1), (7, 1), (181, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p181 .nil)))) (by decide +kernel)
private theorem p3674591 : Nat.Prime 3674591 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (29, 1), (12671, 1)]) (.cons p2 (.cons p5 (.cons p29 (.cons p12671 .nil)))) (by decide +kernel)
private theorem p3049910531 : Nat.Prime 3049910531 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (83, 1), (3674591, 1)]) (.cons p2 (.cons p5 (.cons p83 (.cons p3674591 .nil)))) (by decide +kernel)
private theorem p2508151 : Nat.Prime 2508151 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (5, 2), (23, 1), (727, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p23 (.cons p727 .nil))))) (by decide +kernel)
private theorem p3049911617 : Nat.Prime 3049911617 :=
  certified_prime (a:=3) (f:=[(2, 6), (19, 1), (2508151, 1)]) (.cons p2 (.cons p19 (.cons p2508151 .nil))) (by decide +kernel)
private theorem row13805 : Covered 13805 13806 :=
  one (certified_pair (j:=13805) (d:=543) p3049910531 p3049911617 (by decide +kernel))
private theorem p9931 : Nat.Prime 9931 :=
  certified_prime (a:=10) (f:=[(2, 1), (3, 1), (5, 1), (331, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p331 .nil)))) (by decide +kernel)
private theorem p119173 : Nat.Prime 119173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (9931, 1)]) (.cons p2 (.cons p3 (.cons p9931 .nil))) (by decide +kernel)
private theorem p6435343 : Nat.Prime 6435343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 3), (119173, 1)]) (.cons p2 (.cons p3 (.cons p119173 .nil))) (by decide +kernel)
private theorem p3050352583 : Nat.Prime 3050352583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (79, 1), (6435343, 1)]) (.cons p2 (.cons p3 (.cons p79 (.cons p6435343 .nil)))) (by decide +kernel)
private theorem p17257 : Nat.Prime 17257 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (719, 1)]) (.cons p2 (.cons p3 (.cons p719 .nil))) (by decide +kernel)
private theorem p517711 : Nat.Prime 517711 :=
  certified_prime (a:=15) (f:=[(2, 1), (3, 1), (5, 1), (17257, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17257 .nil)))) (by decide +kernel)
private theorem p3050353213 : Nat.Prime 3050353213 :=
  certified_prime (a:=5) (f:=[(2, 2), (3, 1), (491, 1), (517711, 1)]) (.cons p2 (.cons p3 (.cons p491 (.cons p517711 .nil)))) (by decide +kernel)
private theorem row13806 : Covered 13806 13807 :=
  one (certified_pair (j:=13806) (d:=315) p3050352583 p3050353213 (by decide +kernel))
private theorem p4729 : Nat.Prime 4729 :=
  certified_prime (a:=17) (f:=[(2, 3), (3, 1), (197, 1)]) (.cons p2 (.cons p3 (.cons p197 .nil))) (by decide +kernel)
private theorem p141871 : Nat.Prime 141871 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (5, 1), (4729, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p4729 .nil)))) (by decide +kernel)
private theorem p5958583 : Nat.Prime 5958583 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (7, 1), (141871, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p141871 .nil)))) (by decide +kernel)
private theorem p95337329 : Nat.Prime 95337329 :=
  certified_prime (a:=3) (f:=[(2, 4), (5958583, 1)]) (.cons p2 (.cons p5958583 .nil)) (by decide +kernel)
private theorem p3050794529 : Nat.Prime 3050794529 :=
  certified_prime (a:=3) (f:=[(2, 5), (95337329, 1)]) (.cons p2 (.cons p95337329 .nil)) (by decide +kernel)
private theorem p4871 : Nat.Prime 4871 :=
  certified_prime (a:=11) (f:=[(2, 1), (5, 1), (487, 1)]) (.cons p2 (.cons p5 (.cons p487 .nil))) (by decide +kernel)
private theorem p3050794979 : Nat.Prime 3050794979 :=
  certified_prime (a:=6) (f:=[(2, 1), (7, 3), (11, 1), (83, 1), (4871, 1)]) (.cons p2 (.cons p7 (.cons p11 (.cons p83 (.cons p4871 .nil))))) (by decide +kernel)
private theorem row13807 : Covered 13807 13808 :=
  one (certified_pair (j:=13807) (d:=225) p3050794529 p3050794979 (by decide +kernel))
private theorem p25391 : Nat.Prime 25391 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (2539, 1)]) (.cons p2 (.cons p5 (.cons p2539 .nil))) (by decide +kernel)
private theorem p3051236471 : Nat.Prime 3051236471 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 1), (61, 1), (197, 1), (25391, 1)]) (.cons p2 (.cons p5 (.cons p61 (.cons p197 (.cons p25391 .nil))))) (by decide +kernel)
private theorem p88771 : Nat.Prime 88771 :=
  certified_prime (a:=11) (f:=[(2, 1), (3, 1), (5, 1), (11, 1), (269, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p269 .nil))))) (by decide +kernel)
private theorem p3051236813 : Nat.Prime 3051236813 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (661, 1), (88771, 1)]) (.cons p2 (.cons p13 (.cons p661 (.cons p88771 .nil)))) (by decide +kernel)
private theorem row13808 : Covered 13808 13809 :=
  one (certified_pair (j:=13808) (d:=171) p3051236471 p3051236813 (by decide +kernel))
private theorem p1303 : Nat.Prime 1303 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 1), (7, 1), (31, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p31 .nil)))) (by decide +kernel)
private theorem p3051678121 : Nat.Prime 3051678121 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (29, 1), (673, 1), (1303, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p29 (.cons p673 (.cons p1303 .nil)))))) (by decide +kernel)
private theorem p123931 : Nat.Prime 123931 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 6), (5, 1), (17, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p17 .nil)))) (by decide +kernel)
private theorem p1487173 : Nat.Prime 1487173 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (123931, 1)]) (.cons p2 (.cons p3 (.cons p123931 .nil))) (by decide +kernel)
private theorem p508613167 : Nat.Prime 508613167 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (19, 1), (1487173, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p1487173 .nil)))) (by decide +kernel)
private theorem p3051679003 : Nat.Prime 3051679003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (508613167, 1)]) (.cons p2 (.cons p3 (.cons p508613167 .nil))) (by decide +kernel)
private theorem row13809 : Covered 13809 13810 :=
  one (certified_pair (j:=13809) (d:=441) p3051678121 p3051679003 (by decide +kernel))
private theorem p2658641 : Nat.Prime 2658641 :=
  certified_prime (a:=3) (f:=[(2, 4), (5, 1), (167, 1), (199, 1)]) (.cons p2 (.cons p5 (.cons p167 (.cons p199 .nil)))) (by decide +kernel)
private theorem p3052119869 : Nat.Prime 3052119869 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (41, 1), (2658641, 1)]) (.cons p2 (.cons p7 (.cons p41 (.cons p2658641 .nil)))) (by decide +kernel)
private theorem p2929099 : Nat.Prime 2929099 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (53, 1), (61, 1), (151, 1)]) (.cons p2 (.cons p3 (.cons p53 (.cons p61 (.cons p151 .nil))))) (by decide +kernel)
private theorem p3052121159 : Nat.Prime 3052121159 :=
  certified_prime (a:=31) (f:=[(2, 1), (521, 1), (2929099, 1)]) (.cons p2 (.cons p521 (.cons p2929099 .nil))) (by decide +kernel)
private theorem row13810 : Covered 13810 13811 :=
  one (certified_pair (j:=13810) (d:=645) p3052119869 p3052121159 (by decide +kernel))
private theorem p975883 : Nat.Prime 975883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (41, 1), (3967, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3967 .nil)))) (by decide +kernel)
private theorem p1526281013 : Nat.Prime 1526281013 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (23, 1), (975883, 1)]) (.cons p2 (.cons p17 (.cons p23 (.cons p975883 .nil)))) (by decide +kernel)
private theorem p3052562027 : Nat.Prime 3052562027 :=
  certified_prime (a:=2) (f:=[(2, 1), (1526281013, 1)]) (.cons p2 (.cons p1526281013 .nil)) (by decide +kernel)
private theorem p12049 : Nat.Prime 12049 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (251, 1)]) (.cons p2 (.cons p3 (.cons p251 .nil))) (by decide +kernel)
private theorem p144589 : Nat.Prime 144589 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (12049, 1)]) (.cons p2 (.cons p3 (.cons p12049 .nil))) (by decide +kernel)
private theorem p3052562969 : Nat.Prime 3052562969 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (13, 1), (29, 1), (144589, 1)]) (.cons p2 (.cons p7 (.cons p13 (.cons p29 (.cons p144589 .nil))))) (by decide +kernel)
private theorem row13811 : Covered 13811 13812 :=
  one (certified_pair (j:=13811) (d:=471) p3052562027 p3052562969 (by decide +kernel))
private theorem p4003 : Nat.Prime 4003 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (23, 1), (29, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p29 .nil)))) (by decide +kernel)
private theorem p40031 : Nat.Prime 40031 :=
  certified_prime (a:=19) (f:=[(2, 1), (5, 1), (4003, 1)]) (.cons p2 (.cons p5 (.cons p4003 .nil))) (by decide +kernel)
private theorem p3053004247 : Nat.Prime 3053004247 :=
  certified_prime (a:=6) (f:=[(2, 1), (3, 2), (19, 1), (223, 1), (40031, 1)]) (.cons p2 (.cons p3 (.cons p19 (.cons p223 (.cons p40031 .nil))))) (by decide +kernel)
private theorem p7927 : Nat.Prime 7927 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (1321, 1)]) (.cons p2 (.cons p3 (.cons p1321 .nil))) (by decide +kernel)
private theorem p3053004781 : Nat.Prime 3053004781 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (7, 2), (131, 1), (7927, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p131 (.cons p7927 .nil)))))) (by decide +kernel)
private theorem row13812 : Covered 13812 13813 :=
  one (certified_pair (j:=13812) (d:=267) p3053004247 p3053004781 (by decide +kernel))
private theorem p6231523 : Nat.Prime 6231523 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (11, 1), (263, 1), (359, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p263 (.cons p359 .nil))))) (by decide +kernel)
private theorem p3053446271 : Nat.Prime 3053446271 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 2), (6231523, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p6231523 .nil)))) (by decide +kernel)
private theorem p12433 : Nat.Prime 12433 :=
  certified_prime (a:=13) (f:=[(2, 4), (3, 1), (7, 1), (37, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p37 .nil)))) (by decide +kernel)
private theorem p2014147 : Nat.Prime 2014147 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 4), (12433, 1)]) (.cons p2 (.cons p3 (.cons p12433 .nil))) (by decide +kernel)
private theorem p3053446853 : Nat.Prime 3053446853 :=
  certified_prime (a:=2) (f:=[(2, 2), (379, 1), (2014147, 1)]) (.cons p2 (.cons p379 (.cons p2014147 .nil))) (by decide +kernel)
private theorem row13813 : Covered 13813 13814 :=
  one (certified_pair (j:=13813) (d:=291) p3053446271 p3053446853 (by decide +kernel))
private theorem p152694413 : Nat.Prime 152694413 :=
  certified_prime (a:=2) (f:=[(2, 2), (13, 1), (19, 1), (37, 1), (4177, 1)]) (.cons p2 (.cons p13 (.cons p19 (.cons p37 (.cons p4177 .nil))))) (by decide +kernel)
private theorem p3053888261 : Nat.Prime 3053888261 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (152694413, 1)]) (.cons p2 (.cons p5 (.cons p152694413 .nil))) (by decide +kernel)
private theorem p417883 : Nat.Prime 417883 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (257, 1), (271, 1)]) (.cons p2 (.cons p3 (.cons p257 (.cons p271 .nil)))) (by decide +kernel)
private theorem p52653259 : Nat.Prime 52653259 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (417883, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p417883 .nil)))) (by decide +kernel)
private theorem p3053889023 : Nat.Prime 3053889023 :=
  certified_prime (a:=5) (f:=[(2, 1), (29, 1), (52653259, 1)]) (.cons p2 (.cons p29 (.cons p52653259 .nil))) (by decide +kernel)
private theorem row13814 : Covered 13814 13815 :=
  one (certified_pair (j:=13814) (d:=381) p3053888261 p3053889023 (by decide +kernel))
private theorem p266521 : Nat.Prime 266521 :=
  certified_prime (a:=13) (f:=[(2, 3), (3, 1), (5, 1), (2221, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p2221 .nil)))) (by decide +kernel)
private theorem p3054330661 : Nat.Prime 3054330661 :=
  certified_prime (a:=6) (f:=[(2, 2), (3, 1), (5, 1), (191, 1), (266521, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p191 (.cons p266521 .nil))))) (by decide +kernel)
private theorem p24240721 : Nat.Prime 24240721 :=
  certified_prime (a:=19) (f:=[(2, 4), (3, 1), (5, 1), (7, 1), (47, 1), (307, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p7 (.cons p47 (.cons p307 .nil)))))) (by decide +kernel)
private theorem p3054330847 : Nat.Prime 3054330847 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (7, 1), (24240721, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p24240721 .nil)))) (by decide +kernel)
private theorem row13815 : Covered 13815 13816 :=
  one (certified_pair (j:=13815) (d:=93) p3054330661 p3054330847 (by decide +kernel))
private theorem p1973 : Nat.Prime 1973 :=
  certified_prime (a:=2) (f:=[(2, 2), (17, 1), (29, 1)]) (.cons p2 (.cons p17 (.cons p29 .nil))) (by decide +kernel)
private theorem p3947 : Nat.Prime 3947 :=
  certified_prime (a:=2) (f:=[(2, 1), (1973, 1)]) (.cons p2 (.cons p1973 .nil)) (by decide +kernel)
private theorem p3054772757 : Nat.Prime 3054772757 :=
  certified_prime (a:=2) (f:=[(2, 2), (7, 1), (131, 1), (211, 1), (3947, 1)]) (.cons p2 (.cons p7 (.cons p131 (.cons p211 (.cons p3947 .nil))))) (by decide +kernel)
private theorem p10461551 : Nat.Prime 10461551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (11, 1), (23, 1), (827, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p23 (.cons p827 .nil))))) (by decide +kernel)
private theorem p20923103 : Nat.Prime 20923103 :=
  certified_prime (a:=5) (f:=[(2, 1), (10461551, 1)]) (.cons p2 (.cons p10461551 .nil)) (by decide +kernel)
private theorem p3054773039 : Nat.Prime 3054773039 :=
  certified_prime (a:=13) (f:=[(2, 1), (73, 1), (20923103, 1)]) (.cons p2 (.cons p73 (.cons p20923103 .nil))) (by decide +kernel)
private theorem row13816 : Covered 13816 13817 :=
  one (certified_pair (j:=13816) (d:=141) p3054772757 p3054773039 (by decide +kernel))
private theorem p158597 : Nat.Prime 158597 :=
  certified_prime (a:=2) (f:=[(2, 2), (31, 1), (1279, 1)]) (.cons p2 (.cons p31 (.cons p1279 .nil))) (by decide +kernel)
private theorem p1268777 : Nat.Prime 1268777 :=
  certified_prime (a:=3) (f:=[(2, 3), (158597, 1)]) (.cons p2 (.cons p158597 .nil)) (by decide +kernel)
private theorem p3055215017 : Nat.Prime 3055215017 :=
  certified_prime (a:=3) (f:=[(2, 3), (7, 1), (43, 1), (1268777, 1)]) (.cons p2 (.cons p7 (.cons p43 (.cons p1268777 .nil)))) (by decide +kernel)
private theorem p8623 : Nat.Prime 8623 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (479, 1)]) (.cons p2 (.cons p3 (.cons p479 .nil))) (by decide +kernel)
private theorem p3055215131 : Nat.Prime 3055215131 :=
  certified_prime (a:=2) (f:=[(2, 1), (5, 1), (11, 1), (3221, 1), (8623, 1)]) (.cons p2 (.cons p5 (.cons p11 (.cons p3221 (.cons p8623 .nil))))) (by decide +kernel)
private theorem row13817 : Covered 13817 13818 :=
  one (certified_pair (j:=13817) (d:=57) p3055215017 p3055215131 (by decide +kernel))
private theorem p1697587 : Nat.Prime 1697587 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (17, 2), (89, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p17 (.cons p89 .nil))))) (by decide +kernel)
private theorem p6790349 : Nat.Prime 6790349 :=
  certified_prime (a:=2) (f:=[(2, 2), (1697587, 1)]) (.cons p2 (.cons p1697587 .nil)) (by decide +kernel)
private theorem p3055657051 : Nat.Prime 3055657051 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 2), (6790349, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p6790349 .nil)))) (by decide +kernel)
private theorem p28753 : Nat.Prime 28753 :=
  certified_prime (a:=10) (f:=[(2, 4), (3, 1), (599, 1)]) (.cons p2 (.cons p3 (.cons p599 .nil))) (by decide +kernel)
private theorem p172519 : Nat.Prime 172519 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (28753, 1)]) (.cons p2 (.cons p3 (.cons p28753 .nil))) (by decide +kernel)
private theorem p3105343 : Nat.Prime 3105343 :=
  certified_prime (a:=5) (f:=[(2, 1), (3, 2), (172519, 1)]) (.cons p2 (.cons p3 (.cons p172519 .nil))) (by decide +kernel)
private theorem p3055657513 : Nat.Prime 3055657513 :=
  certified_prime (a:=5) (f:=[(2, 3), (3, 1), (41, 1), (3105343, 1)]) (.cons p2 (.cons p3 (.cons p41 (.cons p3105343 .nil)))) (by decide +kernel)
private theorem row13818 : Covered 13818 13819 :=
  one (certified_pair (j:=13818) (d:=231) p3055657051 p3055657513 (by decide +kernel))
private theorem p3504701 : Nat.Prime 3504701 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 2), (101, 1), (347, 1)]) (.cons p2 (.cons p5 (.cons p101 (.cons p347 .nil)))) (by decide +kernel)
private theorem p3056099273 : Nat.Prime 3056099273 :=
  certified_prime (a:=3) (f:=[(2, 3), (109, 1), (3504701, 1)]) (.cons p2 (.cons p109 (.cons p3504701 .nil))) (by decide +kernel)
private theorem p305609977 : Nat.Prime 305609977 :=
  certified_prime (a:=15) (f:=[(2, 3), (3, 3), (7, 1), (107, 1), (1889, 1)]) (.cons p2 (.cons p3 (.cons p7 (.cons p107 (.cons p1889 .nil))))) (by decide +kernel)
private theorem p3056099771 : Nat.Prime 3056099771 :=
  certified_prime (a:=6) (f:=[(2, 1), (5, 1), (305609977, 1)]) (.cons p2 (.cons p5 (.cons p305609977 .nil))) (by decide +kernel)
private theorem row13819 : Covered 13819 13820 :=
  one (certified_pair (j:=13819) (d:=249) p3056099273 p3056099771 (by decide +kernel))
private theorem p38083 : Nat.Prime 38083 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (11, 1), (577, 1)]) (.cons p2 (.cons p3 (.cons p11 (.cons p577 .nil)))) (by decide +kernel)
private theorem p3056541581 : Nat.Prime 3056541581 :=
  certified_prime (a:=2) (f:=[(2, 2), (5, 1), (4013, 1), (38083, 1)]) (.cons p2 (.cons p5 (.cons p4013 (.cons p38083 .nil)))) (by decide +kernel)
private theorem p3579089 : Nat.Prime 3579089 :=
  certified_prime (a:=3) (f:=[(2, 4), (467, 1), (479, 1)]) (.cons p2 (.cons p467 (.cons p479 .nil))) (by decide +kernel)
private theorem p3056542007 : Nat.Prime 3056542007 :=
  certified_prime (a:=5) (f:=[(2, 1), (7, 1), (61, 1), (3579089, 1)]) (.cons p2 (.cons p7 (.cons p61 (.cons p3579089 .nil)))) (by decide +kernel)
private theorem row13820 : Covered 13820 13821 :=
  one (certified_pair (j:=13820) (d:=213) p3056541581 p3056542007 (by decide +kernel))
private theorem p50909 : Nat.Prime 50909 :=
  certified_prime (a:=2) (f:=[(2, 2), (11, 1), (13, 1), (89, 1)]) (.cons p2 (.cons p11 (.cons p13 (.cons p89 .nil)))) (by decide +kernel)
private theorem p42458107 : Nat.Prime 42458107 :=
  certified_prime (a:=2) (f:=[(2, 1), (3, 1), (139, 1), (50909, 1)]) (.cons p2 (.cons p3 (.cons p139 (.cons p50909 .nil)))) (by decide +kernel)
private theorem p254748643 : Nat.Prime 254748643 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (42458107, 1)]) (.cons p2 (.cons p3 (.cons p42458107 .nil))) (by decide +kernel)
private theorem p3056983717 : Nat.Prime 3056983717 :=
  certified_prime (a:=2) (f:=[(2, 2), (3, 1), (254748643, 1)]) (.cons p2 (.cons p3 (.cons p254748643 .nil))) (by decide +kernel)
private theorem p15551 : Nat.Prime 15551 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 2), (311, 1)]) (.cons p2 (.cons p5 (.cons p311 .nil))) (by decide +kernel)
private theorem p3056984479 : Nat.Prime 3056984479 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (67, 1), (163, 1), (15551, 1)]) (.cons p2 (.cons p3 (.cons p67 (.cons p163 (.cons p15551 .nil))))) (by decide +kernel)
private theorem row13821 : Covered 13821 13822 :=
  one (certified_pair (j:=13821) (d:=381) p3056983717 p3056984479 (by decide +kernel))
private theorem p343531 : Nat.Prime 343531 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 2), (5, 1), (11, 1), (347, 1)]) (.cons p2 (.cons p3 (.cons p5 (.cons p11 (.cons p347 .nil))))) (by decide +kernel)
private theorem p61148519 : Nat.Prime 61148519 :=
  certified_prime (a:=11) (f:=[(2, 1), (89, 1), (343531, 1)]) (.cons p2 (.cons p89 (.cons p343531 .nil))) (by decide +kernel)
private theorem p3057425951 : Nat.Prime 3057425951 :=
  certified_prime (a:=17) (f:=[(2, 1), (5, 2), (61148519, 1)]) (.cons p2 (.cons p5 (.cons p61148519 .nil))) (by decide +kernel)
private theorem p4967 : Nat.Prime 4967 :=
  certified_prime (a:=5) (f:=[(2, 1), (13, 1), (191, 1)]) (.cons p2 (.cons p13 (.cons p191 .nil))) (by decide +kernel)
private theorem p153887 : Nat.Prime 153887 :=
  certified_prime (a:=5) (f:=[(2, 1), (76943, 1)]) (.cons p2 (.cons p76943 .nil)) (by decide +kernel)
private theorem p3057426917 : Nat.Prime 3057426917 :=
  certified_prime (a:=2) (f:=[(2, 2), (4967, 1), (153887, 1)]) (.cons p2 (.cons p4967 (.cons p153887 .nil))) (by decide +kernel)
private theorem row13822 : Covered 13822 13823 :=
  one (certified_pair (j:=13822) (d:=483) p3057425951 p3057426917 (by decide +kernel))
private theorem p3172063 : Nat.Prime 3172063 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (233, 1), (2269, 1)]) (.cons p2 (.cons p3 (.cons p233 (.cons p2269 .nil)))) (by decide +kernel)
private theorem p3057868733 : Nat.Prime 3057868733 :=
  certified_prime (a:=2) (f:=[(2, 2), (241, 1), (3172063, 1)]) (.cons p2 (.cons p241 (.cons p3172063 .nil))) (by decide +kernel)
private theorem p48163 : Nat.Prime 48163 :=
  certified_prime (a:=3) (f:=[(2, 1), (3, 1), (23, 1), (349, 1)]) (.cons p2 (.cons p3 (.cons p23 (.cons p349 .nil)))) (by decide +kernel)
private theorem p3057868871 : Nat.Prime 3057868871 :=
  certified_prime (a:=7) (f:=[(2, 1), (5, 1), (7, 1), (907, 1), (48163, 1)]) (.cons p2 (.cons p5 (.cons p7 (.cons p907 (.cons p48163 .nil))))) (by decide +kernel)
private theorem row13823 : Covered 13823 13824 :=
  one (certified_pair (j:=13823) (d:=69) p3057868733 p3057868871 (by decide +kernel))

theorem block13312 : Covered 13312 13824 :=
  (join (join (join (join (join (join (join (join (join row13312 row13313) (join row13314 row13315)) (join (join row13316 row13317) (join row13318 row13319))) (join (join (join row13320 row13321) (join row13322 row13323)) (join (join row13324 row13325) (join row13326 row13327)))) (join (join (join (join row13328 row13329) (join row13330 row13331)) (join (join row13332 row13333) (join row13334 row13335))) (join (join (join row13336 row13337) (join row13338 row13339)) (join (join row13340 row13341) (join row13342 row13343))))) (join (join (join (join (join row13344 row13345) (join row13346 row13347)) (join (join row13348 row13349) (join row13350 row13351))) (join (join (join row13352 row13353) (join row13354 row13355)) (join (join row13356 row13357) (join row13358 row13359)))) (join (join (join (join row13360 row13361) (join row13362 row13363)) (join (join row13364 row13365) (join row13366 row13367))) (join (join (join row13368 row13369) (join row13370 row13371)) (join (join row13372 row13373) (join row13374 row13375)))))) (join (join (join (join (join (join row13376 row13377) (join row13378 row13379)) (join (join row13380 row13381) (join row13382 row13383))) (join (join (join row13384 row13385) (join row13386 row13387)) (join (join row13388 row13389) (join row13390 row13391)))) (join (join (join (join row13392 row13393) (join row13394 row13395)) (join (join row13396 row13397) (join row13398 row13399))) (join (join (join row13400 row13401) (join row13402 row13403)) (join (join row13404 row13405) (join row13406 row13407))))) (join (join (join (join (join row13408 row13409) (join row13410 row13411)) (join (join row13412 row13413) (join row13414 row13415))) (join (join (join row13416 row13417) (join row13418 row13419)) (join (join row13420 row13421) (join row13422 row13423)))) (join (join (join (join row13424 row13425) (join row13426 row13427)) (join (join row13428 row13429) (join row13430 row13431))) (join (join (join row13432 row13433) (join row13434 row13435)) (join (join row13436 row13437) (join row13438 row13439))))))) (join (join (join (join (join (join (join row13440 row13441) (join row13442 row13443)) (join (join row13444 row13445) (join row13446 row13447))) (join (join (join row13448 row13449) (join row13450 row13451)) (join (join row13452 row13453) (join row13454 row13455)))) (join (join (join (join row13456 row13457) (join row13458 row13459)) (join (join row13460 row13461) (join row13462 row13463))) (join (join (join row13464 row13465) (join row13466 row13467)) (join (join row13468 row13469) (join row13470 row13471))))) (join (join (join (join (join row13472 row13473) (join row13474 row13475)) (join (join row13476 row13477) (join row13478 row13479))) (join (join (join row13480 row13481) (join row13482 row13483)) (join (join row13484 row13485) (join row13486 row13487)))) (join (join (join (join row13488 row13489) (join row13490 row13491)) (join (join row13492 row13493) (join row13494 row13495))) (join (join (join row13496 row13497) (join row13498 row13499)) (join (join row13500 row13501) (join row13502 row13503)))))) (join (join (join (join (join (join row13504 row13505) (join row13506 row13507)) (join (join row13508 row13509) (join row13510 row13511))) (join (join (join row13512 row13513) (join row13514 row13515)) (join (join row13516 row13517) (join row13518 row13519)))) (join (join (join (join row13520 row13521) (join row13522 row13523)) (join (join row13524 row13525) (join row13526 row13527))) (join (join (join row13528 row13529) (join row13530 row13531)) (join (join row13532 row13533) (join row13534 row13535))))) (join (join (join (join (join row13536 row13537) (join row13538 row13539)) (join (join row13540 row13541) (join row13542 row13543))) (join (join (join row13544 row13545) (join row13546 row13547)) (join (join row13548 row13549) (join row13550 row13551)))) (join (join (join (join row13552 row13553) (join row13554 row13555)) (join (join row13556 row13557) (join row13558 row13559))) (join (join (join row13560 row13561) (join row13562 row13563)) (join (join row13564 row13565) (join row13566 row13567)))))))) (join (join (join (join (join (join (join (join row13568 row13569) (join row13570 row13571)) (join (join row13572 row13573) (join row13574 row13575))) (join (join (join row13576 row13577) (join row13578 row13579)) (join (join row13580 row13581) (join row13582 row13583)))) (join (join (join (join row13584 row13585) (join row13586 row13587)) (join (join row13588 row13589) (join row13590 row13591))) (join (join (join row13592 row13593) (join row13594 row13595)) (join (join row13596 row13597) (join row13598 row13599))))) (join (join (join (join (join row13600 row13601) (join row13602 row13603)) (join (join row13604 row13605) (join row13606 row13607))) (join (join (join row13608 row13609) (join row13610 row13611)) (join (join row13612 row13613) (join row13614 row13615)))) (join (join (join (join row13616 row13617) (join row13618 row13619)) (join (join row13620 row13621) (join row13622 row13623))) (join (join (join row13624 row13625) (join row13626 row13627)) (join (join row13628 row13629) (join row13630 row13631)))))) (join (join (join (join (join (join row13632 row13633) (join row13634 row13635)) (join (join row13636 row13637) (join row13638 row13639))) (join (join (join row13640 row13641) (join row13642 row13643)) (join (join row13644 row13645) (join row13646 row13647)))) (join (join (join (join row13648 row13649) (join row13650 row13651)) (join (join row13652 row13653) (join row13654 row13655))) (join (join (join row13656 row13657) (join row13658 row13659)) (join (join row13660 row13661) (join row13662 row13663))))) (join (join (join (join (join row13664 row13665) (join row13666 row13667)) (join (join row13668 row13669) (join row13670 row13671))) (join (join (join row13672 row13673) (join row13674 row13675)) (join (join row13676 row13677) (join row13678 row13679)))) (join (join (join (join row13680 row13681) (join row13682 row13683)) (join (join row13684 row13685) (join row13686 row13687))) (join (join (join row13688 row13689) (join row13690 row13691)) (join (join row13692 row13693) (join row13694 row13695))))))) (join (join (join (join (join (join (join row13696 row13697) (join row13698 row13699)) (join (join row13700 row13701) (join row13702 row13703))) (join (join (join row13704 row13705) (join row13706 row13707)) (join (join row13708 row13709) (join row13710 row13711)))) (join (join (join (join row13712 row13713) (join row13714 row13715)) (join (join row13716 row13717) (join row13718 row13719))) (join (join (join row13720 row13721) (join row13722 row13723)) (join (join row13724 row13725) (join row13726 row13727))))) (join (join (join (join (join row13728 row13729) (join row13730 row13731)) (join (join row13732 row13733) (join row13734 row13735))) (join (join (join row13736 row13737) (join row13738 row13739)) (join (join row13740 row13741) (join row13742 row13743)))) (join (join (join (join row13744 row13745) (join row13746 row13747)) (join (join row13748 row13749) (join row13750 row13751))) (join (join (join row13752 row13753) (join row13754 row13755)) (join (join row13756 row13757) (join row13758 row13759)))))) (join (join (join (join (join (join row13760 row13761) (join row13762 row13763)) (join (join row13764 row13765) (join row13766 row13767))) (join (join (join row13768 row13769) (join row13770 row13771)) (join (join row13772 row13773) (join row13774 row13775)))) (join (join (join (join row13776 row13777) (join row13778 row13779)) (join (join row13780 row13781) (join row13782 row13783))) (join (join (join row13784 row13785) (join row13786 row13787)) (join (join row13788 row13789) (join row13790 row13791))))) (join (join (join (join (join row13792 row13793) (join row13794 row13795)) (join (join row13796 row13797) (join row13798 row13799))) (join (join (join row13800 row13801) (join row13802 row13803)) (join (join row13804 row13805) (join row13806 row13807)))) (join (join (join (join row13808 row13809) (join row13810 row13811)) (join (join row13812 row13813) (join row13814 row13815))) (join (join (join row13816 row13817) (join row13818 row13819)) (join (join row13820 row13821) (join row13822 row13823)))))))))

end Erdos470PrimePairs.Finite
