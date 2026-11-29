module
public import TrillionCounts22
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180348 : (Nat.divisors 1000850180348).card = 6 :=
  certified_count (f:=[(2,2),(250212545087,1)]) (.cons pr2 (.cons pr250212545087 .nil)) (by decide +kernel)
theorem count1000850180349 : (Nat.divisors 1000850180349).card = 8 :=
  certified_count (f:=[(3,1),(389,1),(857626547,1)]) (.cons pr3 (.cons pr389 (.cons pr857626547 .nil))) (by decide +kernel)
theorem count1000850180350 : (Nat.divisors 1000850180350).card = 24 :=
  certified_count (f:=[(2,1),(5,2),(228737,1),(87511,1)]) (.cons pr2 (.cons pr5 (.cons pr228737 (.cons pr87511 .nil)))) (by decide +kernel)
theorem count1000850180351 : (Nat.divisors 1000850180351).card = 12 :=
  certified_count (f:=[(7,1),(53,2),(50900177,1)]) (.cons pr7 (.cons pr53 (.cons pr50900177 .nil))) (by decide +kernel)
theorem count1000850180352 : (Nat.divisors 1000850180352).card = 72 :=
  certified_count (f:=[(2,8),(3,1),(11,1),(118471849,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr118471849 .nil)))) (by decide +kernel)
theorem count1000850180353 : (Nat.divisors 1000850180353).card = 4 :=
  certified_count (f:=[(137,1),(7305475769,1)]) (.cons pr137 (.cons pr7305475769 .nil)) (by decide +kernel)
theorem count1000850180354 : (Nat.divisors 1000850180354).card = 8 :=
  certified_count (f:=[(2,1),(1063709,1),(470453,1)]) (.cons pr2 (.cons pr1063709 (.cons pr470453 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
