module
public import TrillionCounts41
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180518 : (Nat.divisors 1000850180518).card = 8 :=
  certified_count (f:=[(2,1),(1879,1),(266325221,1)]) (.cons pr2 (.cons pr1879 (.cons pr266325221 .nil))) (by decide +kernel)
theorem count1000850180520 : (Nat.divisors 1000850180520).card = 128 :=
  certified_count (f:=[(2,3),(3,1),(5,1),(23,1),(31541,1),(11497,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr23 (.cons pr31541 (.cons pr11497 .nil)))))) (by decide +kernel)
theorem count1000850180523 : (Nat.divisors 1000850180523).card = 16 :=
  certified_count (f:=[(3,1),(37,1),(9491,1),(950023,1)]) (.cons pr3 (.cons pr37 (.cons pr9491 (.cons pr950023 .nil)))) (by decide +kernel)
theorem count1000850180524 : (Nat.divisors 1000850180524).card = 12 :=
  certified_count (f:=[(2,2),(47,1),(5323671173,1)]) (.cons pr2 (.cons pr47 (.cons pr5323671173 .nil))) (by decide +kernel)
theorem count1000850180526 : (Nat.divisors 1000850180526).card = 48 :=
  certified_count (f:=[(2,1),(3,2),(7,1),(5387,1),(1474523,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr5387 (.cons pr1474523 .nil))))) (by decide +kernel)
theorem count1000850180536 : (Nat.divisors 1000850180536).card = 16 :=
  certified_count (f:=[(2,3),(71,1),(1762060177,1)]) (.cons pr2 (.cons pr71 (.cons pr1762060177 .nil))) (by decide +kernel)
theorem count1000850180538 : (Nat.divisors 1000850180538).card = 64 :=
  certified_count (f:=[(2,1),(3,1),(13,1),(59,1),(4201,1),(51769,1)]) (.cons pr2 (.cons pr3 (.cons pr13 (.cons pr59 (.cons pr4201 (.cons pr51769 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
