module
public import TrillionCounts40
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180504 : (Nat.divisors 1000850180504).card = 32 :=
  certified_count (f:=[(2,3),(409,1),(1223,1),(250109,1)]) (.cons pr2 (.cons pr409 (.cons pr1223 (.cons pr250109 .nil)))) (by decide +kernel)
theorem count1000850180508 : (Nat.divisors 1000850180508).card = 120 :=
  certified_count (f:=[(2,2),(3,4),(199,1),(283,1),(54851,1)]) (.cons pr2 (.cons pr3 (.cons pr199 (.cons pr283 (.cons pr54851 .nil))))) (by decide +kernel)
theorem count1000850180509 : (Nat.divisors 1000850180509).card = 8 :=
  certified_count (f:=[(953,1),(1367,1),(768259,1)]) (.cons pr953 (.cons pr1367 (.cons pr768259 .nil))) (by decide +kernel)
theorem count1000850180510 : (Nat.divisors 1000850180510).card = 192 :=
  certified_count (f:=[(2,1),(5,1),(17,1),(19,1),(29,1),(53,1),(449,2)]) (.cons pr2 (.cons pr5 (.cons pr17 (.cons pr19 (.cons pr29 (.cons pr53 (.cons pr449 .nil))))))) (by decide +kernel)
theorem count1000850180512 : (Nat.divisors 1000850180512).card = 144 :=
  certified_count (f:=[(2,5),(7,2),(13,1),(563,1),(87211,1)]) (.cons pr2 (.cons pr7 (.cons pr13 (.cons pr563 (.cons pr87211 .nil))))) (by decide +kernel)
theorem count1000850180513 : (Nat.divisors 1000850180513).card = 4 :=
  certified_count (f:=[(311,1),(3218167783,1)]) (.cons pr311 (.cons pr3218167783 .nil)) (by decide +kernel)
theorem count1000850180517 : (Nat.divisors 1000850180517).card = 24 :=
  certified_count (f:=[(3,2),(11,1),(216577,1),(46679,1)]) (.cons pr3 (.cons pr11 (.cons pr216577 (.cons pr46679 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
