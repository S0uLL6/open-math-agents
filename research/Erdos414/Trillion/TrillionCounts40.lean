module
public import TrillionCounts39
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180481 : (Nat.divisors 1000850180481).card = 32 :=
  certified_count (f:=[(3,3),(29,1),(3833,1),(333479,1)]) (.cons pr3 (.cons pr29 (.cons pr3833 (.cons pr333479 .nil)))) (by decide +kernel)
theorem count1000850180486 : (Nat.divisors 1000850180486).card = 32 :=
  certified_count (f:=[(2,1),(13,1),(37,1),(4373,1),(237911,1)]) (.cons pr2 (.cons pr13 (.cons pr37 (.cons pr4373 (.cons pr237911 .nil))))) (by decide +kernel)
theorem count1000850180490 : (Nat.divisors 1000850180490).card = 48 :=
  certified_count (f:=[(2,1),(3,2),(5,1),(137,1),(81171953,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr137 (.cons pr81171953 .nil))))) (by decide +kernel)
theorem count1000850180493 : (Nat.divisors 1000850180493).card = 16 :=
  certified_count (f:=[(3,1),(17,1),(197,1),(99616819,1)]) (.cons pr3 (.cons pr17 (.cons pr197 (.cons pr99616819 .nil)))) (by decide +kernel)
theorem count1000850180496 : (Nat.divisors 1000850180496).card = 40 :=
  certified_count (f:=[(2,4),(3,1),(9209,1),(2264203,1)]) (.cons pr2 (.cons pr3 (.cons pr9209 (.cons pr2264203 .nil)))) (by decide +kernel)
theorem count1000850180499 : (Nat.divisors 1000850180499).card = 24 :=
  certified_count (f:=[(3,2),(13,1),(43,1),(198936629,1)]) (.cons pr3 (.cons pr13 (.cons pr43 (.cons pr198936629 .nil)))) (by decide +kernel)
theorem count1000850180502 : (Nat.divisors 1000850180502).card = 8 :=
  certified_count (f:=[(2,1),(3,1),(166808363417,1)]) (.cons pr2 (.cons pr3 (.cons pr166808363417 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
