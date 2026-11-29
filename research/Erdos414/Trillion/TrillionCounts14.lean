module
public import TrillionCounts13
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180265 : (Nat.divisors 1000850180265).card = 80 :=
  certified_count (f:=[(3,4),(5,1),(13,1),(163,1),(1166227,1)]) (.cons pr3 (.cons pr5 (.cons pr13 (.cons pr163 (.cons pr1166227 .nil))))) (by decide +kernel)
theorem count1000850180266 : (Nat.divisors 1000850180266).card = 32 :=
  certified_count (f:=[(2,1),(31,1),(73,1),(1109,1),(199399,1)]) (.cons pr2 (.cons pr31 (.cons pr73 (.cons pr1109 (.cons pr199399 .nil))))) (by decide +kernel)
theorem count1000850180267 : (Nat.divisors 1000850180267).card = 48 :=
  certified_count (f:=[(7,2),(23,1),(181,1),(991,1),(4951,1)]) (.cons pr7 (.cons pr23 (.cons pr181 (.cons pr991 (.cons pr4951 .nil))))) (by decide +kernel)
theorem count1000850180268 : (Nat.divisors 1000850180268).card = 12 :=
  certified_count (f:=[(2,2),(3,1),(83404181689,1)]) (.cons pr2 (.cons pr3 (.cons pr83404181689 .nil))) (by decide +kernel)
theorem count1000850180270 : (Nat.divisors 1000850180270).card = 8 :=
  certified_count (f:=[(2,1),(5,1),(100085018027,1)]) (.cons pr2 (.cons pr5 (.cons pr100085018027 .nil))) (by decide +kernel)
theorem count1000850180272 : (Nat.divisors 1000850180272).card = 40 :=
  certified_count (f:=[(2,4),(17,1),(131,1),(28088521,1)]) (.cons pr2 (.cons pr17 (.cons pr131 (.cons pr28088521 .nil)))) (by decide +kernel)
theorem count1000850180274 : (Nat.divisors 1000850180274).card = 48 :=
  certified_count (f:=[(2,1),(3,2),(7,1),(937,1),(8477327,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr937 (.cons pr8477327 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
