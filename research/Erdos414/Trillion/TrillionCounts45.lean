module
public import TrillionCounts44
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180619 : (Nat.divisors 1000850180619).card = 4 :=
  certified_count (f:=[(3,1),(333616726873,1)]) (.cons pr3 (.cons pr333616726873 .nil)) (by decide +kernel)
theorem count1000850180623 : (Nat.divisors 1000850180623).card = 2 :=
  certified_count (f:=[(1000850180623,1)]) (.cons pr1000850180623 .nil) (by decide +kernel)
theorem count1000850180625 : (Nat.divisors 1000850180625).card = 45 :=
  certified_count (f:=[(3,2),(5,4),(13339,2)]) (.cons pr3 (.cons pr5 (.cons pr13339 .nil))) (by decide +kernel)
theorem count1000850180628 : (Nat.divisors 1000850180628).card = 24 :=
  certified_count (f:=[(2,2),(3,1),(43,1),(1939632133,1)]) (.cons pr2 (.cons pr3 (.cons pr43 (.cons pr1939632133 .nil)))) (by decide +kernel)
theorem count1000850180638 : (Nat.divisors 1000850180638).card = 64 :=
  certified_count (f:=[(2,1),(7,1),(11,1),(31,1),(18617,1),(11261,1)]) (.cons pr2 (.cons pr7 (.cons pr11 (.cons pr31 (.cons pr18617 (.cons pr11261 .nil)))))) (by decide +kernel)
theorem count1000850180648 : (Nat.divisors 1000850180648).card = 8 :=
  certified_count (f:=[(2,3),(125106272581,1)]) (.cons pr2 (.cons pr125106272581 .nil)) (by decide +kernel)
theorem count1000850180652 : (Nat.divisors 1000850180652).card = 72 :=
  certified_count (f:=[(2,2),(3,2),(7,1),(10369,1),(383029,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr10369 (.cons pr383029 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
