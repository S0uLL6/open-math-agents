module
public import TrillionCounts04
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180076 : (Nat.divisors 1000850180076).card = 48 :=
  certified_count (f:=[(2,2),(3,3),(46829,1),(197893,1)]) (.cons pr2 (.cons pr3 (.cons pr46829 (.cons pr197893 .nil)))) (by decide +kernel)
theorem count1000850180080 : (Nat.divisors 1000850180080).card = 160 :=
  certified_count (f:=[(2,4),(5,1),(31,1),(337,1),(487,1),(2459,1)]) (.cons pr2 (.cons pr5 (.cons pr31 (.cons pr337 (.cons pr487 (.cons pr2459 .nil)))))) (by decide +kernel)
theorem count1000850180085 : (Nat.divisors 1000850180085).card = 48 :=
  certified_count (f:=[(3,2),(5,1),(7,1),(17,1),(186900127,1)]) (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr17 (.cons pr186900127 .nil))))) (by decide +kernel)
theorem count1000850180088 : (Nat.divisors 1000850180088).card = 128 :=
  certified_count (f:=[(2,3),(3,1),(11,1),(151,1),(2749,1),(9133,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr151 (.cons pr2749 (.cons pr9133 .nil)))))) (by decide +kernel)
theorem count1000850180094 : (Nat.divisors 1000850180094).card = 12 :=
  certified_count (f:=[(2,1),(3,2),(55602787783,1)]) (.cons pr2 (.cons pr3 (.cons pr55602787783 .nil))) (by decide +kernel)
theorem count1000850180096 : (Nat.divisors 1000850180096).card = 192 :=
  certified_count (f:=[(2,11),(13,1),(109,1),(353,1),(977,1)]) (.cons pr2 (.cons pr13 (.cons pr109 (.cons pr353 (.cons pr977 .nil))))) (by decide +kernel)
theorem count1000850180100 : (Nat.divisors 1000850180100).card = 36 :=
  certified_count (f:=[(2,2),(3,1),(5,2),(3336167267,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr3336167267 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
