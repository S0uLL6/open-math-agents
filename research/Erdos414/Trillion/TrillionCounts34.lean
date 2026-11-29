module
public import TrillionCounts33
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180425 : (Nat.divisors 1000850180425).card = 24 :=
  certified_count (f:=[(5,2),(17,1),(4391,1),(536311,1)]) (.cons pr5 (.cons pr17 (.cons pr4391 (.cons pr536311 .nil)))) (by decide +kernel)
theorem count1000850180426 : (Nat.divisors 1000850180426).card = 8 :=
  certified_count (f:=[(2,1),(1753,1),(285467821,1)]) (.cons pr2 (.cons pr1753 (.cons pr285467821 .nil))) (by decide +kernel)
theorem count1000850180427 : (Nat.divisors 1000850180427).card = 40 :=
  certified_count (f:=[(3,4),(61,1),(101,1),(2005547,1)]) (.cons pr3 (.cons pr61 (.cons pr101 (.cons pr2005547 .nil)))) (by decide +kernel)
theorem count1000850180428 : (Nat.divisors 1000850180428).card = 96 :=
  certified_count (f:=[(2,2),(7,1),(23,1),(107,1),(163,1),(89107,1)]) (.cons pr2 (.cons pr7 (.cons pr23 (.cons pr107 (.cons pr163 (.cons pr89107 .nil)))))) (by decide +kernel)
theorem count1000850180429 : (Nat.divisors 1000850180429).card = 32 :=
  certified_count (f:=[(11,1),(103,1),(269,1),(883,1),(3719,1)]) (.cons pr11 (.cons pr103 (.cons pr269 (.cons pr883 (.cons pr3719 .nil))))) (by decide +kernel)
theorem count1000850180430 : (Nat.divisors 1000850180430).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(5,1),(47,1),(709822823,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr47 (.cons pr709822823 .nil))))) (by decide +kernel)
theorem count1000850180431 : (Nat.divisors 1000850180431).card = 4 :=
  certified_count (f:=[(3851,1),(259893581,1)]) (.cons pr3851 (.cons pr259893581 .nil)) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
