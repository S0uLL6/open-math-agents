module
public import TrillionCounts03
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180010 : (Nat.divisors 1000850180010).card = 128 :=
  certified_count (f:=[(2,1),(3,1),(5,1),(131,1),(227,1),(673,1),(1667,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr131 (.cons pr227 (.cons pr673 (.cons pr1667 .nil))))))) (by decide +kernel)
theorem count1000850180016 : (Nat.divisors 1000850180016).card = 80 :=
  certified_count (f:=[(2,4),(3,1),(19,1),(271,1),(4049533,1)]) (.cons pr2 (.cons pr3 (.cons pr19 (.cons pr271 (.cons pr4049533 .nil))))) (by decide +kernel)
theorem count1000850180022 : (Nat.divisors 1000850180022).card = 200 :=
  certified_count (f:=[(2,1),(3,4),(7,4),(11,1),(233921,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr11 (.cons pr233921 .nil))))) (by decide +kernel)
theorem count1000850180032 : (Nat.divisors 1000850180032).card = 28 :=
  certified_count (f:=[(2,6),(83,1),(188413061,1)]) (.cons pr2 (.cons pr83 (.cons pr188413061 .nil))) (by decide +kernel)
theorem count1000850180040 : (Nat.divisors 1000850180040).card = 48 :=
  certified_count (f:=[(2,3),(3,2),(5,1),(2780139389,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr2780139389 .nil)))) (by decide +kernel)
theorem count1000850180064 : (Nat.divisors 1000850180064).card = 48 :=
  certified_count (f:=[(2,5),(3,1),(7,1),(1489360387,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr1489360387 .nil)))) (by decide +kernel)
theorem count1000850180070 : (Nat.divisors 1000850180070).card = 64 :=
  certified_count (f:=[(2,1),(3,1),(5,1),(13,1),(17783,1),(144311,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr13 (.cons pr17783 (.cons pr144311 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
