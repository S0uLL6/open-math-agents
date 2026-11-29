module
public import TrillionCounts25
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180369 : (Nat.divisors 1000850180369).card = 16 :=
  certified_count (f:=[(13,1),(41,1),(1877,1),(1000409,1)]) (.cons pr13 (.cons pr41 (.cons pr1877 (.cons pr1000409 .nil)))) (by decide +kernel)
theorem count1000850180370 : (Nat.divisors 1000850180370).card = 64 :=
  certified_count (f:=[(2,1),(3,1),(5,1),(43,1),(503,1),(1542451,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr43 (.cons pr503 (.cons pr1542451 .nil)))))) (by decide +kernel)
theorem count1000850180371 : (Nat.divisors 1000850180371).card = 4 :=
  certified_count (f:=[(24593,1),(40696547,1)]) (.cons pr24593 (.cons pr40696547 .nil)) (by decide +kernel)
theorem count1000850180372 : (Nat.divisors 1000850180372).card = 12 :=
  certified_count (f:=[(2,2),(7,1),(35744649299,1)]) (.cons pr2 (.cons pr7 (.cons pr35744649299 .nil))) (by decide +kernel)
theorem count1000850180373 : (Nat.divisors 1000850180373).card = 16 :=
  certified_count (f:=[(3,3),(617,1),(60078647,1)]) (.cons pr3 (.cons pr617 (.cons pr60078647 .nil))) (by decide +kernel)
theorem count1000850180374 : (Nat.divisors 1000850180374).card = 40 :=
  certified_count (f:=[(2,1),(11,4),(17,1),(2010571,1)]) (.cons pr2 (.cons pr11 (.cons pr17 (.cons pr2010571 .nil)))) (by decide +kernel)
theorem count1000850180375 : (Nat.divisors 1000850180375).card = 32 :=
  certified_count (f:=[(5,3),(37,1),(79,1),(2739241,1)]) (.cons pr5 (.cons pr37 (.cons pr79 (.cons pr2739241 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
