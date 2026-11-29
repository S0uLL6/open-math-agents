module
public import TrillionCounts54
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850181354 : (Nat.divisors 1000850181354).card = 12 :=
  certified_count (f:=[(2,1),(3,2),(55602787853,1)]) (.cons pr2 (.cons pr3 (.cons pr55602787853 .nil))) (by decide +kernel)
theorem count1000850181366 : (Nat.divisors 1000850181366).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(7,1),(4133,1),(5765731,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr4133 (.cons pr5765731 .nil))))) (by decide +kernel)
theorem count1000850181368 : (Nat.divisors 1000850181368).card = 8 :=
  certified_count (f:=[(2,3),(125106272671,1)]) (.cons pr2 (.cons pr125106272671 .nil)) (by decide +kernel)
theorem count1000850181376 : (Nat.divisors 1000850181376).card = 36 :=
  certified_count (f:=[(2,8),(503,1),(7772507,1)]) (.cons pr2 (.cons pr503 (.cons pr7772507 .nil))) (by decide +kernel)
theorem count1000850181398 : (Nat.divisors 1000850181398).card = 8 :=
  certified_count (f:=[(2,1),(2531,1),(197718329,1)]) (.cons pr2 (.cons pr2531 (.cons pr197718329 .nil))) (by decide +kernel)
theorem count1000850181406 : (Nat.divisors 1000850181406).card = 8 :=
  certified_count (f:=[(2,1),(163,1),(3070092581,1)]) (.cons pr2 (.cons pr163 (.cons pr3070092581 .nil))) (by decide +kernel)
theorem count1000850181412 : (Nat.divisors 1000850181412).card = 12 :=
  certified_count (f:=[(2,2),(5179,1),(48312907,1)]) (.cons pr2 (.cons pr5179 (.cons pr48312907 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
