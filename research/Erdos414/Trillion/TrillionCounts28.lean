module
public import TrillionCounts27
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180383 : (Nat.divisors 1000850180383).card = 4 :=
  certified_count (f:=[(47,1),(21294684689,1)]) (.cons pr47 (.cons pr21294684689 .nil)) (by decide +kernel)
theorem count1000850180384 : (Nat.divisors 1000850180384).card = 12 :=
  certified_count (f:=[(2,5),(31276568137,1)]) (.cons pr2 (.cons pr31276568137 .nil)) (by decide +kernel)
theorem count1000850180385 : (Nat.divisors 1000850180385).card = 64 :=
  certified_count (f:=[(3,1),(5,1),(11,1),(419,1),(727,1),(19913,1)]) (.cons pr3 (.cons pr5 (.cons pr11 (.cons pr419 (.cons pr727 (.cons pr19913 .nil)))))) (by decide +kernel)
theorem count1000850180386 : (Nat.divisors 1000850180386).card = 32 :=
  certified_count (f:=[(2,1),(7,1),(1049,1),(8861,1),(7691,1)]) (.cons pr2 (.cons pr7 (.cons pr1049 (.cons pr8861 (.cons pr7691 .nil))))) (by decide +kernel)
theorem count1000850180387 : (Nat.divisors 1000850180387).card = 8 :=
  certified_count (f:=[(1213,1),(21683,1),(38053,1)]) (.cons pr1213 (.cons pr21683 (.cons pr38053 .nil))) (by decide +kernel)
theorem count1000850180388 : (Nat.divisors 1000850180388).card = 24 :=
  certified_count (f:=[(2,2),(3,1),(32303,1),(2581933,1)]) (.cons pr2 (.cons pr3 (.cons pr32303 (.cons pr2581933 .nil)))) (by decide +kernel)
theorem count1000850180389 : (Nat.divisors 1000850180389).card = 2 :=
  certified_count (f:=[(1000850180389,1)]) (.cons pr1000850180389 .nil) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
