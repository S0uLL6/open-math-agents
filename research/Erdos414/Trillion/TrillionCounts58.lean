module
public import TrillionCounts57
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850181558 : (Nat.divisors 1000850181558).card = 64 :=
  certified_count (f:=[(2,1),(3,1),(41,1),(47,1),(5521,1),(15679,1)]) (.cons pr2 (.cons pr3 (.cons pr41 (.cons pr47 (.cons pr5521 (.cons pr15679 .nil)))))) (by decide +kernel)
theorem count1000850181570 : (Nat.divisors 1000850181570).card = 96 :=
  certified_count (f:=[(2,1),(3,2),(5,1),(53,1),(433,1),(484577,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr53 (.cons pr433 (.cons pr484577 .nil)))))) (by decide +kernel)
theorem count1000850181602 : (Nat.divisors 1000850181602).card = 4 :=
  certified_count (f:=[(2,1),(500425090801,1)]) (.cons pr2 (.cons pr500425090801 .nil)) (by decide +kernel)
theorem count1000850181606 : (Nat.divisors 1000850181606).card = 24 :=
  certified_count (f:=[(2,1),(3,2),(11,1),(5054798897,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr5054798897 .nil)))) (by decide +kernel)
theorem count1000850181622 : (Nat.divisors 1000850181622).card = 8 :=
  certified_count (f:=[(2,1),(109,1),(4591055879,1)]) (.cons pr2 (.cons pr109 (.cons pr4591055879 .nil))) (by decide +kernel)
theorem count1000850181630 : (Nat.divisors 1000850181630).card = 64 :=
  certified_count (f:=[(2,1),(3,1),(5,1),(13,1),(31,1),(82783307,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr13 (.cons pr31 (.cons pr82783307 .nil)))))) (by decide +kernel)
theorem count1000850181666 : (Nat.divisors 1000850181666).card = 32 :=
  certified_count (f:=[(2,1),(3,1),(17,1),(421,1),(23307023,1)]) (.cons pr2 (.cons pr3 (.cons pr17 (.cons pr421 (.cons pr23307023 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
