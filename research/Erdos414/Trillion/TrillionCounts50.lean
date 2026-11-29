module
public import TrillionCounts49
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180962 : (Nat.divisors 1000850180962).card = 8 :=
  certified_count (f:=[(2,1),(71,1),(7048240711,1)]) (.cons pr2 (.cons pr71 (.cons pr7048240711 .nil))) (by decide +kernel)
theorem count1000850180964 : (Nat.divisors 1000850180964).card = 24 :=
  certified_count (f:=[(2,2),(3,1),(1303,1),(64009349,1)]) (.cons pr2 (.cons pr3 (.cons pr1303 (.cons pr64009349 .nil)))) (by decide +kernel)
theorem count1000850180970 : (Nat.divisors 1000850180970).card = 16 :=
  certified_count (f:=[(2,1),(3,1),(5,1),(33361672699,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr33361672699 .nil)))) (by decide +kernel)
theorem count1000850180986 : (Nat.divisors 1000850180986).card = 8 :=
  certified_count (f:=[(2,1),(17,1),(29436770029,1)]) (.cons pr2 (.cons pr17 (.cons pr29436770029 .nil))) (by decide +kernel)
theorem count1000850180988 : (Nat.divisors 1000850180988).card = 48 :=
  certified_count (f:=[(2,2),(3,1),(7,1),(751,1),(15865357,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr751 (.cons pr15865357 .nil))))) (by decide +kernel)
theorem count1000850180994 : (Nat.divisors 1000850180994).card = 160 :=
  certified_count (f:=[(2,1),(3,4),(47,1),(151,1),(587,1),(1483,1)]) (.cons pr2 (.cons pr3 (.cons pr47 (.cons pr151 (.cons pr587 (.cons pr1483 .nil)))))) (by decide +kernel)
theorem count1000850181008 : (Nat.divisors 1000850181008).card = 20 :=
  certified_count (f:=[(2,4),(1279,1),(48907847,1)]) (.cons pr2 (.cons pr1279 (.cons pr48907847 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
