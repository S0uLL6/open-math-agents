module
public import TrillionCounts00
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850179770 : (Nat.divisors 1000850179770).card = 192 :=
  certified_count (f:=[(2,1),(3,2),(5,1),(7,1),(31,1),(1931,1),(26539,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr31 (.cons pr1931 (.cons pr26539 .nil))))))) (by decide +kernel)
theorem count1000850179800 : (Nat.divisors 1000850179800).card = 96 :=
  certified_count (f:=[(2,3),(3,1),(5,2),(2477,1),(673429,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr2477 (.cons pr673429 .nil))))) (by decide +kernel)
theorem count1000850179812 : (Nat.divisors 1000850179812).card = 48 :=
  certified_count (f:=[(2,2),(3,1),(7,1),(6529,1),(1824917,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr6529 (.cons pr1824917 .nil))))) (by decide +kernel)
theorem count1000850179824 : (Nat.divisors 1000850179824).card = 60 :=
  certified_count (f:=[(2,4),(3,2),(11,1),(631849861,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr631849861 .nil)))) (by decide +kernel)
theorem count1000850179860 : (Nat.divisors 1000850179860).card = 168 :=
  certified_count (f:=[(2,2),(3,6),(5,1),(12757,1),(5381,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr12757 (.cons pr5381 .nil))))) (by decide +kernel)
theorem count1000850179872 : (Nat.divisors 1000850179872).card = 96 :=
  certified_count (f:=[(2,5),(3,1),(29,1),(10627,1),(33829,1)]) (.cons pr2 (.cons pr3 (.cons pr29 (.cons pr10627 (.cons pr33829 .nil))))) (by decide +kernel)
theorem count1000850179890 : (Nat.divisors 1000850179890).card = 96 :=
  certified_count (f:=[(2,1),(3,1),(5,1),(11,2),(431,1),(639713,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11 (.cons pr431 (.cons pr639713 .nil)))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
