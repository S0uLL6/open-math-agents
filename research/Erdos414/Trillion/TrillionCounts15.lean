module
public import TrillionCounts14
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180275 : (Nat.divisors 1000850180275).card = 24 :=
  certified_count (f:=[(5,2),(11,1),(547,1),(6653483,1)]) (.cons pr5 (.cons pr11 (.cons pr547 (.cons pr6653483 .nil)))) (by decide +kernel)
theorem count1000850180276 : (Nat.divisors 1000850180276).card = 6 :=
  certified_count (f:=[(2,2),(250212545069,1)]) (.cons pr2 (.cons pr250212545069 .nil)) (by decide +kernel)
theorem count1000850180278 : (Nat.divisors 1000850180278).card = 24 :=
  certified_count (f:=[(2,1),(13,1),(29,2),(45771983,1)]) (.cons pr2 (.cons pr13 (.cons pr29 (.cons pr45771983 .nil)))) (by decide +kernel)
theorem count1000850180280 : (Nat.divisors 1000850180280).card = 64 :=
  certified_count (f:=[(2,3),(3,1),(5,1),(3461,1),(2409829,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr3461 (.cons pr2409829 .nil))))) (by decide +kernel)
theorem count1000850180282 : (Nat.divisors 1000850180282).card = 32 :=
  certified_count (f:=[(2,1),(19,1),(1319,1),(1567,1),(12743,1)]) (.cons pr2 (.cons pr19 (.cons pr1319 (.cons pr1567 (.cons pr12743 .nil))))) (by decide +kernel)
theorem count1000850180283 : (Nat.divisors 1000850180283).card = 6 :=
  certified_count (f:=[(3,2),(111205575587,1)]) (.cons pr3 (.cons pr111205575587 .nil)) (by decide +kernel)
theorem count1000850180284 : (Nat.divisors 1000850180284).card = 48 :=
  certified_count (f:=[(2,2),(43,1),(167,1),(6661,1),(5231,1)]) (.cons pr2 (.cons pr43 (.cons pr167 (.cons pr6661 (.cons pr5231 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
