module
public import TrillionCounts29
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180397 : (Nat.divisors 1000850180397).card = 8 :=
  certified_count (f:=[(3,1),(3119,1),(106962721,1)]) (.cons pr3 (.cons pr3119 (.cons pr106962721 .nil))) (by decide +kernel)
theorem count1000850180398 : (Nat.divisors 1000850180398).card = 8 :=
  certified_count (f:=[(2,1),(67,1),(7469031197,1)]) (.cons pr2 (.cons pr67 (.cons pr7469031197 .nil))) (by decide +kernel)
theorem count1000850180399 : (Nat.divisors 1000850180399).card = 4 :=
  certified_count (f:=[(1129,1),(886492631,1)]) (.cons pr1129 (.cons pr886492631 .nil)) (by decide +kernel)
theorem count1000850180400 : (Nat.divisors 1000850180400).card = 480 :=
  certified_count (f:=[(2,4),(3,3),(5,2),(7,1),(397,1),(33347,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr397 (.cons pr33347 .nil)))))) (by decide +kernel)
theorem count1000850180401 : (Nat.divisors 1000850180401).card = 2 :=
  certified_count (f:=[(1000850180401,1)]) (.cons pr1000850180401 .nil) (by decide +kernel)
theorem count1000850180402 : (Nat.divisors 1000850180402).card = 16 :=
  certified_count (f:=[(2,1),(857,1),(3527,1),(165559,1)]) (.cons pr2 (.cons pr857 (.cons pr3527 (.cons pr165559 .nil)))) (by decide +kernel)
theorem count1000850180403 : (Nat.divisors 1000850180403).card = 16 :=
  certified_count (f:=[(3,1),(131,1),(421,1),(6049151,1)]) (.cons pr3 (.cons pr131 (.cons pr421 (.cons pr6049151 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
