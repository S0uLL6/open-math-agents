module
public import TrillionPrimes64
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850179140 : (Nat.divisors 1000850179140).card = 432 :=
  certified_count (f:=[(2,2),(3,2),(5,1),(7,2),(23,1),(421,1),(11719,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr23 (.cons pr421 (.cons pr11719 .nil))))))) (by decide +kernel)
theorem count1000850179392 : (Nat.divisors 1000850179392).card = 84 :=
  certified_count (f:=[(2,6),(3,2),(7,1),(248226731,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr248226731 .nil)))) (by decide +kernel)
theorem count1000850179560 : (Nat.divisors 1000850179560).card = 512 :=
  certified_count (f:=[(2,3),(3,1),(5,1),(7,1),(11,1),(19,1),(293,1),(19457,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr11 (.cons pr19 (.cons pr293 (.cons pr19457 .nil)))))))) (by decide +kernel)
theorem count1000850179680 : (Nat.divisors 1000850179680).card = 288 :=
  certified_count (f:=[(2,5),(3,2),(5,1),(13,1),(5501,1),(9719,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr13 (.cons pr5501 (.cons pr9719 .nil)))))) (by decide +kernel)
theorem count1000850179692 : (Nat.divisors 1000850179692).card = 96 :=
  certified_count (f:=[(2,2),(3,1),(11,1),(23,1),(1181,1),(279137,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr23 (.cons pr1181 (.cons pr279137 .nil)))))) (by decide +kernel)
theorem count1000850179728 : (Nat.divisors 1000850179728).card = 480 :=
  certified_count (f:=[(2,4),(3,1),(7,2),(17,1),(67,1),(547,1),(683,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr17 (.cons pr67 (.cons pr547 (.cons pr683 .nil))))))) (by decide +kernel)
theorem count1000850179740 : (Nat.divisors 1000850179740).card = 48 :=
  certified_count (f:=[(2,2),(3,1),(5,1),(63103,1),(264343,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr63103 (.cons pr264343 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
