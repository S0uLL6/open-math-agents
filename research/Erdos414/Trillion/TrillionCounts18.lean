module
public import TrillionCounts17
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180308 : (Nat.divisors 1000850180308).card = 12 :=
  certified_count (f:=[(2,2),(11,1),(22746595007,1)]) (.cons pr2 (.cons pr11 (.cons pr22746595007 .nil))) (by decide +kernel)
theorem count1000850180310 : (Nat.divisors 1000850180310).card = 24 :=
  certified_count (f:=[(2,1),(3,2),(5,1),(11120557559,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr11120557559 .nil)))) (by decide +kernel)
theorem count1000850180312 : (Nat.divisors 1000850180312).card = 16 :=
  certified_count (f:=[(2,3),(97,1),(1289755387,1)]) (.cons pr2 (.cons pr97 (.cons pr1289755387 .nil))) (by decide +kernel)
theorem count1000850180313 : (Nat.divisors 1000850180313).card = 32 :=
  certified_count (f:=[(3,1),(23,1),(1013,1),(2411,1),(5939,1)]) (.cons pr3 (.cons pr23 (.cons pr1013 (.cons pr2411 (.cons pr5939 .nil))))) (by decide +kernel)
theorem count1000850180316 : (Nat.divisors 1000850180316).card = 72 :=
  certified_count (f:=[(2,2),(3,1),(7,2),(89,1),(19125013,1)]) (.cons pr2 (.cons pr3 (.cons pr7 (.cons pr89 (.cons pr19125013 .nil))))) (by decide +kernel)
theorem count1000850180318 : (Nat.divisors 1000850180318).card = 4 :=
  certified_count (f:=[(2,1),(500425090159,1)]) (.cons pr2 (.cons pr500425090159 .nil)) (by decide +kernel)
theorem count1000850180319 : (Nat.divisors 1000850180319).card = 32 :=
  certified_count (f:=[(3,3),(11,1),(821,1),(4104587,1)]) (.cons pr3 (.cons pr11 (.cons pr821 (.cons pr4104587 .nil)))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
