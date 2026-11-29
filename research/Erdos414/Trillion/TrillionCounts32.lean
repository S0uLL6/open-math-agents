module
public import TrillionCounts31
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem count1000850180411 : (Nat.divisors 1000850180411).card = 4 :=
  certified_count (f:=[(683,1),(1465373617,1)]) (.cons pr683 (.cons pr1465373617 .nil)) (by decide +kernel)
theorem count1000850180412 : (Nat.divisors 1000850180412).card = 48 :=
  certified_count (f:=[(2,2),(3,1),(37,1),(73,1),(30879001,1)]) (.cons pr2 (.cons pr3 (.cons pr37 (.cons pr73 (.cons pr30879001 .nil))))) (by decide +kernel)
theorem count1000850180413 : (Nat.divisors 1000850180413).card = 4 :=
  certified_count (f:=[(43,1),(23275585591,1)]) (.cons pr43 (.cons pr23275585591 .nil)) (by decide +kernel)
theorem count1000850180414 : (Nat.divisors 1000850180414).card = 48 :=
  certified_count (f:=[(2,1),(7,2),(127,1),(809,1),(99401,1)]) (.cons pr2 (.cons pr7 (.cons pr127 (.cons pr809 (.cons pr99401 .nil))))) (by decide +kernel)
theorem count1000850180415 : (Nat.divisors 1000850180415).card = 16 :=
  certified_count (f:=[(3,1),(5,1),(19,1),(3511755019,1)]) (.cons pr3 (.cons pr5 (.cons pr19 (.cons pr3511755019 .nil)))) (by decide +kernel)
theorem count1000850180416 : (Nat.divisors 1000850180416).card = 28 :=
  certified_count (f:=[(2,6),(6679,1),(2341411,1)]) (.cons pr2 (.cons pr6679 (.cons pr2341411 .nil))) (by decide +kernel)
theorem count1000850180417 : (Nat.divisors 1000850180417).card = 8 :=
  certified_count (f:=[(337,1),(641,1),(4633201,1)]) (.cons pr337 (.cons pr641 (.cons pr4633201 .nil))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
