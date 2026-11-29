module
public import TrillionPrimes54
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr20851045421 : Nat.Prime 20851045421 :=
  certified_prime (a:=2) (f:=[(2,2),(5,1),(127,1),(269,1),(30517,1)]) (.cons pr2 (.cons pr5 (.cons pr127 (.cons pr269 (.cons pr30517 .nil))))) (by decide +kernel)
theorem pr21294684689 : Nat.Prime 21294684689 :=
  certified_prime (a:=3) (f:=[(2,4),(23,1),(29,1),(367,1),(5437,1)]) (.cons pr2 (.cons pr23 (.cons pr29 (.cons pr367 (.cons pr5437 .nil))))) (by decide +kernel)
theorem pr21757612627 : Nat.Prime 21757612627 :=
  certified_prime (a:=2) (f:=[(2,1),(3,2),(131,1),(277,1),(33311,1)]) (.cons pr2 (.cons pr3 (.cons pr131 (.cons pr277 (.cons pr33311 .nil))))) (by decide +kernel)
theorem pr22241115119 : Nat.Prime 22241115119 :=
  certified_prime (a:=11) (f:=[(2,1),(11120557559,1)]) (.cons pr2 (.cons pr11120557559 .nil)) (by decide +kernel)
theorem pr22746595007 : Nat.Prime 22746595007 :=
  certified_prime (a:=5) (f:=[(2,1),(37,1),(67,1),(1229,1),(3733,1)]) (.cons pr2 (.cons pr37 (.cons pr67 (.cons pr1229 (.cons pr3733 .nil))))) (by decide +kernel)
theorem pr23275585589 : Nat.Prime 23275585589 :=
  certified_prime (a:=2) (f:=[(2,2),(167,1),(5231,1),(6661,1)]) (.cons pr2 (.cons pr167 (.cons pr5231 (.cons pr6661 .nil)))) (by decide +kernel)
theorem pr23275585591 : Nat.Prime 23275585591 :=
  certified_prime (a:=11) (f:=[(2,1),(3,1),(5,1),(503,1),(1542451,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr503 (.cons pr1542451 .nil))))) (by decide +kernel)
theorem pr23829766189 : Nat.Prime 23829766189 :=
  certified_prime (a:=6) (f:=[(2,2),(3,1),(263,1),(317,1),(23819,1)]) (.cons pr2 (.cons pr3 (.cons pr263 (.cons pr317 (.cons pr23819 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
