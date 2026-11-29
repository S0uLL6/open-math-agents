module
public import TrillionPrimes62
public section
namespace Erdos414.OrbitWidth.Trillion
set_option maxRecDepth 16000
theorem pr1000850180329 : Nat.Prime 1000850180329 :=
  certified_prime (a:=7) (f:=[(2,3),(3,2),(31,1),(41,1),(10936819,1)]) (.cons pr2 (.cons pr3 (.cons pr31 (.cons pr41 (.cons pr10936819 .nil))))) (by decide +kernel)
theorem pr1000850180333 : Nat.Prime 1000850180333 :=
  certified_prime (a:=2) (f:=[(2,2),(14321,1),(17471723,1)]) (.cons pr2 (.cons pr14321 (.cons pr17471723 .nil))) (by decide +kernel)
theorem pr1000850180347 : Nat.Prime 1000850180347 :=
  certified_prime (a:=2) (f:=[(2,1),(3,5),(113,1),(491,1),(37117,1)]) (.cons pr2 (.cons pr3 (.cons pr113 (.cons pr491 (.cons pr37117 .nil))))) (by decide +kernel)
theorem pr1000850180389 : Nat.Prime 1000850180389 :=
  certified_prime (a:=2) (f:=[(2,2),(3,1),(32303,1),(2581933,1)]) (.cons pr2 (.cons pr3 (.cons pr32303 (.cons pr2581933 .nil)))) (by decide +kernel)
theorem pr1000850180401 : Nat.Prime 1000850180401 :=
  certified_prime (a:=23) (f:=[(2,4),(3,3),(5,2),(7,1),(397,1),(33347,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr7 (.cons pr397 (.cons pr33347 .nil)))))) (by decide +kernel)
theorem pr1000850180419 : Nat.Prime 1000850180419 :=
  certified_prime (a:=3) (f:=[(2,1),(3,2),(11,1),(251,1),(20138641,1)]) (.cons pr2 (.cons pr3 (.cons pr11 (.cons pr251 (.cons pr20138641 .nil))))) (by decide +kernel)
theorem pr1000850180441 : Nat.Prime 1000850180441 :=
  certified_prime (a:=3) (f:=[(2,3),(5,1),(11,1),(349,1),(6517649,1)]) (.cons pr2 (.cons pr5 (.cons pr11 (.cons pr349 (.cons pr6517649 .nil))))) (by decide +kernel)
theorem pr1000850180461 : Nat.Prime 1000850180461 :=
  certified_prime (a:=7) (f:=[(2,2),(3,1),(5,1),(13,1),(1283141257,1)]) (.cons pr2 (.cons pr3 (.cons pr5 (.cons pr13 (.cons pr1283141257 .nil))))) (by decide +kernel)
end Erdos414.OrbitWidth.Trillion
